module

public import BJ2026.RieszSplit
public import BJ2026.LevelPower

/-!
# Hardy–Littlewood–Sobolev. A distributional bound at a fixed level
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {f g k : Space d → ℝ≥0∞} {p q z a t : ℝ} {A B C : ℝ≥0∞}

/-- Here a is the order α/2 of the convolution kernel. -/
structure RieszRange (d : ℕ) (a p q : ℝ) : Prop where
  dim : 0 < d
  order : 0 < a
  source : 1 < q
  target : 0 < p
  scale : p⁻¹ = q⁻¹ - a / d

theorem RieszRange.of_order (ha : 0 < a) (had : a < d) (hq : 1 < q)
    (hu : q < (d:ℝ)/a) (he : 1/p = 1/q - a/d) : RieszRange d a p q := by
  have hd := ha.trans had
  have hq' := zero_lt_one.trans hq
  have h : 0 < p := inv_pos.mp (by
    rw [← one_div,he,sub_pos,div_lt_div_iff₀ hd hq',one_mul,mul_comm]
    exact (lt_div_iff₀ ha).mp hu)
  exact ⟨by exact_mod_cast hd,ha,hq,h,by simpa only [one_div] using he⟩

theorem RieszRange.tail_exp (r : RieszRange d a p q) (hz : q.HolderConjugate z) :
    -(d:ℝ)⁻¹ * (d+(a-d)*z) * z⁻¹ = p⁻¹ := by
  have h : (d:ℝ) ≠ 0 := by exact_mod_cast r.dim.ne'
  have h' := hz.symm.pos.ne'
  calc
    _ = 1-z⁻¹-a/d := by field_simp; ring
    _ = _ := by rw [r.scale,← hz.inv_add_inv_eq_one]; ring

theorem RieszRange.tail (r : RieszRange d a p q) (hz : q.HolderConjugate z) :
    (a-d)*z < -(d:ℝ) := by
  have h := r.tail_exp hz
  have ht := inv_pos.mpr r.target
  have hd : (0:ℝ) < d := by exact_mod_cast r.dim
  have hz' := hz.symm.pos
  rw [← h,neg_mul,neg_mul,neg_pos] at ht
  by_contra! hbad
  have hn : 0 ≤ (d:ℝ)+(a-d)*z := by linarith
  exact ht.not_ge (by positivity)

theorem posConv_holder (hf : Measurable f) (hk : Measurable k)
    (hc : q.HolderConjugate z) (x : Space d) :
    posConv f k x ≤ spatialNorm q f * spatialNorm z k := by
  have hm : Measurable (fun y => k (x-y)) := hk.comp (measurable_const.sub measurable_id)
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hc hf.aemeasurable hm.aemeasurable
  simp only [Pi.mul_apply,one_div] at H
  rw [lintegral_sub_left_eq_self (fun y => k y ^ z) x] at H
  exact H

def rieszRest (a q : ℝ) (f : Space d → ℝ≥0∞) (s : ℝ) :=
  posConv (highInput q f s) (radialPart d true (a-d) (splitRadius d s))

theorem rieszRest_meas (hf : Measurable f) (a q : ℝ) :
    Measurable (Function.uncurry (rieszRest a q f)) := by
  have hm : Measurable (fun b : (ℝ × Space d) × Space d =>
      highInput q f b.1.1 b.2 *
        radialPart d true (a-d) (splitRadius d b.1.1) (b.1.2-b.2)) :=
    ((highInput_meas hf q).comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (by
        have h : Measurable (fun b : (ℝ × Space d) × Space d => (b.1.1, b.1.2-b.2)) :=
          measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd)
        simpa only [Function.comp_def] using
          (radial_near_meas (d := d) (splitRadius_meas d) (a-d)).comp h)
  exact hm.lintegral_prod_right'

theorem posConv_split (hf : Measurable f) (r a : ℝ) (x : Space d) :
    posConv f (radialPow d a) x =
    posConv f (radialPart d true a r) x + posConv f (radialPart d false a r) x := by
  have hm : Measurable (fun y => f y * radialPart d true a r (x-y)) :=
    hf.mul ((radialPart_meas _ _ _ _).comp (measurable_const.sub measurable_id))
  unfold posConv
  rw [← lintegral_add_left hm]
  simp_rw [← mul_add,radialPart_sum]

def nearMass (d : ℕ) (a : ℝ) := ∫⁻ x, radialPart d true (a-d) 1 x

theorem nearMass_finite (r : RieszRange d a p q) : nearMass d a ≠ ∞ :=
  radialPart_finite r.dim (b := true) (a := a-d) (by simpa using r.order)

theorem farMass_finite (r : RieszRange d a p q) (hz : q.HolderConjugate z) :
    spatialNorm z (radialPart d false (a-d) 1) ≠ ∞ := by
  simp_rw [spatialNorm,radialPart_power _ _ _ hz.symm.pos]
  exact ENNReal.rpow_ne_top_of_nonneg (inv_pos.mpr hz.symm.pos).le
    (radialPart_finite r.dim (b := false) (a := (a-d)*z) (r.tail hz))

theorem near_bound (r : RieszRange d a p q) (f : Space d → ℝ≥0∞)
    (ht : 0 < t) (x : Space d) :
    posConv f (radialPart d true (a-d) (splitRadius d t)) x ≤
      nearMass d a * ENNReal.ofReal t ^ p⁻¹ + rieszRest a q f t x := by
  let k := radialPart d true (a-d) (splitRadius d t)
  have hm : Measurable (fun y => k (x-y)) :=
    (radialPart_meas _ _ _ _).comp (measurable_const.sub measurable_id)
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal t ^ q⁻¹ * k (x-y) + highInput q f t y * k (x-y) := by
      refine lintegral_mono fun y => ?_
      rw [← add_mul]
      exact mul_le_mul_left (highInput_le (zero_lt_one.trans r.source) f t y) _
    _ = _ := by
      rw [lintegral_add_left (show Measurable (fun y => ENNReal.ofReal t ^ q⁻¹ * k (x-y))
        from measurable_const.mul hm),lintegral_const_mul _ hm,lintegral_sub_left_eq_self k]
      congr 1
      change _ * (∫⁻ y, radialPart d true (a-d) (splitRadius d t) y) = _
      rw [radial_near_level d ht,← mul_assoc,
        ← ENNReal.rpow_add _ _ (by positivity) ENNReal.ofReal_ne_top,
        neg_div,← sub_eq_add_neg,← r.scale,mul_comm]
      rfl

theorem riesz_level (r : RieszRange d a p q) (hf : Measurable f)
    (hn : spatialNorm q f ≤ 1) (hz : q.HolderConjugate z) (ht : 0 < t) (x : Space d) :
    posConv f (radialPow d (a-d)) x ≤
      (nearMass d a + spatialNorm z (radialPart d false (a-d) 1)) *
        ENNReal.ofReal t ^ p⁻¹ + rieszRest a q f t x := by
  rw [posConv_split hf (splitRadius d t),add_mul,add_right_comm]
  refine add_le_add (near_bound r f ht x) ((posConv_holder hf
    (radialPart_meas _ _ _ _) hz x).trans ?_)
  refine (mul_le_of_le_one_left zero_le hn).trans_eq ?_
  rw [radial_far_level ht hz.symm.pos,r.tail_exp hz,mul_comm]

end BJ2026
