module

public import BJ2026.RieszLevel

/-!
# Hardy–Littlewood–Sobolev for the Riesz potential on Euclidean space
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {f g k : Space d → ℝ≥0∞} {p q z a t : ℝ} {A B C : ℝ≥0∞}

theorem riesz_remainder (r : RieszRange d a p q) (hf : Measurable f) :
    (∫⁻ x, ∫⁻ s, ENNReal.ofReal s ^ (-p⁻¹) * rieszRest a q f s x ∂dt) ≤
      nearMass d a * ((ENNReal.ofReal (-q⁻¹+1))⁻¹ * ∫⁻ y, f y ^ q) := by
  have hm : Measurable (Function.uncurry fun x s =>
      ENNReal.ofReal s ^ (-p⁻¹) * rieszRest a q f s x) :=
    (measurable_snd.ennreal_ofReal.pow_const _).mul
      ((rieszRest_meas hf a q).comp measurable_swap)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine le_trans ?_ (mul_le_mul_right (integrate_highInput hf r.source) _)
  have h' : Measurable (fun s => ENNReal.ofReal s ^ (-q⁻¹) * (∫⁻ y, highInput q f s y)) :=
    (measurable_id.ennreal_ofReal.pow_const _).mul
      (highInput_meas hf q).lintegral_prod_right'
  rw [← lintegral_const_mul _ h']
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change 0 < s at hs
  have hm' : Measurable (rieszRest a q f s) :=
    (rieszRest_meas hf a q).comp measurable_prodMk_left
  have hm'' : Measurable (highInput q f s) :=
    (highInput_meas hf q).comp measurable_prodMk_left
  rw [lintegral_const_mul _ hm',rieszRest,posConv_mass hm'' (radialPart_meas _ _ _ _),
    radial_near_level d hs]
  have e : ENNReal.ofReal s ^ (-q⁻¹) =
      ENNReal.ofReal s ^ (-p⁻¹) * ENNReal.ofReal s ^ (-a/d) := by
    rw [← ENNReal.rpow_add _ _ (by positivity) ENNReal.ofReal_ne_top,r.scale]
    congr 1
    ring
  rw [e,nearMass]
  exact le_of_eq (by ring)

def rieszConstant (d : ℕ) (a p q : ℝ) :=
  (((nearMass d a + spatialNorm q.conjExponent
    (radialPart d false (a-d) 1))+1)^p *
    (nearMass d a * (ENNReal.ofReal (-q⁻¹+1))⁻¹)) ^ p⁻¹

theorem rieszConstant_finite (r : RieszRange d a p q) :
    rieszConstant d a p q ≠ ∞ := by
  have h₁ := nearMass_finite r
  have h₂ := farMass_finite r (Real.HolderConjugate.conjExponent r.source)
  have h₃ : 0 < -q⁻¹+1 := by linarith [inv_lt_one_of_one_lt₀ r.source]
  have hp := r.target
  unfold rieszConstant
  exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le (by finiteness))
      (ENNReal.mul_ne_top h₁ (ENNReal.inv_ne_top.mpr (by positivity))))

theorem riesz_unit (r : RieszRange d a p q) (hf : Measurable f)
    (hn : spatialNorm q f ≤ 1) :
    spatialNorm p (posConv f (radialPow d (a-d))) ≤ rieszConstant d a p q := by
  have hz := Real.HolderConjugate.conjExponent r.source
  let C := nearMass d a + spatialNorm q.conjExponent (radialPart d false (a-d) 1)
  have hC : C ≠ ∞ := ENNReal.add_ne_top.mpr ⟨nearMass_finite r,farMass_finite r hz⟩
  have hq := zero_lt_one.trans r.source
  have hm : Measurable (Function.uncurry fun x s =>
      ENNReal.ofReal s ^ (-p⁻¹) * rieszRest a q f s x) :=
    (measurable_snd.ennreal_ofReal.pow_const _).mul
      ((rieszRest_meas hf a q).comp measurable_swap)
  have hu : (∫⁻ y, f y ^ q) ≤ 1 := by
    rw [← spatialNorm_pow hq]
    simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow hn hq.le
  refine ENNReal.rpow_le_rpow ?_ (inv_pos.mpr r.target).le
  calc
    _ ≤ ∫⁻ x, (C+1)^p * ∫⁻ s, ENNReal.ofReal s ^ (-p⁻¹) * rieszRest a q f s x ∂dt :=
      lintegral_mono fun x => level_power r.target hC _ (fun s => rieszRest a q f s x)
        (fun _ ht => riesz_level r hf hn hz ht x)
    _ ≤ _ := by
      have hi : Measurable (fun x : Space d => ∫⁻ s, ENNReal.ofReal s ^ (-p⁻¹) *
          rieszRest a q f s x ∂dt) := hm.lintegral_prod_right'
      rw [lintegral_const_mul _ hi]
      exact mul_le_mul_right ((riesz_remainder r hf).trans (mul_le_mul_right
        (mul_le_of_le_one_right' hu) _)) _

theorem posConv_mul (hf : Measurable f) (hk : Measurable k) (A : ℝ≥0∞) :
    posConv (fun y => A * f y) k = fun x => A * posConv f k x := by
  funext x
  have hm : Measurable (fun y => f y * k (x-y)) :=
    hf.mul (hk.comp (measurable_const.sub measurable_id))
  simp only [posConv,mul_assoc,lintegral_const_mul _ hm]

/-- Strong type bound. A zero input norm is handled before normalization. -/
theorem hardyLittlewoodSobolev (r : RieszRange d a p q) (hf : Measurable f)
    (hfin : spatialNorm q f ≠ ∞) :
    spatialNorm p (posConv f (radialPow d (a-d))) ≤
      rieszConstant d a p q * spatialNorm q f := by
  have hq := zero_lt_one.trans r.source
  by_cases h0 : spatialNorm q f = 0
  · have hz := spatialNorm_pow hq f
    rw [h0,ENNReal.zero_rpow_of_pos hq,eq_comm,lintegral_eq_zero_iff (hf.pow_const q)] at hz
    have he (x) : posConv f (radialPow d (a-d)) x = 0 := by
      rw [posConv,← lintegral_zero (μ := (volume : Measure (Space d)))]
      apply lintegral_congr_ae
      filter_upwards [hz] with y hy
      have h : f y = 0 := (ENNReal.rpow_eq_zero_iff.mp hy).elim And.left
        (fun e => (hq.not_gt e.2).elim)
      simp [h]
    simp [spatialNorm,he,ENNReal.zero_rpow_of_pos r.target,
      ENNReal.zero_rpow_of_pos (inv_pos.mpr r.target)]
  let A := spatialNorm q f
  have hm : Measurable (fun x => A⁻¹ * f x) := measurable_const.mul hf
  have hn : spatialNorm q (fun x => A⁻¹ * f x) = 1 := by
    rw [spatialNorm_mul hq hf,ENNReal.inv_mul_cancel h0 hfin]
  have H := riesz_unit r hm hn.le
  rw [posConv_mul hf (radialPow_meas _ _),spatialNorm_mul r.target
    (posConv_meas hf (radialPow_meas _ _)),mul_comm,← div_eq_mul_inv] at H
  exact (ENNReal.div_le_iff h0 hfin).mp H

end BJ2026
