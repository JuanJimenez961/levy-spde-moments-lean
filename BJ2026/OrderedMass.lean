module

public import BJ2026.OrderedPair

/-!
# Separating the signed coefficients from the nonnegative spatial integral in (7.8)
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {n : ℕ} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)} {η l : ℝ} {a : ST d}
    {Z : LevyIntegration.Field d Ω} {e : Equation}
variable {A : Type*} [MeasurableSpace A] {Q : Measure A} [SigmaFinite Q]
    {Y : LevyIntegration.Field d A} {h : Space d → ℂ} {x y : Space d} {t β : ℝ}

def SignedFactor (c : ℝ) (M : ℝ≥0∞) (v : ℝ) : Prop :=
  v = c * M.toReal ∧ ‖v‖ₑ = ‖c‖ₑ * M

variable {c v : ℝ} {M : ℝ≥0∞}

theorem SignedFactor.scale (h : SignedFactor c M v) (w : ℝ) :
    SignedFactor (w*c) M (w*v) := by
  constructor
  · rw [h.1,mul_assoc]
  · rw [eNorm_mul,h.2,eNorm_mul,mul_assoc]

theorem SignedFactor.kernel (h : SignedFactor c M v) {w : ℝ} (hw : 0 ≤ w) :
    SignedFactor c (M * ‖w‖ₑ) (v*w) := by
  constructor
  · rw [h.1,ENNReal.toReal_mul,Real.eNorm_of_nonneg hw,ENNReal.toReal_ofReal hw,mul_assoc]
  · rw [eNorm_mul,h.2,mul_assoc]

omit [SigmaFinite Q] in
theorem signedFactor_meas {b f : A → ℝ} {H : A → ℝ≥0∞}
    (hb : Measurable b) (hh : Measurable H) (hf : Measurable f) :
    MeasurableSet {z | SignedFactor (b z) (H z) (f z)} :=
  (measurableSet_eq_fun hf (hb.mul hh.ennreal_toReal)).inter
    (measurableSet_eq_fun hf.eNorm (hb.eNorm.mul hh))

omit [SigmaFinite Q] in
theorem signedFactor_integral {f : A → ℝ} {H : A → ℝ≥0∞} (hh : Measurable H)
    (hi : (∫⁻ z, ‖f z‖ₑ ∂Q) ≠ ∞) (h : ∀ᵐ z ∂Q, SignedFactor c (H z) (f z)) :
    SignedFactor c (∫⁻ z, H z ∂Q) (∫ z, f z ∂Q) := by
  have he : (∫ z, f z ∂Q) = c * ∫ z, (H z).toReal ∂Q := by
    rw [← integral_const_mul]
    exact integral_congr_ae (h.mono fun _ hz => hz.1)
  by_cases hc : c = 0
  · simp [SignedFactor,he,hc]
  have hf : (∫⁻ z, H z ∂Q) ≠ ∞ := by
    have e : (∫⁻ z, ‖f z‖ₑ ∂Q) = ‖c‖ₑ * ∫⁻ z, H z ∂Q := by
      rw [← lintegral_const_mul _ hh]
      exact lintegral_congr_ae (h.mono fun _ hz => hz.2)
    exact fun htop => hi (by rw [e,htop,ENNReal.mul_top (by simpa using hc)])
  rw [integral_toReal hh.aemeasurable (ae_lt_top hh hf)] at he
  exact ⟨he,by rw [he,eNorm_mul,Real.eNorm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hf]⟩

def orderedScalar (η l : ℝ) (q : MarkTuple d n) :=
  η * l^n * ∏ i, (q i).2

theorem orderedScalar_meas (η l : ℝ) :
    Measurable (orderedScalar (n := n) (d := d) η l) :=
  measurable_const.mul (Finset.measurable_fun_prod _ fun i _ => (measurable_pi_apply i).snd)

theorem orderedScalar_succ (η l : ℝ) (q : MarkTuple d (n+1)) :
    orderedScalar η l q =
      l * (q (Fin.last n)).2 * orderedScalar η l (q ∘ Fin.castSucc) := by
  simp only [orderedScalar,Fin.prod_univ_castSucc,pow_succ,Function.comp_apply]
  ring

def orderedMass (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) :
    (n : ℕ) → ST d × MarkTuple d n → ℝ≥0∞
  | 0 => fun _ => 1
  | n+1 => fun z =>
    let w := z.2 (Fin.last n)
    ∫⁻ y, orderedMass G κ n ((stamp w,y),z.2 ∘ Fin.castSucc) * ‖κ (w.1.2-y)‖ₑ
      ∂lag G z.1 (stamp w)

variable [IsSFiniteKernel G]

theorem orderedMass_meas (G : Kernel ℝ (Space d)) [IsSFiniteKernel G]
    (hk : Measurable κ) (n : ℕ) : Measurable (orderedMass G κ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let I := ST d × MarkTuple d (n+1)
    let w (z : I) := z.2 (Fin.last n)
    let s (z : I) := stamp (w z)
    let u (z : I) := z.2 ∘ Fin.castSucc
    let H (z : I) (y : Space d) := orderedMass G κ n ((s z,y),u z) * ‖κ ((w z).1.2-y)‖ₑ
    have hw : Measurable w := (measurable_pi_apply _).comp measurable_snd
    have hs : Measurable s := hw.fst.fst
    have hu : Measurable u := Measurable.of_eval fun i =>
      (measurable_pi_apply i.castSucc).comp measurable_snd
    have hm : Measurable (Function.uncurry H) :=
      (ih.comp (((hs.comp measurable_fst).prodMk measurable_snd).prodMk
        (hu.comp measurable_fst))).mul
        (hk.comp ((hw.fst.snd.comp measurable_fst).sub measurable_snd)).eNorm
    have hi : Measurable (fun z : I => ∫⁻ y, H z (z.1.2-y) ∂G (z.1.1-s z)) :=
      (hm.comp (measurable_fst.prodMk (measurable_fst.fst.snd.sub
        measurable_snd))).lintegral_kernel_prod_right' (κ := G.comap
        (fun z => z.1.1-s z) (measurable_fst.fst.sub hs))
    have he : orderedMass G κ (n+1) = fun z : I =>
        if s z ∈ Ioo 0 z.1.1 then ∫⁻ y, H z (z.1.2-y) ∂G (z.1.1-s z) else 0 := by
      funext z
      change (∫⁻ y, H z y ∂lag G z.1 (s z)) = _
      by_cases ha : s z ∈ Ioo 0 z.1.1
      · rw [ite_eq_left ha,lag_in ha]
        exact lintegral_map (show Measurable (H z) from hm.comp measurable_prodMk_left)
          (measurable_const.sub measurable_id)
      · rw [ite_eq_right ha,lag_out ha,lintegral_zero_measure]
    rw [he]
    exact Measurable.ite ((measurableSet_lt measurable_const hs).inter
      (measurableSet_lt hs measurable_fst.fst)) hi measurable_const

end BJ2026
