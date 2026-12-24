module

public import BJ2026.CompoundTransform

/-!
# Compound Poisson moments of every positive real order
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {μ ν : Measure ℝ} {g : ℝ → ℝ≥0∞} {p c : ℝ} {r : ℝ≥0∞}

variable [IsFiniteMeasure μ]

theorem jumpPower_submul (hm : Measurable g) (h₀ : g 0 = 1)
    (hg : ∀ x y, g (x+y) ≤ g x * g y) (n : ℕ) :
    (∫⁻ x, g x ∂jumpPower μ n) ≤ (∫⁻ x, g x ∂μ)^n := by
  induction n with
  | zero => rw [jumpPower,lintegral_dirac,h₀,pow_zero]
  | succ n ih =>
    rw [jumpPower,Measure.lintegral_conv hm,pow_succ]
    refine le_trans (b := ∫⁻ x, g x * (∫⁻ y, g y ∂μ) ∂jumpPower μ n) ?_ ?_
    · exact lintegral_mono fun x => (lintegral_mono (hg x)).trans_eq
        (lintegral_const_mul _ hm)
    rw [lintegral_mul_const _ hm]
    exact mul_le_mul_left ih _

theorem compound_finite_iff (hm : Measurable g) (h₀ : g 0 = 1)
    (hg : ∀ x y, g (x+y) ≤ g x * g y) :
    (∫⁻ x, g x ∂compoundLaw μ) ≠ ∞ ↔ (∫⁻ x, g x ∂μ) ≠ ∞ := by
  rw [compoundLaw,lintegral_smul_measure,smul_eq_mul,jumpSeries_lintegral]
  constructor
  · intro h
    have hs : (∑' n, poissonCoeff n * ∫⁻ x, g x ∂jumpPower μ n) ≠ ∞ :=
      fun e => h (ENNReal.mul_eq_top.mpr (.inl ⟨ENNReal.ofReal_ne_zero_iff.mpr
        (Real.exp_pos _),e⟩))
    have h₁ := ne_top_of_le_ne_top hs (le_tsum _ 1)
    simpa [poissonCoeff,jumpPower,Measure.dirac_zero_conv] using h₁
  · intro hi
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    exact ne_top_of_le_ne_top ((poissonCoeff_sum hi).trans_ne ENNReal.ofReal_ne_top)
      (tsum_le_tsum fun n => mul_le_mul_right (jumpPower_submul hm h₀ hg n) _)

def jumpWeight (p x : ℝ) := (1 + ‖x‖ₑ) ^ p

theorem jumpWeight_submul (hp : 0 ≤ p) (x y : ℝ) :
    jumpWeight p (x+y) ≤ jumpWeight p x * jumpWeight p y := by
  rw [jumpWeight,jumpWeight,jumpWeight,← ENNReal.mul_rpow_of_nonneg _ _ hp]
  refine ENNReal.rpow_le_rpow ((add_le_add le_rfl (eNorm_add_le x y)).trans ?_) hp
  calc
    _ ≤ 1 + (‖x‖ₑ + ‖y‖ₑ) + ‖x‖ₑ*‖y‖ₑ := le_self_add
    _ = _ := by ring

theorem jumpWeight_control (hp : 0 ≤ p) (x : ℝ) :
    jumpWeight p x ≤ (2:ℝ≥0∞)^p * (1 + ‖x‖ₑ^p) := by
  rcases le_total ‖x‖ₑ 1 with h|h
  · exact (ENNReal.rpow_le_rpow ((add_le_add le_rfl h).trans_eq
      (by norm_num : (1:ℝ≥0∞)+1 = 2)) hp).trans (le_mul_of_one_le_right zero_le le_self_add)
  · have hh : 1 + ‖x‖ₑ ≤ 2 * ‖x‖ₑ := by rw [two_mul]; exact add_le_add h le_rfl
    apply (ENNReal.rpow_le_rpow hh hp).trans
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp]
    exact mul_le_mul_right le_add_self _

theorem jumpWeight_iff (hp : 0 ≤ p) :
    (∫⁻ x, jumpWeight p x ∂μ) ≠ ∞ ↔ markMoment μ p ≠ ∞ := by
  refine ⟨fun hi => ne_top_of_le_ne_top hi (lintegral_mono fun x =>
    ENNReal.rpow_le_rpow le_add_self hp),fun hi => ?_⟩
  apply ne_top_of_le_ne_top _ (lintegral_mono (jumpWeight_control hp))
  have ht : (2:ℝ≥0∞)^p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp (by norm_num)
  rw [lintegral_const_mul' _ _ ht,lintegral_add_left measurable_const,lintegral_const,one_mul]
  exact ENNReal.mul_ne_top ht (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,hi⟩)

theorem compound_moment_iff (hp : 0 < p) :
    markMoment (compoundLaw μ) p ≠ ∞ ↔ markMoment μ p ≠ ∞ := by
  have hm : Measurable (jumpWeight p) :=
    (measurable_const.add measurable_id.eNorm).pow_const _
  rw [← jumpWeight_iff hp.le,← jumpWeight_iff hp.le,
    compound_finite_iff hm (by simp [jumpWeight]) (jumpWeight_submul hp.le)]

theorem rawOn_moment_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ξ : Noise d P) {D : Set (Marks d)} {f : Marks d → ℝ} (hp : 0 < p)
    (hD : MeasurableSet D) (hd : ξ.intensity D ≠ ∞) (hf : Measurable f)
    (hi : ∀ᵐ ω ∂P, IntegrableOn f D (ξ.N ω)) (hm : AEMeasurable (rawOn ξ D f) P) :
    moment P p (rawOn ξ D f) ≠ ∞ ↔ moment (ξ.intensity.restrict D) p f ≠ ∞ := by
  let _ : IsFiniteMeasure (ξ.intensity.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hd⟩
  have h := compound_moment_iff (μ := (ξ.intensity.restrict D).map f) hp
  rw [← rawOn_law ξ hD hd hf hi hm,markMoment,markMoment,moment,moment,
    lintegral_map' (measurable_id.eNorm.pow_const p).aemeasurable hm,
    lintegral_map (measurable_id.eNorm.pow_const p) hf] at h
  exact h

end BJ2026
