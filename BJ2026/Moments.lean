module

public import LevyIntegration.Variance

/-!
# Deterministic integrands and the two zero cases

Sections 2 and 3. We use real times and the measure 'base d' from
LevyIntegration. A test on (0,T] is extended by zero. All moment
integrals live in the extended nonnegative reals, including both
factors in the Tonelli identity.
-/

@[expose] public section
open MeasureTheory Set Filter LevyIntegration LevyIntegration.Noise
open scoped ENNReal
noncomputable section
namespace BJ2026

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} {p : ℝ}

/-- Integral of the pth absolute power. This is the pth power of the norm. -/
def moment (μ : Measure α) (p : ℝ) (f : α → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ‖f x‖ₑ ^ p ∂μ

def markMoment (ν : Measure ℝ) (p : ℝ) : ℝ≥0∞ := moment ν p id

def marked (f : α → ℝ) (x : α × ℝ) : ℝ := f x.1 * x.2

def large (f : α → ℝ) : Set α := {x | 1 < ‖f x‖ₑ}

theorem measurable_marked (hf : Measurable f) : Measurable (marked f) :=
  (hf.comp measurable_fst).mul measurable_snd

theorem measurable_large (hf : Measurable f) : MeasurableSet (large f) :=
  measurableSet_lt measurable_const hf.eNorm

theorem moment_eq_zero_iff (hp : 0 < p) (hf : AEMeasurable f μ) :
    moment μ p f = 0 ↔ f =ᵐ[μ] 0 := by
  rw [moment, lintegral_eq_zero_iff' (hf.eNorm.pow_const p)]
  apply eventually_congr
  filter_upwards with x
  simp [ENNReal.rpow_eq_zero_iff, hp, not_lt.mpr hp.le]

theorem moment_finite_iff (hp : 0 < p) (hf : AEMeasurable f μ) :
    moment μ p f ≠ ∞ ↔ MemLp f (ENNReal.ofReal p) μ := by
  have h := eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top hf.aestronglyMeasurable
  rw [ENNReal.toReal_ofReal hp.le] at h
  exact ⟨fun h' => h.mpr (lt_top_iff_ne_top.mpr h'),
    fun h' => (h.mp h'.eLpNorm_lt_top).ne⟩

theorem markMoment_eq_zero_iff {ν : Measure ℝ} (hν : ν {0} = 0) (hp : 0 < p) :
    markMoment ν p = 0 ↔ ν = 0 := by
  rw [markMoment, moment_eq_zero_iff hp measurable_id.aemeasurable]
  constructor
  · intro h
    have hn : ν ({0}ᶜ : Set ℝ) = 0 := ae_iff.mp h
    apply Measure.measure_univ_eq_zero.mp
    rw [← union_compl_self ({0} : Set ℝ)]
    exact le_zero_iff.mp ((measure_union_le _ _).trans (by rw [hn,hν,add_zero]))
  · rintro rfl
    exact ae_iff.mpr (by simp)

/-- Tonelli without division by a possibly vanishing moment. -/
theorem moment_marked (μ : Measure α) (ν : Measure ℝ) [SFinite ν]
    (hf : Measurable f) (hp : 0 ≤ p) :
    moment (μ.prod ν) p (marked f) = moment μ p f * markMoment ν p := by
  unfold markMoment moment marked
  simp_rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp]
  exact lintegral_prod_mul (hf.eNorm.pow_const p).aemeasurable
    (measurable_id.eNorm.pow_const p).aemeasurable

/-- Corollary 2.3, factorization with both degenerate cases explicit. -/
theorem marked_finite_iff {ν : Measure ℝ} [SFinite ν] (hν : ν {0} = 0)
    (hf : Measurable f) (hp : 0 < p) :
    moment (μ.prod ν) p (marked f) ≠ ∞ ↔
      f =ᵐ[μ] 0 ∨ ν = 0 ∨ (markMoment ν p ≠ ∞ ∧ MemLp f (ENNReal.ofReal p) μ) := by
  rw [moment_marked _ _ hf hp.le, ← moment_finite_iff hp hf.aemeasurable,
    ← markMoment_eq_zero_iff hν hp, ← moment_eq_zero_iff hp hf.aemeasurable]
  constructor
  · intro h
    by_cases hfzero : moment μ p f = 0
    · exact .inl hfzero
    by_cases hνzero : markMoment ν p = 0
    · exact .inr (.inl hνzero)
    exact .inr (.inr ⟨fun e => h (ENNReal.mul_eq_top.mpr (.inl ⟨hfzero,e⟩)),
      fun e => h (ENNReal.mul_eq_top.mpr (.inr ⟨e,hνzero⟩))⟩)
  · rintro (e | e | ⟨ha,hb⟩)
    · simp [e]
    · simp [e]
    · exact ENNReal.mul_ne_top hb ha

/-- A square integrable function has a finite large-jump set. -/
theorem large_finite (hf : Measurable f) (h₂ : moment μ 2 f ≠ ∞) :
    μ (large f) ≠ ∞ := by
  apply ne_top_of_le_ne_top h₂
  calc
    _ = ∫⁻ _ in large f, (1 : ℝ≥0∞) ∂μ := by simp
    _ ≤ ∫⁻ x in large f, ‖f x‖ₑ ^ (2:ℝ) ∂μ := by
      apply setLIntegral_mono' (measurable_large hf)
      intro x hx
      exact ENNReal.one_le_rpow (le_of_lt (show 1 < ‖f x‖ₑ from hx)) (by norm_num)
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

/-- Corollary 2.3, the small-jump part costs only the second moment. -/
theorem moment_finite_iff_large (hf : Measurable f) (hp : 2 ≤ p)
    (h₂ : moment μ 2 f ≠ ∞) :
    moment μ p f ≠ ∞ ↔ moment (μ.restrict (large f)) p f ≠ ∞ := by
  have hc : moment (μ.restrict (large f)ᶜ) p f ≠ ∞ := by
    apply ne_top_of_le_ne_top h₂
    calc
      _ ≤ ∫⁻ x in (large f)ᶜ, ‖f x‖ₑ ^ (2:ℝ) ∂μ := by
        apply setLIntegral_mono' (measurable_large hf).compl
        intro x hx
        exact ENNReal.rpow_le_rpow_of_exponent_ge (le_of_not_gt hx) hp
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  unfold moment at *
  rw [← lintegral_add_compl _ (measurable_large hf), ENNReal.add_ne_top]
  exact and_iff_left hc

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {φ : ST d → ℝ} {I : Ω → ℝ}

theorem variance_eq (ξ : Noise d P) : ξ.variance = markMoment ξ.ν 2 := rfl

/-- Deterministic isometry with the paper's m₂, without taking real parts. -/
theorem det_isometry (hw : ξ.White) (hφ : Measurable φ) (h₂ : MemLp φ 2 (base d))
    (hi : ξ.IsIntegral (deterministic φ) I) :
    moment P 2 I = moment ξ.intensity 2 (marked φ) := by
  let _ := ξ.isProbability
  let _ := ξ.sigmaFinite
  rw [intensity, moment_marked _ _ hφ (by norm_num), mul_comm,
      ← variance_eq, moment, moment, ← deterministic_energy_eq (P := P) φ]
  exact hw.energy_eq (ξ.deterministic_predictable hφ) (ξ.deterministic_energy h₂) hi

/-- The zero cases imply a vanishing stochastic integral almost surely. -/
theorem det_integral_zero (hw : ξ.White) (hφ : Measurable φ) (h₂ : MemLp φ 2 (base d))
    (hi : ξ.IsIntegral (deterministic φ) I) (h : φ =ᵐ[base d] 0 ∨ ξ.ν = 0) :
    I =ᵐ[P] 0 := by
  let _ := ξ.sigmaFinite
  have hi₂ := hw.memLp (ξ.deterministic_predictable hφ) (ξ.deterministic_energy h₂) hi
  rw [← moment_eq_zero_iff (by norm_num : (0:ℝ) < 2) hi₂.aemeasurable,
    det_isometry hw hφ h₂ hi, intensity, moment_marked _ _ hφ (by norm_num)]
  rcases h with h | h
  · rw [(moment_eq_zero_iff (by norm_num : (0:ℝ) < 2) hφ.aemeasurable).mpr h, zero_mul]
  · rw [(markMoment_eq_zero_iff ξ.noZero (by norm_num : (0:ℝ) < 2)).mpr h, mul_zero]

end BJ2026
