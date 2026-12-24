module

public import BJ2026.LargeJumps
public import BJ2026.Rosenthal

/-!
# Corollary 2.3

The deterministic test on the time interval is extended by zero. The
marked integral is the compensated integral of the entire product z Φ.
No pth moment of the marks is assumed in the equivalence.
-/

@[expose] public section
open MeasureTheory Filter LevyIntegration LevyIntegration.Noise
open scoped ENNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {I : Ω → ℝ} {φ : ST d → ℝ} {p : ℝ}

theorem whiteCost_det [IsProbabilityMeasure P] (φ : ST d → ℝ) (p : ℝ) :
    whiteCost P (deterministic φ) p =
      moment (base d) 2 φ ^ (p/2) + moment (base d) p φ := by
  simp [whiteCost,deterministic,lintegral_const]

theorem whiteCost_det_finite (ξ : Noise d P) (hφ : Measurable φ)
    (h₂ : MemLp φ 2 (base d)) (hp : 0 < p) (h : MemLp φ (ENNReal.ofReal p) (base d)) :
    whiteCost P (deterministic φ) p ≠ ∞ := by
  let _ := ξ.isProbability
  have ht := ξ.deterministic_energy h₂
  rw [deterministic_energy_eq] at ht
  rw [whiteCost_det, ENNReal.add_ne_top]
  exact ⟨ENNReal.rpow_ne_top_of_nonneg (by positivity) ht,
    (moment_finite_iff hp hφ.aemeasurable).mpr h⟩

/-- Theorem 2.2 in the deterministic white-noise notation of the paper. -/
theorem largeJumpWhite (hw : ξ.White) (hφ : Measurable φ)
    (h₂ : MemLp φ 2 (base d)) (hi : ξ.IsIntegral (deterministic φ) I)
    {g : ℝ → ℝ≥0∞} {a : ℝ≥0∞} (hg : Measurable g) (hgf : ∀ x, g x ≠ ∞)
    (ha : a ≠ ∞) (hmul : ∀ x y, g (x+y) ≤ a*g x*g y)
    (hint : (∫⁻ ω, g (I ω) ∂P) ≠ ∞) :
    (∫⁻ z in large (marked φ), g (marked φ z) ∂ξ.intensity) ≠ ∞ := by
  have h := ξ.deterministic_predictable hφ
  have hc := (hw.integral_iff h (ξ.deterministic_energy h₂)).mp hi
  have he : moment ξ.intensity 2 (marked φ) ≠ ∞ := by
    rw [← det_isometry hw hφ h₂ hi]
    exact hc.2.1
  exact largeJumpIntegrable (measurable_marked hφ) he h.jump hc hg hgf ha hmul hint

/-- Corollary 2.3, including the vanishing cases. -/
theorem detMomentIff (hw : ξ.White) (hφ : Measurable φ) (h₂ : MemLp φ 2 (base d))
    (hi : ξ.IsIntegral (deterministic φ) I) (hp : 2 ≤ p) :
    moment P p I ≠ ∞ ↔ moment ξ.intensity p (marked φ) ≠ ∞ := by
  let _ := ξ.sigmaFinite
  have hp' : 0 < p := by linarith
  refine ⟨detMomentNecessary hw hφ h₂ hi hp,?_⟩
  rw [intensity,marked_finite_iff ξ.noZero hφ hp']
  have hz (h : φ =ᵐ[base d] 0 ∨ ξ.ν = 0) : moment P p I ≠ ∞ := by
    have hm := hw.memLp (ξ.deterministic_predictable hφ) (ξ.deterministic_energy h₂) hi
    exact ((moment_eq_zero_iff hp' hm.aemeasurable).mpr
      (det_integral_zero hw hφ h₂ hi h)).trans_ne ENNReal.zero_ne_top
  rintro (h|h|⟨hm,hpφ⟩)
  · exact hz (.inl h)
  · exact hz (.inr h)
  · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (rosConstant_finite hw hp hm)
      (whiteCost_det_finite ξ hφ h₂ hp' hpφ))
      (poissonRosenthal hw hp (ξ.deterministic_predictable hφ) (ξ.deterministic_energy h₂) hi)

/-- Equivalent Lᵖ formulation with no cancellation at zero. -/
theorem detMomentCases (hw : ξ.White) (hφ : Measurable φ) (h₂ : MemLp φ 2 (base d))
    (hi : ξ.IsIntegral (deterministic φ) I) (hp : 2 ≤ p) :
    MemLp I (ENNReal.ofReal p) P ↔ φ =ᵐ[base d] 0 ∨ ξ.ν = 0 ∨
      (markMoment ξ.ν p ≠ ∞ ∧ MemLp φ (ENNReal.ofReal p) (base d)) := by
  let _ := ξ.sigmaFinite
  have hm := hw.memLp (ξ.deterministic_predictable hφ) (ξ.deterministic_energy h₂) hi
  have hp' : 0 < p := by linarith
  rw [← moment_finite_iff hp' hm.aemeasurable, detMomentIff hw hφ h₂ hi hp, intensity,
    marked_finite_iff ξ.noZero hφ hp']

theorem detMomentNonzero (hw : ξ.White) (hφ : Measurable φ) (h₂ : MemLp φ 2 (base d))
    (hi : ξ.IsIntegral (deterministic φ) I) (hp : 2 ≤ p)
    (hφ₀ : ¬φ =ᵐ[base d] 0) (hν : ξ.ν ≠ 0) :
    MemLp I (ENNReal.ofReal p) P ↔
      markMoment ξ.ν p ≠ ∞ ∧ MemLp φ (ENNReal.ofReal p) (base d) := by
  rw [detMomentCases hw hφ h₂ hi hp, or_iff_right hφ₀, or_iff_right hν]

end BJ2026
