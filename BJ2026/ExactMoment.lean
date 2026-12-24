module

public import BJ2026.StoppedKernel

/-!
# Theorems 3.3 and 3.4 with the actual spatial supremum at each terminal time
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {κ f : Space d → ℝ} {h : Space d → ℂ} {Z H J : LevyIntegration.Field d Ω}
  {C : ℝ≥0∞} {s t u v : ℝ≥0} {D E : NoiseSet d} {X Y : ℝ≥0 → Ω → ℝ}
  {A : Set Ω} {B : Set (ST d × Ω)}

variable {S σ : Kernel ℝ (Space d)} {g : ℝ → Space d → ℝ} {Φ : ST d → ℝ}
  {μ τ : Measure (Space d)} {Y₀ : Space d → Ω → ℝ} {g₀ : Space d → ℝ}
variable {p q : ℝ} {M : ℝ → ℝ≥0∞} {I : Ω → ℝ}

theorem mixed_stopKernel {N : ℝ → ℝ≥0∞} (S : Kernel ℝ (Space d)) (t : ℝ≥0)
    (κ : Space d → ℝ) (hp : 0 < p) (he : M =ᵐ[dt] N) :
    (∫⁻ s, M s ^ p * (kPower (stopKernel S t) κ 2 s + kPower (stopKernel S t) κ p s) ∂dt) =
    ∫⁻ s in Ioc 0 (t:ℝ), N s ^ p * (kPower S κ 2 s + kPower S κ p s) := by
  rw [← dt_window,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr_ae
  filter_upwards [he] with s h
  rw [h,kPower_stopKernel S t κ hp,kPower_stopKernel S t κ zero_lt_two]
  by_cases hs : s ∈ Ioc 0 (t:ℝ) <;> simp [hs]

variable [IsSFiniteKernel S]

theorem moment_estimates_at (hw : ξ.White) (hp : 2 ≤ p) (hk : Measurable κ)
    (hz : ξ.Predictable Z) (a : HypothesisA P Z g)
    (hC : C ≠ ∞) (hu : ∀ᵐ s ∂volume.restrict (Ioc 0 (t:ℝ)), spatialSup P p Z s ≤ C)
    (he : (∫⁻ s in Ioc 0 (t:ℝ), kPower S κ 2 s) ≠ ∞)
    (hi : ξ.IsIntegral (upTo t (lift S κ Z)) I) :
    moment P p I ≤ rosConstant ξ.ν p *
      max 1 ((∫⁻ s in Ioc 0 (t:ℝ), kPower S κ 2 s) ^ (p/2-1)) *
      (∫⁻ s in Ioc 0 (t:ℝ), spatialSup P p Z s ^ p * (kPower S κ 2 s + kPower S κ p s)) ∧
    moment P p I ≤ rosConstant ξ.ν p *
      ((∫⁻ s in Ioc 0 (t:ℝ), spatialSup P p Z s ^ (2:ℝ) * kPower S κ 2 s) ^ (p/2) +
        ∫⁻ s in Ioc 0 (t:ℝ), spatialSup P p Z s ^ p * kPower S κ p s) := by
  let _ := ξ.isProbability
  have h₀ : 0 < p := lt_of_lt_of_le zero_lt_two hp
  have hm := a.spatialSup hz.measurable h₀
  have hv := hm.ae_eq_mk.symm
  have hM := spatialSup_envelope hz.measurable h₀ hv
  have h₂ := (weighted_stopKernel S t κ zero_lt_two hv).trans_ne (window_finite zero_lt_two hC hu he)
  rw [← lift_stopKernel] at hi
  have h₁ := momentOnInterval hw hp hk hz hm.measurable_mk hM h₂ hi
  have h := momentIntegral hw hp hk hz hm.measurable_mk hM h₂ hi
  rw [total_stopKernel S t κ zero_lt_two,mixed_stopKernel S t κ h₀ hv] at h₁
  rw [weighted_stopKernel S t κ zero_lt_two hv,weighted_stopKernel S t κ h₀ hv] at h
  exact ⟨h₁,h⟩

theorem moment_finite_at (hw : ξ.White) (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞)
    (hk : Measurable κ) (hz : ξ.Predictable Z) (a : HypothesisA P Z g)
    (hC : C ≠ ∞) (hu : ∀ᵐ s ∂volume.restrict (Ioc 0 (t:ℝ)), spatialSup P p Z s ≤ C)
    (he : (∫⁻ s in Ioc 0 (t:ℝ), kPower S κ 2 s) ≠ ∞)
    (hf : (∫⁻ s in Ioc 0 (t:ℝ), kPower S κ p s) ≠ ∞)
    (hi : ξ.IsIntegral (upTo t (lift S κ Z)) I) :
    moment P p I ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (rosConstant_finite hw hp hm)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.rpow_ne_top_of_nonneg (by linarith : 0 ≤ p/2)
      (window_finite zero_lt_two hC hu he),window_finite (by linarith) hC hu hf⟩))
    (moment_estimates_at hw hp hk hz a hC hu he hi).2

/-- Remark 5 on the same time window, including the zero-energy case. -/
theorem deterministic_criterion_at (hw : ξ.White) (hk : Measurable κ)
    (hn : ∀ x, 0 ≤ κ x) (hv : ξ.ν ≠ 0)
    (hf : (∫⁻ s in Ioc 0 (t:ℝ), kPower S κ 2 s) ≠ ∞)
    (hi : ξ.IsIntegral (upTo t (lift S κ (fun _ => 1))) I) (hp : 2 ≤ p) :
    ((∫⁻ s in Ioc 0 (t:ℝ), kPower S κ 2 s) = 0 → I =ᵐ[P] 0) ∧
    ((∫⁻ s in Ioc 0 (t:ℝ), kPower S κ 2 s) ≠ 0 →
      (moment P p I ≠ ∞ ↔ markMoment ξ.ν p ≠ ∞ ∧
        (∫⁻ s in Ioc 0 (t:ℝ), kPower S κ p s) ≠ ∞)) := by
  rw [← lift_stopKernel] at hi
  rw [← total_stopKernel S t κ zero_lt_two] at hf ⊢
  rw [← total_stopKernel S t κ (zero_lt_two.trans_le hp)]
  exact ⟨fun h => deterministic_zero hw hk hn h hi,
    fun h => deterministic_criterion hw hk hn hf h hv hi hp⟩

end BJ2026
