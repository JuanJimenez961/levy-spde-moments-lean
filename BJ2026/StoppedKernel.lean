module

public import BJ2026.SpatialSupremum

/-!
# Time restriction for the two moment estimates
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

def stopKernel (S : Kernel ℝ (Space d)) (t : ℝ≥0) : Kernel ℝ (Space d) :=
  Kernel.piecewise (measurableSet_Ioc (a := 0) (b := (t:ℝ))) S 0

instance [IsSFiniteKernel S] : IsSFiniteKernel (stopKernel S t) := by
  unfold stopKernel
  infer_instance

theorem dt_window (t : ℝ≥0) :
    dt.restrict (Ioc 0 (t:ℝ)) = volume.restrict (Ioc 0 (t:ℝ)) := by
  rw [dt,Measure.restrict_restrict measurableSet_Ioc,inter_eq_self_of_subset_left Ioc_subset_Ioi_self]

omit [MeasurableSpace Ω] in
theorem lift_stopKernel (S : Kernel ℝ (Space d)) (t : ℝ≥0) (κ : Space d → ℝ)
    (Z : LevyIntegration.Field d Ω) :
    lift (stopKernel S t) κ Z = upTo t (lift S κ Z) := by
  ext1 z
  by_cases h : z.1.1 ∈ Ioc 0 (t:ℝ)
  · rw [upTo,indicator_of_mem (show z ∈ {z : ST d × Ω | 0 < z.1.1 ∧ z.1.1 ≤ (t:ℝ)} from h),
      lift,stopKernel,Kernel.piecewise_apply,ite_eq_left h]
    rfl
  rw [upTo,indicator_of_notMem
    (show z ∉ {z : ST d × Ω | 0 < z.1.1 ∧ z.1.1 ≤ (t:ℝ)} from h),lift,stopKernel,
    Kernel.piecewise_apply,ite_eq_right h,zero_apply,integral_zero_measure]

theorem kPower_stopKernel (S : Kernel ℝ (Space d)) (t : ℝ≥0) (κ : Space d → ℝ)
    (hp : 0 < p) (s : ℝ) :
    kPower (stopKernel S t) κ p s = (Ioc 0 (t:ℝ)).indicator (kPower S κ p) s := by
  by_cases hs : s ∈ Ioc 0 (t:ℝ)
  · simp only [indicator_of_mem hs,kPower,profile,stopKernel,Kernel.piecewise_apply,ite_eq_left hs]
  simp only [indicator_of_notMem hs,kPower,profile,stopKernel,Kernel.piecewise_apply,ite_eq_right hs,
    zero_apply,lintegral_zero_measure,ENNReal.zero_rpow_of_pos hp,lintegral_zero]

theorem total_stopKernel (S : Kernel ℝ (Space d)) (t : ℝ≥0) (κ : Space d → ℝ)
    (hp : 0 < p) :
    totalKernel (stopKernel S t) κ p = ∫⁻ s in Ioc 0 (t:ℝ), kPower S κ p s := by
  rw [totalKernel,funext (kPower_stopKernel S t κ hp),lintegral_indicator measurableSet_Ioc,
    dt_window]

theorem weighted_stopKernel {N : ℝ → ℝ≥0∞} (S : Kernel ℝ (Space d))
    (t : ℝ≥0) (κ : Space d → ℝ) (hp : 0 < p) (he : M =ᵐ[dt] N) :
    weighted (stopKernel S t) κ M p = ∫⁻ s in Ioc 0 (t:ℝ), N s ^ p * kPower S κ p s := by
  rw [weighted,← dt_window,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr_ae
  filter_upwards [he] with s h
  rw [h,kPower_stopKernel S t κ hp]
  by_cases hs : s ∈ Ioc 0 (t:ℝ) <;> simp [hs]

theorem window_finite (hp : 0 < p) (hC : C ≠ ∞)
    (hM : ∀ᵐ s ∂volume.restrict (Ioc 0 (t:ℝ)), M s ≤ C)
    (he : (∫⁻ s in Ioc 0 (t:ℝ), kPower S κ p s) ≠ ∞) :
    (∫⁻ s in Ioc 0 (t:ℝ), M s ^ p * kPower S κ p s) ≠ ∞ := by
  have hf := ENNReal.rpow_ne_top_of_nonneg hp.le hC
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hf he)
  rw [← lintegral_const_mul' _ _ hf]
  exact lintegral_mono_ae (hM.mono fun _ h => mul_le_mul_left (ENNReal.rpow_le_rpow h hp.le) _)

end BJ2026
