module

public import BJ2026.Lag
public import BJ2026.Modification

/-!
# Hypothesis B and its physical-space consequences
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {Z Y U : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)}
    {p q t T β η : ℝ} {C : ℝ≥0∞} {a : ST d}


variable {h : Space d → ℂ}

/-- Local finiteness of the pth kernel integral. At p = 2 this is the
physical version of the linear integrability condition. -/
def LocMoment (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) (p : ℝ) :=
  ∀ T : ℝ, 0 < T → kernelMoment G κ p T ≠ ∞

theorem LocMoment.finite (m : LocMoment G κ p) (t : ℝ) :
    kernelMoment G κ p t ≠ ∞ := by
  rcases lt_or_ge 0 t with ht | ht
  · exact m t ht
  · simp [kernelMoment,during_zero ht]

/-- At time zero we require only a continuous extension for each frequency.
The choice of a measure representing the kernel at zero is immaterial. -/
structure HypothesisB (G : Kernel ℝ (Space d)) (h : Space d → ℂ) : Prop where
  rapid : ∀ t, 0 < t → RapidMeasure (G t)
  linear : ∀ T, 0 < T → (∫⁻ r, spectralPower (G r) h ∂during T) ≠ ∞
  bounded : ∀ T, 0 < T → ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ t ∈ Ioc 0 T, mass G t ≤ K
  continuous : ∀ w, ∃ F : ℝ → ℂ, ContinuousOn F (Ici 0) ∧
    ∀ t, 0 < t → F t = measureFT (G t) w
  majorant : ∃ ε : ℝ, 0 < ε ∧ ∃ k : Kernel ℝ (Space d), IsSFiniteKernel k ∧
    (∀ t, 0 < t → RapidMeasure (k t)) ∧
    (∀ t, 0 < t → ∀ u ∈ Icc 0 ε, ∀ w,
      ‖measureFT (G (t+u)) w - measureFT (G t) w‖ ≤ ‖measureFT (k t) w‖) ∧
    ∀ T, 0 < T → (∫⁻ t, spectralPower (k t) h ∂during T) ≠ ∞

/-- Data for stochastic convolution alone. -/
structure LinearData (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) : Prop where
  meas : Measurable κ
  even : Function.Even κ
  linear : LocMoment G κ 2

/-- The iteration uses only these consequences of Hypothesis B. -/
structure KernelData (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) : Prop extends LinearData G κ where
  drift : ∀ T, (∫⁻ r, mass G r ∂during T) ≠ ∞

variable [IsSFiniteKernel G]

theorem kernelMoment_spectral (hr : ∀ t, 0 < t → RapidMeasure (G t)) (hk : SpectralPair κ h)
    (hn : ∀ x, 0 ≤ κ x) (t : ℝ) :
    kernelMoment G κ 2 t = ∫⁻ s, spectralPower (G s) h ∂during t := by
  apply lintegral_congr_ae
  filter_upwards [during_mem t] with s hs
  exact kPower_spectral (hr s hs.1) hk hn

theorem HypothesisB.data (b : HypothesisB G h) (hk : SpectralPair κ h)
    (hn : ∀ x, 0 ≤ κ x) (he : Function.Even κ) : KernelData G κ := by
  refine ⟨⟨hk.kernel.1,he,fun t ht => ?_⟩,fun t => ?_⟩
  · rw [kernelMoment_spectral b.rapid hk hn]
    exact b.linear t ht
  · rcases lt_or_ge 0 t with ht | ht
    · obtain ⟨K,hK,h⟩ := b.bounded t ht
      refine ne_top_of_le_ne_top (b := ∫⁻ _ : ℝ, K ∂during t) ?_ (lintegral_mono_ae ?_)
      · rw [lintegral_const]
        exact ENNReal.mul_ne_top hK (measure_ne_top _ _)
      · filter_upwards [during_mem t] with r hr
        exact h r ⟨hr.1,hr.2.le⟩
    · simp [during_zero ht]

omit [IsSFiniteKernel G] in
theorem LinearData.total (b : LinearData G κ) (a : ST d) :
    totalKernel (lag G a) κ 2 ≠ ∞ := by
  rw [lag_total G b.meas b.even (by norm_num)]
  exact b.linear.finite _

end BJ2026
