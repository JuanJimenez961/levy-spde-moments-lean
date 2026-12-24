module

public import BJ2026.FrequencyKernel

/-!
# Testing the frequency recursion and bounding its total mass
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ} {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
    {μ τ : Measure (Space d)} {x y r ζ : Space d}

variable {ρ : Kernel ℝ (Space d)} {t s : ℝ}

variable [IsSFiniteKernel G] [IsSFiniteKernel ρ]

theorem advance_test (hh : Measurable h) {F : Space d → ℝ≥0∞} (hf : Measurable F) (t : ℝ) :
    (∫⁻ u, F u ∂advance G h ρ t) =
      ∫⁻ s, ∫⁻ ζ, ∫⁻ ξ, freqWeight (G (t-s)) h ζ ξ * F (ξ+ζ) ∂volume ∂ρ s ∂during t := by
  have hm : Measurable (moveWeight G h t) := (moveWeight_meas hh).comp measurable_prodMk_left
  have hF : Measurable (fun z : FreqVariables d => F (newFreq z)) := hf.comp newFreq_meas
  rw [advance_apply hh,lintegral_map hf newFreq_meas,lintegral_withDensity_eq_lintegral_mul _
    hm hF]
  have hm' : Measurable (fun z => moveWeight G h t z * F (newFreq z)) :=
    hm.mul (hf.comp newFreq_meas)
  simp only [Pi.mul_apply]
  rw [Measure.lintegral_compProd hm']
  refine lintegral_congr fun s => ?_
  rw [freqSpace_apply]
  exact lintegral_prod _ (hm'.comp measurable_prodMk_left).aemeasurable

theorem advance_mass (hh : Measurable h) (ρ : Kernel ℝ (Space d)) [IsSFiniteKernel ρ] (t : ℝ) :
    advance G h ρ t univ =
      ∫⁻ s, ∫⁻ ζ, ∫⁻ ξ, freqWeight (G (t-s)) h ζ ξ ∂volume ∂ρ s ∂during t := by
  simpa only [lintegral_one,mul_one] using advance_test (G := G) (ρ := ρ) hh
    (measurable_const (a := (1:ℝ≥0∞))) t

theorem advance_bound (a : SpectralPair κ h) (b : ∀ r, 0 < r → RapidMeasure (G r))
    {C : ℝ≥0∞} (hr : ∀ s ∈ Ioo 0 t, ρ s univ ≤ C) :
    advance G h ρ t univ ≤ kernelMoment G κ 2 t * C := by
  have hm : Measurable fun s => kPower G κ 2 (t-s) :=
    (kPower_meas G a.kernel.1 2).comp (measurable_const.sub measurable_id)
  rw [advance_mass a.symbol.1,kernelMoment,← during_flip t (kPower G κ 2),← lintegral_mul_const _ hm]
  apply lintegral_mono_ae
  filter_upwards [during_mem t] with s hs
  refine (lintegral_mono (μ := ρ s) fun ζ => freqWeight_le (b _ (sub_pos.mpr hs.2)) a ζ).trans ?_
  rw [lintegral_const]
  exact mul_le_mul_right (hr s hs) _

theorem freqChain_bound (a : SpectralPair κ h) (b : ∀ r, 0 < r → RapidMeasure (G r))
    (n : ℕ) (t : ℝ) :
    freqChain G h n t univ ≤ kernelMoment G κ 2 t ^ n := by
  induction n generalizing t with
  | zero => simp [freqChain]
  | succ n ih =>
    rw [freqChain,pow_succ']
    apply advance_bound a b
    exact fun s hs => (ih s).trans (pow_le_pow_left' (lintegral_mono'
      (during_mono hs.2.le) (le_refl _)) n)

theorem freqChain_finite (a : SpectralPair κ h) (b : ∀ r, 0 < r → RapidMeasure (G r))
    (hJ : LocMoment G κ 2) (n : ℕ) (t : ℝ) :
    IsFiniteMeasure (freqChain G h n t) :=
  ⟨lt_of_le_of_lt (freqChain_bound a b n t)
    (lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top (hJ.finite t)))⟩

omit [IsSFiniteKernel ρ] in
theorem move_integral (hh : Measurable h) (ρ : Kernel ℝ (Space d)) (t : ℝ) :
    (∫⁻ z, moveWeight G h t z ∂during t ⊗ₘ freqSpace ρ) = advance G h ρ t univ := by
  rw [advance_apply hh,Measure.map_apply newFreq_meas MeasurableSet.univ,
    preimage_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]

theorem lag_cost_finite (hk : Measurable κ) (hJ : LocMoment G κ 2) (t : ℝ) :
    ∀ᵐ s ∂during t, spatialCost (G (t-s)) κ ≠ ∞ := by
  have he : (∫⁻ s, kPower G κ 2 (t-s) ∂during t) ≠ ∞ := by
    rw [during_flip]
    exact hJ.finite t
  have hm : Measurable fun s => kPower G κ 2 (t-s) :=
    (kPower_meas G hk 2).comp (measurable_const.sub measurable_id)
  exact (ae_lt_top hm he).mono fun _ h => h.ne

end BJ2026
