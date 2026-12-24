module

public import BJ2026.WeightedTime
public import BJ2026.SpatialSpectrum

/-!
# The signed physical identity for the twisted spectral energy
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
open scoped ComplexConjugate

theorem twistedPower_freqWeight [SFinite μ] [SFinite τ] (hh : Measurable h) :
    twistedPower μ h τ = ∫⁻ ζ, ∫⁻ ξ, freqWeight μ h ζ ξ ∂volume ∂τ := by
  have hm : Measurable (Function.uncurry (freqWeight μ h)) :=
    ((measureFT_meas.comp (measurable_snd.add measurable_fst)).mul
      (hh.comp measurable_snd)).eNorm.pow_const _
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun ξ => ?_
  simp only [freqWeight,eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  exact (lintegral_mul_const _
    ((measureFT_meas.comp (measurable_const.add measurable_id)).eNorm.pow_const (2:ℝ))).symm

theorem spectralPower_auto [SFinite μ] (b : RapidMeasure μ) (hk : SpectralPair κ h)
    (hp : ∀ x, 0 ≤ κ x) :
    spectralPower μ h = ∫⁻ y, ∫⁻ z, auto κ (y-z) ∂μ ∂μ := by
  rw [← spatial_power b hk hp]
  simpa only [positiveConv,one_mul] using
    auto_energy hk.kernel.1 (measurable_const (a := (1:ℝ≥0∞))) μ

theorem spectralPower_auto_finite (b : RapidMeasure μ) (hk : SpectralPair κ h)
    (hp : ∀ x, 0 ≤ κ x) (he : spectralPower μ h ≠ ∞) :
    ∀ᵐ p ∂μ.prod μ, auto κ (p.1-p.2) ≠ ∞ := by
  let _ := b.finite
  have hm : Measurable (fun p : Space d × Space d => auto κ (p.1-p.2)) :=
    (auto_meas hk.kernel.1).comp (measurable_fst.sub measurable_snd)
  rw [spectralPower_auto b hk hp] at he
  exact (ae_lt_top hm ((lintegral_prod _ hm.aemeasurable).trans_ne he)).mono fun _ h => h.ne

theorem spatial_character_zero (b : RapidMeasure μ) (hk : SpectralPair κ h)
    (hp : ∀ x, 0 ≤ κ x) (he : spatialCost μ κ ≠ ∞) (ζ : Space d) :
    (↑(∫⁻ ξ, freqWeight μ h ζ ξ).toReal : ℂ) =
      ∫ p, phase (gap 0 p) ζ * ((auto κ (gap 0 p)).toReal : ℂ) ∂μ.prod μ := by
  let _ := b.finite
  have hm : Measurable (freqWeight μ h ζ) :=
    ((measureFT_meas.comp (measurable_id.add measurable_const)).mul hk.symbol.1).eNorm.pow_const _
  have ht := ae_lt_top hm (ne_top_of_le_ne_top he (freqWeight_le b hk ζ))
  rw [← spatial_character b hk hp he 0 ζ,← integral_toReal hm.aemeasurable ht,
    ← integral_complex_ofReal]
  simp [phase]

/-- Only the second moment is stationary. The integrand of the last
integral may have both signs. Its autocorrelation is finite almost
everywhere for the product measure by spectralPower_auto_finite. -/
theorem twisted_physical [IsProbabilityMeasure P] [IsFiniteMeasure τ]
    (a : Stationary P Y₀ g₀) (b : RapidMeasure μ) (c : Spectrum g₀ τ)
    (hk : SpectralPair κ h) (hp : ∀ x, 0 ≤ κ x) (he : spectralPower μ h ≠ ∞) :
    Integrable (fun p : Space d × Space d => g₀ (p.1-p.2) * (auto κ (p.1-p.2)).toReal)
      (μ.prod μ) ∧
    (power2 ((spectralLaw h).conv τ) (measureFT μ)).toReal =
      (∫ y, ∫ z, g₀ (y-z) * (auto κ (y-z)).toReal ∂μ ∂μ) ∧
    power2 ((spectralLaw h).conv τ) (measureFT μ) ≤
      ENNReal.ofReal (g₀ 0) * spectralPower μ h := by
  let _ := b.finite
  have hs : spatialCost μ κ ≠ ∞ := (spatial_power b hk hp).trans_ne he
  have hf := gap_auto_finite hk.kernel.1 hs 0
  let H (ζ : Space d) (p : Space d × Space d) :=
    phase (gap 0 p) ζ * ((auto κ (gap 0 p)).toReal : ℂ)
  have hi : Integrable (Function.uncurry H) (τ.prod (μ.prod μ)) := by
    have ha : Measurable (fun z : Space d × Space d × Space d => auto κ (gap 0 z.2)) :=
      ((auto_meas hk.kernel.1).comp (gap_meas 0)).comp measurable_snd
    refine bounded_character ha (phase_meas₂ ((gap_meas 0).comp measurable_snd)
      measurable_fst) (fun z => phase_norm _ _) ?_
    rw [lintegral_prod _ ha.aemeasurable]
    simp only [lintegral_const]
    exact ENNReal.mul_ne_top hf (measure_ne_top _ _)
  let F (p : Space d × Space d) := g₀ (p.1-p.2) * (auto κ (p.1-p.2)).toReal
  have e (p : Space d × Space d) : (∫ ζ, H ζ p ∂τ) = (F p : ℂ) := by
    simp only [H,integral_mul_const,F,Complex.ofReal_mul]
    rw [c (gap 0 p),show gap 0 p = -(p.1-p.2) by unfold gap; abel,a.even,auto_even]
  have hi' : Integrable F (μ.prod μ) := by
    refine hi.integral_prod_right.re.congr ?_
    filter_upwards with p
    exact congrArg Complex.re (e p)
  rw [← twistedPower_conv hk.symbol.1]
  refine ⟨hi',?_,twistedPower_le a b c hk hp⟩
  have hm : Measurable (Function.uncurry (freqWeight μ h)) :=
    ((measureFT_meas.comp (measurable_snd.add measurable_fst)).mul
      (hk.symbol.1.comp measurable_snd)).eNorm.pow_const _
  have hfm : Measurable (fun ζ => ∫⁻ ξ, freqWeight μ h ζ ξ) := hm.lintegral_prod_right'
  have ht : ∀ᵐ ζ ∂τ, (∫⁻ ξ, freqWeight μ h ζ ξ) < ∞ :=
    ae_of_all _ fun ζ => lt_of_le_of_lt (freqWeight_le b hk ζ) (lt_top_iff_ne_top.mpr hs)
  rw [twistedPower_freqWeight hk.symbol.1,← integral_toReal hfm.aemeasurable ht,
    ← integral_prod _ hi']
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,← integral_complex_ofReal]
  simp_rw [spatial_character_zero b hk hp hs]
  rw [integral_integral_swap hi]
  exact integral_congr_ae (ae_of_all _ e)

end BJ2026
