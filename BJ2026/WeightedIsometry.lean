module

public import BJ2026.TestModulus

/-!
# The weighted spectral isometry for deterministic tests
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open Metric
open scoped Topology
variable {d : ℕ} {m : Measure (Space d)} {W : Space d → Space d → ℝ≥0∞}
  {F H U V : Space d → ℝ≥0∞} {x y : Space d} {c b M ε : ℝ≥0∞} {R S : ℝ}

open FourierTransform SchwartzMap
open scoped ComplexConjugate Real
variable {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
  {α a t s β : ℝ} {μ : Measure (Space d)}

variable {δ u v r q γ T : ℝ} {C : ℝ≥0∞}

open scoped RealInnerProductSpace
variable {f k : Space d → ℝ} {φ ψ g j : Space d → ℂ}

variable {τ ν : Measure (Space d)} {g₀ : Space d → ℝ} {n : ℕ} {u₀ : 𝓢(Space d,ℂ)}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Space d → Ω → ℝ}
  {G₁ : Space d → Ω → ℂ} {c₁ : ℝ}

/-- A deterministic multiplier can have signs and complex phases. -/
theorem weighted_test_energy [IsFiniteMeasure P] [SFinite μ] [IsFiniteMeasure τ]
    (a : Stationary P Z g₀) (hc : Spectrum g₀ τ) (b : Rapid μ φ) (hk : SpectralPair κ h) :
    (∫⁻ ω, power2 volume
      (cConv μ (fun y => φ y * (Z y ω : ℂ)) (complexify κ)) ∂P) =
      power2 ((spectralLaw h).conv τ) (massFT μ φ) := by
  let U (ξ : Space d) (ω : Ω) := massFT μ (fun y => φ y * (Z y ω : ℂ)) ξ
  have hu : Measurable (Function.uncurry U) := by
    have hm : Measurable (fun p : (Space d × Ω) × Space d =>
        phase p.2 p.1.1 * (φ p.2 * (Z p.2 p.1.2 : ℂ))) :=
      (phase_continuous.measurable.comp (measurable_snd.prodMk measurable_fst.fst)).mul
        ((b.meas.comp measurable_snd).mul
          (a.meas.comp (measurable_snd.prodMk measurable_fst.snd)).complex_ofReal)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have he : (∫⁻ ω, power2 volume
      (cConv μ (fun y => φ y * (Z y ω : ℂ)) (complexify κ)) ∂P) =
      ∫⁻ ξ, power2 P (U ξ) * ‖h ξ‖ₑ ^ (2:ℝ) := by
    rw [← power2_swap P hu hk.symbol.1]
    apply lintegral_congr_ae
    filter_upwards [a.test_rapid b] with ω hω
    exact (hk.eq.conv hk.kernel.ofReal hk.symbol hω).energy
  have hm : Measurable (fun p : Space d × Space d => ‖massFT μ φ (p.1+p.2)‖ₑ ^ (2:ℝ)) :=
    ((massFT_meas b.meas).comp (measurable_fst.add measurable_snd)).eNorm.pow_const _
  rw [he,power2,Measure.lintegral_conv ((massFT_meas b.meas).eNorm.pow_const (2:ℝ)),spectralLaw,
    lintegral_withDensity_eq_lintegral_mul _ (symbolDensity_meas hk.symbol.1)
      (hm.lintegral_prod_right' (ν := τ))]
  refine lintegral_congr fun ξ => ?_
  change power2 P (fun ω => massFT μ (fun y => φ y * (Z y ω : ℂ)) ξ) * _ = _
  rw [frequency_energy_weighted b a hc]
  exact mul_comm _ _

theorem real_weighted_test [IsFiniteMeasure P] [IsFiniteMeasure τ] (a : Stationary P Z g₀)
    (hc : Spectrum g₀ τ) (hk : SpectralPair κ h)
    (b : Rapid volume (complexify k)) :
    (∫⁻ ω, moment volume 2 (spConv κ volume (fun y => k y * Z y ω)) ∂P) =
      power2 ((spectralLaw h).conv τ) (𝓕 (complexify k)) := by
  rw [← massFT_volume,← weighted_test_energy a hc b hk]
  refine lintegral_congr fun ω => ?_
  have he : (fun y => complexify k y * (Z y ω : ℂ)) =
      complexify (fun y => k y * Z y ω) := by
    ext1 y
    simp only [complexify,Complex.ofReal_mul]
  simp only [he,cConv_real,power2_complexify]

variable {Y : LevyIntegration.Field d Ω} {gT : ℝ → Space d → ℝ}
  {Φ : ST d → ℝ} {σ : Kernel ℝ (Space d)}

def spatialFT (Φ : ST d → ℝ) (s : ℝ) := 𝓕 (complexify (fun y => Φ (s,y)))

theorem weighted_spectral_energy [IsFiniteMeasure P] (a : HypothesisA P Y gT)
    (hz : Measurable Y) (hc : ∀ᵐ s ∂dt, IsFiniteMeasure (σ s) ∧ Spectrum (gT s) (σ s))
    (hk : SpectralPair κ h) (hm : Measurable Φ)
    (b : ∀ᵐ s ∂dt, Rapid volume (complexify (fun y => Φ (s,y)))) :
    fieldEnergy (color κ ((Φ ∘ Prod.fst) * Y)) P =
      ∫⁻ s, power2 ((spectralLaw h).conv (σ s)) (spatialFT Φ s) ∂dt := by
  have hF : Measurable ((Φ ∘ Prod.fst) * Y) := (hm.comp measurable_fst).mul hz
  have hC : Measurable (color κ ((Φ ∘ Prod.fst) * Y)) := lift_meas (spaceVolume d) hk.kernel.1 hF
  rw [fieldEnergy_time hC]
  apply lintegral_congr_ae
  filter_upwards [a,hc,b] with s hs hσ hb
  let _ := hσ.1
  exact real_weighted_test hs hσ.2 hk hb

end BJ2026
