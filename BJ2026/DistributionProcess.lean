module

public import BJ2026.FiniteStationary

/-!
# Theorem 3.2 for distributions with assumptions only on the prescribed time interval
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
open FourierTransform SchwartzMap
open scoped ComplexConjugate
variable {T : ℝ≥0} {U : ℝ → 𝓢'(Space d,ℂ)} {F : ℝ → Space d → ℂ}

theorem RepresentsOn.isometry (b : RepresentsOn U S T) (a : PositiveFamily U T)
    (hF : ∀ r ∈ Ioc 0 (T:ℝ), GreenSymbol (U r) (F r))
    {ρ : Kernel ℝ (Space d)} (hσ : ∀ r, IsFiniteMeasure (σ r))
    (hρ : ∀ r, IsFiniteMeasure (ρ r))
    (h1 : ∀ᵐ r ∂dt, Spectrum ((Ioc 0 (T:ℝ)).indicator g r) (σ r))
    (h2 : ∀ r, Spectrum ((Ioc 0 (T:ℝ)).indicator g r) (ρ r)) (h : Space d → ℂ) (ht : t ≤ T) :
    (∫⁻ r in Ioc 0 (t:ℝ), power2 ((spectralLaw h).conv (σ r)) (measureFT (S r))) =
      ∫⁻ r in Ioc 0 (t:ℝ), power2 ((spectralLaw h).conv (ρ r)) (F r) := by
  rw [← dt_window]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae h1] with r hr hr'
  have hrT : r ∈ Ioc 0 (T:ℝ) := ⟨hr.1,hr.2.trans (NNReal.coe_le_coe.mpr ht)⟩
  let _ := hσ r
  let _ := hρ r
  rw [hr'.unique (h2 r),(b.symbol a r hrT).unique (hF r hrT)]

theorem RepresentsOn.envelope (b : RepresentsOn U S T) (a : PositiveFamily U T)
    (hF : ∀ r ∈ Ioc 0 (T:ℝ), GreenSymbol (U r) (F r)) (hh : Measurable h)
    (Z : LevyIntegration.Field d Ω) (P : Measure Ω) (ht : t ≤ T) :
    (∫⁻ r in Ioc 0 (t:ℝ), (⨆ y, moment P 2 (timeSlice (upTo T Z) r y)) * spectralPower (S r) h) =
      ∫⁻ r in Ioc 0 (t:ℝ), (⨆ y, moment P 2 (timeSlice Z r y)) *
        power2 (spectralLaw h) (F r) := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hrT : r ∈ Ioc 0 (T:ℝ) := ⟨hr.1,hr.2.trans (NNReal.coe_le_coe.mpr ht)⟩
  rw [timeSlice_inside hrT,congrFun (b.spectral a hF hh) r,indicator_of_mem hrT]

/-- Theorem 3.2. One element of the completion and one predictable
integrand work for all terminal times. The spectrum of the field and
the Fourier transform of the distribution are identified at every
point of the prescribed interval. -/
theorem distribution_process (hw : ξ.White) (hz : ξ.Predictable Z)
    (z : StationaryOn P Z g T C) (a : PositiveFamily U T)
    (hF : ∀ r ∈ Ioc 0 (T:ℝ), GreenSymbol (U r) (F r)) (A : A1 κ h f)
    (hp : ∀ x, 0 ≤ κ x) (he : (∫⁻ r in Ioc 0 (T:ℝ), power2 (spectralLaw h) (F r)) ≠ ∞) :
    ∃ (S : Kernel ℝ (Space d)) (b : RepresentsOn U S T),
      letI := b.sfinite
      MemLp (detProfile S κ) 2 (base d) ∧
      ξ.Predictable (lift S κ Z) ∧ fieldEnergy (lift S κ Z) P ≠ ∞ ∧
      ∃ (hc : CellDomain ξ κ (upTo T Z)) (hd : Plus P S κ (upTo T Z))
        (hv : hd.vec ∈ hc.completion) (σ : Kernel ℝ (Space d)) (X : ℝ≥0 → Ω → ℝ),
        (∀ r, IsFiniteMeasure (σ r)) ∧ (∀ r ∈ Ioc 0 (T:ℝ), Spectrum (g r) (σ r)) ∧
        ξ.IsIntegralProcess (lift S κ Z) X ∧ Martingale X ξ.F P ∧
        (∀ ω, IsCadlag fun t => X t ω) ∧
        ∀ t ≤ T, X t =ᵐ[P] hc.integralAt hw (hz.upTo T) t ⟨hd.vec,hv⟩ ∧
        (∫ ω, X t ω ∂P) = 0 ∧
        moment P 2 (X t) = markMoment ξ.ν 2 *
          ∫⁻ r in Ioc 0 (t:ℝ), power2 ((spectralLaw h).conv (σ r)) (F r) ∧
        moment P 2 (X t) ≤ markMoment ξ.ν 2 *
          ∫⁻ r in Ioc 0 (t:ℝ), (⨆ y, moment P 2 (timeSlice Z r y)) *
            power2 (spectralLaw h) (F r) := by
  let _ := ξ.isProbability
  obtain ⟨S,b,_⟩ := a.kernel
  let _ := b.sfinite
  obtain ⟨ρ,hρ,_⟩ := z.spectrum hz.measurable
  obtain ⟨hd,hl,hc,hv,hm,σ,X,hσ,hg,hX,hmar,hcad,hi⟩ :=
    measure_process hw (hz.upTo T) (ae_of_all _ (z.stopped hz.measurable)) (ae_of_all _ b.rapid)
      A hp z.finite (ae_of_all _ z.upper) ((b.energy a hF A.a.symbol.1).trans_ne he)
  have hpred := hl.predictable
  have hen := hl.energy
  rw [b.lift_eq] at hX hpred hen
  refine ⟨S,b,hd,hpred,hen,hc,hv,hm,ρ,X,fun r => (hρ r).1,fun r hr => ?_,hX,hmar,hcad,
    fun t ht => ?_⟩
  · simpa only [indicator_of_mem hr] using (hρ r).2
  obtain ⟨hx,hmean,heq,hle⟩ := hi t
  rw [b.isometry a hF hσ (fun r => (hρ r).1) hg (fun r => (hρ r).2) h ht] at heq
  rw [b.envelope a hF A.a.symbol.1 Z P ht] at hle
  exact ⟨hx,hmean,heq,hle⟩

end BJ2026
