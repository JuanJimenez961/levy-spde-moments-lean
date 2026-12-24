module

public import BJ2026.YoungColumn
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Global measure representation of the positive Green family in Section 5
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

variable {ν : Measure ℝ} {μ μ' : Measure ℝ} {α : ℝ}

variable {e : Equation} {V : LevyIntegration.Field d Ω} {L : ℝ≥0} {f : ℝ → ℝ} {D : ℝ≥0∞}


variable {M H : ℝ → ℝ≥0∞} {X : ℕ → LevyIntegration.Field d Ω} {K : ℝ≥0∞}

open FourierTransform SchwartzMap
open scoped ComplexConjugate
variable {R : ℝ → 𝓢'(Space d,ℂ)} {F : ℝ → Space d → ℂ} {h : Space d → ℂ}

/-- A representative agrees on positive times. For the weighted estimate
no value at time zero is needed. -/
structure GreenFamily (R : ℝ → 𝓢'(Space d,ℂ)) (G : Kernel ℝ (Space d)) : Prop where
  rapid : ∀ t, RapidMeasure (G t)
  outside : ∀ t, t ≤ 0 → G t = 0
  test : ∀ t, 0 < t → ∀ φ : 𝓢(Space d,ℂ), R t φ = ∫ x, φ x ∂G t

theorem positive_family_global (a : ∀ T : ℝ≥0, PositiveFamily R T) :
    ∃! G : Kernel ℝ (Space d), GreenFamily R G := by
  choose K h using fun n : ℕ => (a n).kernel.exists
  let m (t : ℝ) := K ⌈t⌉₊ t
  have hm : Measurable m := by
    have hK : Measurable (fun z : ℕ × ℝ => K z.1 z.2) :=
      measurable_from_prod_countable_right fun n => (K n).measurable
    exact hK.comp ((Measurable.nat_ceil (measurable_id (α := ℝ))).prodMk measurable_id)
  have hr (t) : RapidMeasure (m t) := (h _).rapid _
  have ht (t) (hp : 0 < t) (φ : 𝓢(Space d,ℂ)) : R t φ = ∫ x, φ x ∂m t :=
    (h ⌈t⌉₊).test t ⟨hp,by simpa only [NNReal.coe_natCast] using Nat.le_ceil t⟩ φ
  have h0 (t : ℝ) (hp : t ≤ 0) : m t = 0 :=
    (h _).outside t (fun hh => hp.not_gt hh.1)
  refine ⟨⟨m,hm⟩,⟨hr,h0,ht⟩,fun G b => ?_⟩
  ext t D _
  change G t D = m t D
  rcases lt_or_ge 0 t with hp|hp
  · let _ := (b.rapid t).finite
    let _ := (hr t).finite
    have e : G t = m t := measure_eq_of_schwartz fun φ =>
      (b.test t hp φ).symm.trans (ht t hp φ)
    rw [e]
  rw [b.outside t hp,h0 t hp]

theorem GreenFamily.sfinite (b : GreenFamily R G) : IsSFiniteKernel G :=
  sFinite_of_finite_values (fun t => (b.rapid t).finite)

theorem GreenFamily.symbol (b : GreenFamily R G)
    (hF : ∀ t, 0 < t → GreenSymbol (R t) (F t)) (ht : 0 < t) : measureFT (G t) = F t := by
  let _ := (b.rapid t).finite
  exact (hF t ht).measureFT_eq (b.test t ht)

theorem GreenFamily.linear (b : GreenFamily R G) (hF : ∀ t, 0 < t → GreenSymbol (R t) (F t))
    (A : SpectralPair κ h) (hn : ∀ x, 0 ≤ κ x) (hk : Function.Even κ)
    (he : ∀ T, 0 < T → (∫⁻ t, power2 (spectralLaw h) (F t) ∂during T) ≠ ∞) :
    LinearData G κ := by
  let _ := b.sfinite
  refine ⟨A.kernel.1,hk,fun T ht => ?_⟩
  rw [kernelMoment_spectral (fun t _ => b.rapid t) A hn]
  refine Eq.trans_ne (lintegral_congr_ae ?_) (he T ht)
  filter_upwards [during_mem T] with r hr
  rw [spectralPower,b.symbol hF hr.1]
  exact spectral_product_energy A.symbol.1 (hF r hr.1).choose.1.continuous.measurable

/-- The spatial integral represents the transposed convolution for each
positive lag, even before imposing any time integrability condition. -/
theorem GreenFamily.transposed (b : GreenFamily R G)
    (hF : ∀ t, 0 < t → GreenSymbol (R t) (F t)) (A : SpectralPair κ h)
    {S : 𝓢'(Space d,ℂ)} (ht : 0 < t)
    (hs : TransposedConvolution (R t) A.kernel.ofReal.distribution S) (φ : 𝓢(Space d,ℂ)) :
    S φ = ∫ x, φ x * (detProfile G κ (t,x) : ℂ) := by
  let _ := b.sfinite
  have eh := (hF t ht).color_test A hs (𝓕⁻ φ)
  rw [TemperedDistribution.fourier_apply,fourier_fourierInv_eq,← b.symbol hF ht] at eh
  exact eh.trans ((detProfile_fourier A (b.rapid t)).inverse φ).symm

/-- Proposition 5.5, starting with the distribution family of the notes. -/
theorem distribution_young (hw : ξ.White) (hz : ξ.Predictable Z)
    (a : ∀ T : ℝ≥0, PositiveFamily R T)
    (hF : ∀ t, 0 < t → GreenSymbol (R t) (F t)) (A : SpectralPair κ h)
    (hn : ∀ x, 0 ≤ κ x) (hk : Function.Even κ)
    (he : ∀ T, 0 < T → (∫⁻ t, power2 (spectralLaw h) (F t) ∂during T) ≠ ∞)
    (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞) (hβ : 0 < β)
    (hf : weightedNorm P p β Z ≠ ∞) :
    ∃ G : Kernel ℝ (Space d), GreenFamily R G ∧
      (columnCost (detProfile G κ) p β ≠ ∞ →
        ∃ U, Stochastic ξ G κ Z U ∧ weightedNorm P p β U ≠ ∞ ∧
          weightedNorm P p β U ^ p ≤ rosConstant ξ.ν p *
            columnCost (detProfile G κ) p β * weightedNorm P p β Z ^ p) := by
  obtain ⟨G,b,_⟩ := positive_family_global a
  let _ := b.sfinite
  exact ⟨G,b,fun ha => young_column hw (b.linear hF A hn hk he) hn hz hp hm hβ ha hf⟩

end BJ2026
