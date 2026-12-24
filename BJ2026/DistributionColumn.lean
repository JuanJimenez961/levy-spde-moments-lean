module

public import BJ2026.WaveMultiplier
public import BJ2026.LinearFrequency

/-!
# Identification of the space-time column with the transposed convolution, almost everywhere in time
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace Topology Real
variable {d : ℕ} {g h : Space d → ℂ} {κ : Space d → ℝ}
    {G S : 𝓢'(Space d,ℂ)} {φ ψ : 𝓢(Space d,ℂ)} {x y : Space d} {s t : ℝ}

theorem SpectralPair.distribution (A : SpectralPair κ h) :
    𝓕 A.kernel.ofReal.distribution = A.symbol.distribution := by
  ext1 φ
  change A.kernel.ofReal.distribution (𝓕 φ) = A.symbol.distribution φ
  rw [tempered.distribution_apply,tempered.distribution_apply]
  exact A.eq.test φ

theorem heatDistribution_symbol (d : ℕ) (ht : 0 < t) :
    GreenSymbol (heat_spectral d ht).kernel.ofReal.distribution (heatH d t) := by
  refine ⟨heatH_multiplier d ht.le,?_⟩
  rw [(heat_spectral d ht).distribution]
  ext1 φ
  rw [tempered.distribution_apply]
  exact (Function.HasTemperateGrowth.toTemperedDistribution_apply volume
    (heatH_multiplier d ht.le) φ).symm

theorem GreenSymbol.color_test (H : GreenSymbol G g) (A : SpectralPair κ h)
    (hS : TransposedConvolution G A.kernel.ofReal.distribution S) (φ : 𝓢(Space d,ℂ)) :
    𝓕 S φ = ∫ u, φ u * (g u * h u) := by
  rw [H.fourier_convolution hS,A.distribution,TemperedDistribution.smulLeftCLM_apply_apply,
    tempered.distribution_apply]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [smulLeftCLM_apply_apply H.choose,smul_eq_mul]
  ring

theorem GreenSymbol.color_representative (H : GreenSymbol G g) (A : SpectralPair κ h)
    (hS : TransposedConvolution G A.kernel.ofReal.distribution S)
    {D : Space d → ℂ} (ht : WeakTransform D (fun u => g u * h u))
    (hi : MemLp D 2 volume) : S = Lp.toTemperedDistribution (hi.toLp D) := by
  apply (fourierEquiv ℂ 𝓢'(Space d,ℂ)).injective
  change 𝓕 S = 𝓕 (Lp.toTemperedDistribution (hi.toLp D))
  ext1 φ
  rw [H.color_test A hS,← ht.test φ,TemperedDistribution.fourier_apply,
    Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [hi.coeFn_toLp] with u hu
  rw [hu,smul_eq_mul]

variable {D : ST d → ℝ} {F : ℝ → Space d → ℂ} {U : ℝ → 𝓢'(Space d,ℂ)}

theorem FourierColumn.transposed (b : FourierColumn F h D) (A : SpectralPair κ h)
    (s : LinearSymbol F h) (H : ∀ t, 0 < t → GreenSymbol (U t) (F t)) :
    ∀ᵐ t ∂dt, ∃ hi : MemLp (fun x => (D (t,x) : ℂ)) 2 volume,
      TransposedConvolution (U t) A.kernel.ofReal.distribution (Lp.toTemperedDistribution
        (hi.toLp (fun x => (D (t,x) : ℂ)))) := by
  filter_upwards [b.transform,s.mem,show ∀ᵐ t ∂dt, 0 < t from ae_restrict_mem measurableSet_Ioi]
    with t ht hm hp
  have hi := ht.memLp.mpr hm
  have hS := (H t hp).transpose A.kernel.ofReal.distribution
  exact ⟨hi,((H t hp).color_representative A hS ht hi) ▸ hS⟩

end BJ2026
