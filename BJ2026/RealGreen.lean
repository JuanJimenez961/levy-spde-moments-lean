module

public import BJ2026.DistributionColumn
public import BJ2026.RegularDistribution

/-!
# Reality of a distribution and the Hermitian symmetry of its smooth symbol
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

theorem schwartz_fourier_twice (φ : 𝓢(Space d,ℂ)) (x : Space d) :
    𝓕 (𝓕 φ) x = φ (-x) := by
  simpa only [schwartz_inverse_neg,neg_neg] using
    (schwartz_inverse_neg (𝓕 φ) (-x)).symm.trans (congrArg (fun u : 𝓢(Space d,ℂ) => u (-x))
      (fourierInv_fourier_eq φ))

theorem GreenSymbol.real_iff (H : GreenSymbol G g) :
    RealDistribution G ↔ ∀ u, g (-u) = conj (g u) := by
  have hc := H.choose.1.continuous
  constructor
  · intro hG
    have hl : Continuous (fun u => g (-u)) := hc.comp continuous_neg
    have hr : Continuous (fun u => conj (g u)) := Complex.continuous_conj.comp hc
    suffices e : (fun u => g (-u)) =ᵐ[volume] (fun u => conj (g u)) from
      congrFun ((hl.ae_eq_iff_eq volume hr).mp e)
    refine schwartz_unique hl.locallyIntegrable hr.locallyIntegrable fun φ => ?_
    have e := hG (𝓕 (barTest φ))
    rw [H.on_test,H.on_test,← integral_conj,← integral_neg_eq_self] at e
    simpa only [inv_bar,schwartz_fourier_twice,fourierInv_fourier_eq,barTest_apply,
      neg_neg,map_mul,starRingEnd_self_apply] using e
  · intro he φ
    rw [H.on_test,H.on_test,← integral_conj,← integral_neg_eq_self]
    simp only [inv_bar,he,map_mul]
    simp only [schwartz_inverse_neg]

variable {F : ℝ → Space d → ℂ} {U : ℝ → 𝓢'(Space d,ℂ)}

/-- The measurable real Green family and the local spectral condition
supply every field of the Fourier formulation. -/
theorem distribution_linear_symbol (A : SpectralPair κ h)
    (H : ∀ t, 0 < t → GreenSymbol (U t) (F t)) (hU : ∀ t, 0 < t → RealDistribution (U t))
    (hm : Measurable (Function.uncurry F))
    (he : ∀ T, 0 < T → (∫⁻ t, ∫⁻ u, ‖F t u‖ₑ ^ (2:ℝ) ∂spectralLaw h ∂during T) ≠ ∞) :
    LinearSymbol F h := by
  refine ⟨hm,A.symbol.1,?_,fun T ht => ?_⟩
  · filter_upwards [show ∀ᵐ t ∂dt, 0 < t from ae_restrict_mem measurableSet_Ioi] with t ht
    filter_upwards [A.hermitian] with u hu
    rw [((H t ht).real_iff.mp (hU t ht)) u,hu,map_mul]
  refine Eq.trans_ne (lintegral_congr fun t => ?_) (he T ht)
  have hf : Measurable (F t) := by
    simpa only [Function.comp_def,Function.uncurry_apply_pair] using!
      hm.comp (measurable_const (a := t) |>.prodMk (measurable_id (α := Space d)))
  rw [spectralLaw,lintegral_withDensity_eq_lintegral_mul volume
    (symbolDensity_meas A.symbol.1) (hf.eNorm.pow_const _)]
  exact lintegral_congr fun _ => mul_comm _ _

theorem heatDistribution_real (d : ℕ) (ht : 0 < t) :
    RealDistribution (heat_spectral d ht).kernel.ofReal.distribution :=
  (heatDistribution_symbol d ht).real_iff.mpr fun _ => by simp [heatH,angular]

theorem waveDistribution_real (d : ℕ) (t : ℝ) :
    RealDistribution (waveDistribution d t) :=
  (waveDistribution_symbol d t).real_iff.mpr fun _ => by simp [waveH,angular]

theorem linear_distribution_solution {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Noise d P} {f : Space d → ℝ}
    (hw : ξ.White) (A : A1 κ h f) (B : SpatialA2 κ h f)
    (H : ∀ t, 0 < t → GreenSymbol (U t) (F t)) (hU : ∀ t, 0 < t → RealDistribution (U t))
    (hm : Measurable (Function.uncurry F))
    (he : ∀ T, 0 < T → (∫⁻ t, ∫⁻ u, ‖F t u‖ₑ ^ (2:ℝ) ∂spectralLaw h ∂during T) ≠ ∞) :
    ∃ D V, FourierColumn F h D ∧ ξ.Predictable V ∧ LinearSolution ξ D V ∧
      MeanContinuous P V ∧ (∀ v, Equivariant ξ v V) ∧
      (∀ a, RealDeterministic ξ h (lagSymbol F a) (pt V a)) ∧
      (∀ᵐ t ∂dt, ∃ hi : MemLp (fun x => (D (t,x) : ℂ)) 2 volume,
        TransposedConvolution (U t) A.a.kernel.ofReal.distribution
          (Lp.toTemperedDistribution (hi.toLp (fun x => (D (t,x) : ℂ))))) := by
  have b := distribution_linear_symbol A.a H hU hm he
  obtain ⟨D,V,hD,hp,hs,hc,he,hf⟩ := linear_deterministic_solution hw A B b
  exact ⟨D,V,hD,hp,hs,hc,he,fun a => (hf a).2.2,hD.transposed A.a b H⟩

end BJ2026
