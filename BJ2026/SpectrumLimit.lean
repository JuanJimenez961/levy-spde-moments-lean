module

public import BJ2026.Taper
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Bochner representation. Compactness and normalization of Fourier measures
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ}


open scoped Topology
variable {τ σ : Measure (Space d)} {g : Space d → ℝ}

def freqScale : ℝ := -(2 * Real.pi)
theorem freqScale_ne : freqScale ≠ 0 := by unfold freqScale; exact neg_ne_zero.mpr (by positivity)

def characters (τ : Measure (Space d)) (r : Space d) := ∫ ξ, phase r ξ ∂τ

theorem characters_charFun (τ : Measure (Space d)) (r : Space d) :
    characters τ r = charFun τ (freqScale • r) := by
  rw [characters,charFun_apply]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [phase,Real.fourierChar_apply,real_inner_smul_right,freqScale,real_inner_comm r ξ,
    mul_neg,neg_mul]

theorem charFun_characters (τ : Measure (Space d)) (r : Space d) :
    charFun τ r = characters τ (freqScale⁻¹ • r) := by
  rw [characters_charFun,smul_inv_smul₀ freqScale_ne]

theorem characters_continuous (τ : Measure (Space d)) [IsFiniteMeasure τ] :
    Continuous (characters τ) := by
  simp only [funext (characters_charFun τ)]
  exact continuous_charFun.comp (show Continuous (fun r : Space d => freqScale • r) by fun_prop)

theorem characters_zero (τ : Measure (Space d)) : characters τ 0 = (τ.real univ : ℂ) := by
  simp [characters,phase]

theorem characters_smul (τ : Measure (Space d)) {c : ℝ} (hc : 0 ≤ c) (r : Space d) :
    characters (ENNReal.ofReal c • τ) r = (c : ℂ) * characters τ r := by
  rw [characters,integral_smul_measure,ENNReal.toReal_ofReal hc,Complex.real_smul]
  rfl

theorem Spectrum.unique [IsFiniteMeasure τ] [IsFiniteMeasure σ]
    (a : Spectrum g τ) (b : Spectrum g σ) : τ = σ := by
  apply Measure.ext_of_charFun
  ext1 r
  rw [charFun_characters,charFun_characters σ]
  exact (a _).trans (b _).symm

theorem Spectrum.continuous [IsFiniteMeasure τ] (a : Spectrum g τ) : Continuous g := by
  have e : g = fun r => (characters τ r).re :=
    funext fun r => by rw [characters,a,Complex.ofReal_re]
  rw [e]
  exact Complex.continuous_re.comp (characters_continuous τ)

theorem Spectrum.symmetric [IsFiniteMeasure τ] (a : Spectrum g τ) :
    τ.map Neg.neg = τ := by
  apply Spectrum.unique _ a
  intro r
  have hm : Measurable (fun ξ => phase r ξ) := by
    have h0 : Measurable (fun ξ : Space d => (r,ξ)) := by fun_prop
    simpa only [Function.comp_def] using (phase_continuous (d := d)).measurable.comp h0
  rw [integral_map measurable_neg.aemeasurable hm.aestronglyMeasurable]
  have he (ξ) : phase r (-ξ) = conj (phase r ξ) := by
    rw [phase_symm,phase_neg,phase_symm]
  simp only [he,integral_conj,a r,Complex.conj_ofReal]

theorem spectral_limit (ν : ℕ → ProbabilityMeasure (Space d)) {f : Space d → ℂ}
    (hc : ContinuousAt f 0)
    (he : ∀ r, Tendsto (fun n => characters (ν n) r) atTop (𝓝 (f r))) :
    ∃ ρ : ProbabilityMeasure (Space d), ∀ r, characters ρ r = f r := by
  let p := fun r : Space d => f (freqScale⁻¹ • r)
  have hp : ContinuousAt p 0 := by
    have hh : Continuous (fun r : Space d => freqScale⁻¹ • r) := by fun_prop
    exact ContinuousAt.comp (g := f) (by simpa using hc) hh.continuousAt
  have hm (r) : Tendsto (fun n => charFun (ν n) r) atTop (𝓝 (p r)) := by
    simp only [charFun_characters]
    exact he _
  have ht := isTightMeasureSet_of_tendsto_charFun hp hm
  have hk : IsCompact (closure (range ν)) :=
    isCompact_closure_of_isTightMeasureSet (by simpa [Set.range] using ht)
  obtain ⟨ρ,-,u,hu,hlim⟩ := hk.tendsto_subseq (x := ν)
    (fun n => subset_closure (mem_range_self n))
  refine ⟨ρ,fun r => ?_⟩
  have hv := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hlim (freqScale • r)
  simp only [Function.comp_apply,← characters_charFun] at hv
  exact tendsto_nhds_unique hv ((he r).comp hu.tendsto_atTop)

theorem probability_normalize (τ : Measure (Space d)) [IsFiniteMeasure τ] {c : ℝ}
    (hc : 0 < c) (ht : characters τ 0 = (c : ℂ)) :
    ∃ ρ : ProbabilityMeasure (Space d), ∀ r, characters ρ r = characters τ r / (c : ℂ) := by
  have he : τ.real univ = c := Complex.ofReal_injective ((characters_zero τ).symm.trans ht)
  have hu : τ univ = ENNReal.ofReal c := by
    rw [← he,Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hi : IsProbabilityMeasure (ENNReal.ofReal c⁻¹ • τ) := by
    constructor
    rw [smul_apply,smul_eq_mul,hu,ENNReal.ofReal_inv_of_pos hc]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hc) ENNReal.ofReal_ne_top
  refine ⟨⟨_,hi⟩,fun r => ?_⟩
  rw [ProbabilityMeasure.coe_mk,characters_smul τ (inv_nonneg.mpr hc.le),
    Complex.ofReal_inv,div_eq_mul_inv,mul_comm]

end BJ2026
