module

public import BJ2026.VarianceScale
public import BJ2026.ComplexEnergy

/-!
# Remark 2. The real subspace of the spectral L² space
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace Topology
variable {d : ℕ} {κ f : Space d → ℝ} {h : Space d → ℂ}
    {I : Type*} [mI : MeasurableSpace I] {ν : Measure I} {μ : Measure (Space d)}
    {U V : Lp ℂ 2 (ν.prod μ)} {F : I × Space d → ℂ}

theorem A1.neg_spectral (A : A1 κ h f) : Measure.IsNegInvariant (spectralLaw h) := by
  constructor
  change (spectralLaw h).map Neg.neg = spectralLaw h
  ext s hs
  rw [Measure.map_apply measurable_neg hs,spectralLaw,
    withDensity_apply _ (measurable_neg hs),withDensity_apply _ hs,
    ← lintegral_indicator (measurable_neg hs),← lintegral_indicator hs,
    ← lintegral_neg_eq_self]
  refine lintegral_congr_ae ?_
  filter_upwards [A.a.hermitian] with x hx
  by_cases hxs : x ∈ s <;> simp [indicator,hxs,symbolDensity,hx,← ofReal_norm]

instance sigma_spectral (h : Space d → ℂ) : SigmaFinite (spectralLaw h) :=
  SigmaFinite.withDensity_of_ne_top' fun x => by
    rw [density_ennreal]
    exact ENNReal.ofReal_ne_top

def reflectFreq (I : Type*) (d : ℕ) (z : I × Space d) := (z.1,-z.2)

theorem reflectFreq_meas : Measurable (reflectFreq I d) :=
  measurable_fst.prodMk measurable_snd.neg

theorem reflectFreq_embed : MeasurableEmbedding (reflectFreq I d) := by
  let e : I × Space d ≃ᵐ I × Space d :=
    ⟨⟨reflectFreq I d,reflectFreq I d,fun z => by simp [reflectFreq],
      fun z => by simp [reflectFreq]⟩,reflectFreq_meas,reflectFreq_meas⟩
  exact e.measurableEmbedding

def HermitianRep (ν : Measure I) (μ : Measure (Space d)) (F : I × Space d → ℂ) :=
  ∀ᵐ z ∂ν.prod μ, F (reflectFreq I d z) = conj (F z)

variable [SFinite ν] [SFinite μ] [Measure.IsNegInvariant μ]

theorem reflectFreq_preserving :
    MeasurePreserving (reflectFreq I d) (ν.prod μ) (ν.prod μ) :=
  (MeasurePreserving.id ν).prod (Measure.measurePreserving_neg μ)

def flipFrequency (ν : Measure I) (μ : Measure (Space d)) [SFinite ν] [SFinite μ]
    [Measure.IsNegInvariant μ] :
    Lp ℂ 2 (ν.prod μ) →L[ℝ] Lp ℂ 2 (ν.prod μ) :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ reflectFreq_preserving).toContinuousLinearMap

def conjugateFrequency (ν : Measure I) (μ : Measure (Space d)) :
    Lp ℂ 2 (ν.prod μ) →L[ℝ] Lp ℂ 2 (ν.prod μ) :=
  Complex.conjCLE.toContinuousLinearMap.compLpL _ _

theorem hermitian_iff (U : Lp ℂ 2 (ν.prod μ)) :
    HermitianRep ν μ U ↔ flipFrequency ν μ U = conjugateFrequency ν μ U := by
  have hf : ⇑(flipFrequency ν μ U) =ᵐ[ν.prod μ] ⇑U ∘ reflectFreq I d :=
    Lp.coeFn_compMeasurePreserving U reflectFreq_preserving
  have hc : ⇑(conjugateFrequency ν μ U) =ᵐ[ν.prod μ] fun z => conj (U z) :=
    Complex.conjCLE.toContinuousLinearMap.coeFn_compLp U
  refine ⟨fun h => Lp.ext (hf.trans (EventuallyEq.trans h hc.symm)),fun h => ?_⟩
  rw [h] at hf
  exact hf.symm.trans hc

theorem HermitianRep.congr (h : HermitianRep ν μ F) {G : I × Space d → ℂ}
    (he : F =ᵐ[ν.prod μ] G) : HermitianRep ν μ G := by
  filter_upwards [h,he,reflectFreq_preserving.quasiMeasurePreserving.ae he] with z hz h1 h2
  rw [← h2,← h1,hz]

theorem hermitian_span {ι : Type*} {v : ι → Lp ℂ 2 (ν.prod μ)}
    (hv : ∀ i, HermitianRep ν μ (v i)) (hu : U ∈ closedSpan v) : HermitianRep ν μ U := by
  simp only [hermitian_iff] at hv ⊢
  refine closedSpan_induction (p := fun x => flipFrequency ν μ x = conjugateFrequency ν μ x)
    hv (by simp) ?_ ?_ (isClosed_eq (flipFrequency ν μ).continuous
      (conjugateFrequency ν μ).continuous) hu
  · intro x y hx hy
    rw [map_add,map_add,hx,hy]
  · intro r x hx
    rw [map_smul,map_smul,hx]

omit [SFinite ν] [SFinite μ] [Measure.IsNegInvariant μ] in
theorem real_spec_inner (U V : Lp ℂ 2 (ν.prod μ)) :
    ⟪U,V⟫ = (inner ℂ U V).re := by
  rw [L2.inner_def,L2.inner_def]
  exact integral_re (L2.integrable_inner (𝕜 := ℂ) U V)

theorem hermitian_inner (hu : HermitianRep ν μ U) (hv : HermitianRep ν μ V) :
    inner ℂ U V = (↑⟪U,V⟫ : ℂ) := by
  have hc : conj (inner ℂ U V) = inner ℂ U V := by
    rw [L2.inner_def,← integral_conj]
    refine Eq.trans ?_ (reflectFreq_preserving.integral_comp reflectFreq_embed _)
    refine integral_congr_ae ?_
    filter_upwards [hu,hv] with z hz hz'
    simp only [RCLike.inner_apply,hz,hz',map_mul]
  rw [real_spec_inner]
  exact (Complex.conj_eq_iff_re.mp hc).symm

end BJ2026
