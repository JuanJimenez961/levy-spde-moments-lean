module

public import BJ2026.SpectralSections

/-!
# Predictable distribution-valued representatives and their exact range
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap MeasurableSpace
open scoped ComplexConjugate RealInnerProductSpace Topology
variable {d : ℕ} {κ f : Space d → ℝ} {h : Space d → ℂ}
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {D E : Set (Space d)}

variable {g : Space d → ℂ} {R : 𝓢'(Space d,ℂ)}
    {T : PredSite ξ → 𝓢'(Space d,ℂ)} {F : PredSite ξ × Space d → ℂ}

structure RegularSpectrum (R : 𝓢'(Space d,ℂ)) (g : Space d → ℂ) : Prop where
  real : RealDistribution R
  localInt : LocallyIntegrable g volume
  pair : ∀ φ : 𝓢(Space d,ℂ), 𝓕 R φ = ∫ x, φ x * g x

theorem RegularSpectrum.inverse (H : RegularSpectrum R g) (φ : 𝓢(Space d,ℂ)) :
    R φ = ∫ x, 𝓕⁻ φ x * g x := by
  simpa only [TemperedDistribution.fourier_apply,fourier_fourierInv_eq] using H.pair (𝓕⁻ φ)

theorem RegularSpectrum.hermitian (H : RegularSpectrum R g) :
    ∀ᵐ u ∂volume, g (-u) = conj (g u) := by
  have hn : LocallyIntegrable (fun u => g (-u)) volume := by
    refine locallyIntegrable_iff.mpr fun K hk => ?_
    let e : Space d ≃ᵐ Space d :=
      ⟨⟨Neg.neg,Neg.neg,neg_neg,neg_neg⟩,measurable_neg,measurable_neg⟩
    exact ((Measure.measurePreserving_neg volume).integrableOn_image e.measurableEmbedding).mp
      (H.localInt.integrableOn_isCompact (hk.image continuous_neg))
  have hc : LocallyIntegrable (fun u => conj (g u)) volume :=
    locallyIntegrable_iff.mpr fun _ hk => integrable_bar (H.localInt.integrableOn_isCompact hk)
  refine schwartz_unique hn hc ?_
  suffices e : ∀ φ : 𝓢(Space d,ℂ), (∫ u, 𝓕 φ u * g (-u)) = ∫ u, 𝓕 φ u * conj (g u)
    from fun φ => by simpa only [fourier_fourierInv_eq] using e (𝓕⁻ φ)
  intro φ
  have e := congrArg (conj : ℂ → ℂ) (H.real φ)
  rw [H.inverse,starRingEnd_self_apply,H.inverse] at e
  simp only [inv_bar,← integral_conj,map_mul,starRingEnd_self_apply] at e
  rw [e,← integral_neg_eq_self]
  simp only [neg_neg,fourier_coe,fourierInv_coe,Real.fourierInv_eq_fourier_neg]

structure PredictableDistribution (ξ : Noise d P) (T : PredSite ξ → 𝓢'(Space d,ℂ))
    (F : PredSite ξ × Space d → ℂ) : Prop where
  predictable : ∀ φ, Measurable (fun i => T i φ)
  meas : Measurable F
  regular : ∀ i, RegularSpectrum (T i) (fun u => F (i,u))

theorem PredictableDistribution.hermitian (H : PredictableDistribution ξ T F) (h : Space d → ℂ) :
    HermitianRep (predLaw ξ) (spectralLaw h) F := by
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (H.meas.comp reflectFreq_meas)
    (Complex.continuous_conj.measurable.comp H.meas))).mpr ?_
  exact ae_of_all _ fun i => ae_iff.mpr (withDensity_absolutelyContinuous _ _
    (ae_iff.mp (H.regular i).hermitian))

theorem PredictableDistribution.mem (H : PredictableDistribution ξ T F)
    (b : CellDomain ξ κ (fun _ => 1)) (B : A1 κ h f) (hn : ∀ x, 0 ≤ κ x)
    (hw : ξ.White) (hp : ξ.variance ≠ 0)
    (hi : ξ.variance * power2 ((predLaw ξ).prod (spectralLaw h)) F ≠ ∞) :
    ∃! X : WhiteL2 d P, X ∈ b.completion ∧
      ⇑(spectralMap b B hn X) =ᵐ[(predLaw ξ).prod (spectralLaw h)] F :=
  spectral_field b B hn H.meas (H.hermitian _) ((variance_finite_iff hw hp _).mp hi)

theorem predictable_inverse (B : SpectralPair κ h) (hr : tempered (invDensity h))
    (hm : Measurable F) :
    ∃ T, PredictableDistribution ξ T (cleanSection h F) := by
  let b := cleanSection_tempered B.symbol.1 hm hr
  let T (i : PredSite ξ) := 𝓕⁻ (b i).distribution
  refine ⟨T,⟨fun φ => ?_,cleanSection_meas B.symbol.1 hm,fun i =>
    ⟨(b i).real_inverse (cleanSection_hermitian B hm i),(b i).local,fun ψ => ?_⟩⟩⟩
  · simp only [T,TemperedDistribution.fourierInv_apply,tempered.distribution_apply]
    exact ((((𝓕⁻ φ : 𝓢(Space d,ℂ)).continuous.measurable.comp measurable_snd).mul
      (cleanSection_meas B.symbol.1 hm)).stronglyMeasurable.integral_prod_right').measurable
  · rw [show T i = 𝓕⁻ (b i).distribution from rfl,fourier_fourierInv_eq]
    exact (b i).distribution_apply ψ

/-- Every element of the completion has a predictable distributional
representative when the reciprocal, extended by zero, is tempered. -/
theorem completion_distribution (b : CellDomain ξ κ (fun _ => 1)) (B : A1 κ h f)
    (hn : ∀ x, 0 ≤ κ x) (hr : tempered (invDensity h))
    (X : WhiteL2 d P) (hx : X ∈ b.completion) :
    ∃ T F, PredictableDistribution ξ T F ∧
      F =ᵐ[(predLaw ξ).prod (spectralLaw h)] ⇑(spectralMap b B hn X) ∧
      ξ.variance * power2 ((predLaw ξ).prod (spectralLaw h)) F = ξ.variance * ‖X‖ₑ ^ (2:ℝ) := by
  let Y := spectralMap b B hn X
  have hm := (Lp.stronglyMeasurable Y).measurable
  have hi := (power2_finite hm.aestronglyMeasurable).mpr (Lp.memLp Y)
  have hh := (spectral_span_iff (predBase ξ) B hn Y).mp ((cell_gram b B hn).realize_mem X)
  have he := cleanSection_eq B.a.symbol.1 hm hi hh
  obtain ⟨T,hT⟩ := predictable_inverse (ξ := ξ) B.a hr hm
  refine ⟨T,_,hT,he,?_⟩
  refine Eq.trans ?_ (spectralMap_energy b B hn hx)
  exact congrArg (ξ.variance * ·) (lintegral_congr_ae
    (he.mono fun z hz => congrArg (fun a : ℂ => ‖a‖ₑ ^ (2:ℝ)) hz))

end BJ2026
