module

public import BJ2026.OpenTests
public import BJ2026.MeasureSpectrum

/-!
# A measurable spectral kernel under Hypothesis A

The simultaneous representatives are obtained by inverting Schwartz
tests. The exceptional time set is made measurable before extension by zero.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ}


theorem spectral_inversion (τ : Measure (Space d)) [IsFiniteMeasure τ] (φ : 𝓢(Space d,ℂ)) :
    (∫ ξ, φ ξ ∂τ) = ∫ r, 𝓕⁻ φ r * characters τ r := by
  have he := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Space d))
    Real.continuous_fourierChar (innerSL ℝ).continuous₂
    ((𝓕⁻ φ).integrable (μ := volume)) (integrable_const (μ := τ) (1:ℂ))
  simp only [smul_eq_mul,mul_one] at he
  have h1 : VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ (Space d))
      (𝓕⁻ φ : 𝓢(Space d,ℂ)) = ⇑φ := by
    change 𝓕 (⇑(𝓕⁻ φ : 𝓢(Space d,ℂ))) = _
    rw [← fourier_coe,fourier_fourierInv_eq]
  have h2 : VectorFourier.fourierIntegral Real.fourierChar τ (innerₗ (Space d)).flip
      (fun _ => (1:ℂ)) = characters τ := by
    ext1 r
    simp only [VectorFourier.fourierIntegral,LinearMap.flip_apply,Circle.smul_def,smul_eq_mul,
      mul_one,characters,phase]
    rfl
  rw [h1,h2] at he
  exact he

theorem measurable_of_characters {A : Type*} [MeasurableSpace A] {τ : A → Measure (Space d)}
    [∀ s, IsFiniteMeasure (τ s)]
    (h : Measurable (fun p : A × Space d => characters (τ p.1) p.2)) :
    Measurable τ := by
  apply measurable_of_schwartz
  intro φ
  simp_rw [spectral_inversion]
  exact (((𝓕⁻ φ).continuous.measurable.comp measurable_snd).mul
    h).stronglyMeasurable.integral_prod_right'.measurable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : LevyIntegration.Field d Ω}
    {g : ℝ → Space d → ℝ}

def uncentered (P : Measure Ω) (Z : LevyIntegration.Field d Ω) (p : ℝ × Space d) :=
  ∫ ω, Z (p,ω) * Z ((p.1,0),ω) ∂P

theorem uncentered_meas [SFinite P] (h : Measurable Z) : Measurable (uncentered P Z) :=
  (h.mul (h.comp ((measurable_fst.fst.prodMk measurable_const).prodMk
    measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable

theorem HypothesisA.spectralKernel [IsFiniteMeasure P] (a : HypothesisA P Z g) (hz : Measurable Z) :
    ∃ τ : Kernel ℝ (Space d), (∀ s, IsFiniteMeasure (τ s)) ∧
      ∀ᵐ s ∂dt, Spectrum (g s) (τ s) := by
  obtain ⟨D,hsub,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp a)
  have ho (s : ℝ) (hs : s ∉ D) : Stationary P (timeSlice Z s) (g s) :=
    Classical.byContradiction fun h => hs (hsub h)
  have he (s : ℝ) : ∃ σ : Measure (Space d), IsFiniteMeasure σ ∧
      Spectrum (fun r => Dᶜ.indicator (fun t => uncentered P Z (t,r)) s) σ := by
    by_cases hs : s ∈ D
    · exact ⟨0,inferInstance,fun r => by simp [hs]⟩
    obtain ⟨σ,hσ,h⟩ := (ho s hs).spectrum
    refine ⟨σ,hσ,fun r => ?_⟩
    dsimp only
    rw [indicator_of_mem (mem_compl hs)]
    have ht : uncentered P Z (s,r) = g s r := by
      simpa only [uncentered,timeSlice,sub_zero] using (ho s hs).eq r 0
    rw [ht]
    exact h r
  choose τ hfin hτ using he
  let _ : ∀ s, IsFiniteMeasure (τ s) := hfin
  have ht : Measurable τ := by
    apply measurable_of_characters
    have e : (fun p : ℝ × Space d => characters (τ p.1) p.2) =
        fun p => Complex.ofReal ((Prod.fst ⁻¹' Dᶜ).indicator (uncentered P Z) p) := by
      ext1 p
      rw [characters,hτ p.1 p.2]
      by_cases h : p.1 ∈ D <;> simp [indicator,h]
    rw [e]
    exact Complex.continuous_ofReal.measurable.comp
      ((uncentered_meas hz).indicator (measurable_fst hm.compl))
  refine ⟨⟨τ,ht⟩,hfin,?_⟩
  have ha : ∀ᵐ s ∂dt, s ∉ D := by simpa [ae_iff] using hn
  filter_upwards [ha] with s hs
  intro r
  change (∫ ξ, phase r ξ ∂τ s) = _
  rw [hτ s r]
  dsimp only
  rw [indicator_of_mem (mem_compl hs)]
  apply congrArg Complex.ofReal
  simpa only [uncentered,timeSlice,sub_zero] using (ho s hs).eq r 0

end BJ2026
