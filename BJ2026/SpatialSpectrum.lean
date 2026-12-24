module

public import BJ2026.ShiftedGram

/-!
# Integrating a character against the previous spectral measure
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ} {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
    {μ τ : Measure (Space d)} {x y r ζ : Space d}

/-- Nonnegative function and its finite representing measure. -/
structure Represented (F : Space d → ℝ≥0∞) (τ : Measure (Space d)) : Prop where
  finite : IsFiniteMeasure τ
  meas : Measurable F
  point (r : Space d) : F r ≠ ∞
  fourier (r : Space d) : (∫ ζ, phase r ζ ∂τ) = ((F r).toReal : ℂ)

variable {F : Space d → ℝ≥0∞}

theorem Represented.mass (b : Represented F τ) : τ univ = F 0 := by
  let _ := b.finite
  have he := b.fourier 0
  simp [phase] at he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (b.point 0)).mp he

theorem Represented.one (d : ℕ) :
    Represented (fun _ : Space d => 1) (Measure.dirac 0) :=
  ⟨inferInstance,measurable_const,fun _ => ENNReal.one_ne_top,fun _ => by simp [phase]⟩

theorem spatialStep_prod [SFinite μ] (hk : Measurable κ) (hf : Measurable F) (r : Space d) :
    spatialStep μ κ F r =
    ∫⁻ p, F (gap r p) * auto κ (gap r p) ∂μ.prod μ :=
  (lintegral_prod _ ((hf.mul (auto_meas hk)).comp (gap_meas r)).aemeasurable).symm

theorem bounded_character {I : Type*} [MeasurableSpace I] {ν : Measure I}
    {W : I → ℝ≥0∞} {φ : I → ℂ} (hm : Measurable W) (hf : Measurable φ)
    (h : ∀ i, ‖φ i‖ = 1) (hi : (∫⁻ i, W i ∂ν) ≠ ∞) :
    Integrable (fun i => φ i * ((W i).toReal : ℂ)) ν := by
  refine ⟨(hf.mul (Complex.continuous_ofReal.measurable.comp hm.ennreal_toReal)).aestronglyMeasurable,
    (hasFiniteIntegral_def _ _).mpr ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun i => ?_) (lt_top_iff_ne_top.mpr hi)
  simp only [← ofReal_norm,norm_mul,h,one_mul,Complex.norm_real,
    Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

theorem represented_integral {I : Type*} [MeasurableSpace I] {ν : Measure I}
    {W : I → ℝ≥0∞} {u : I → ℂ} (hm : Measurable W) (hi : Integrable u ν)
    (he : ∀ᵐ i ∂ν, W i ≠ ∞ ∧ u i = ((W i).toReal : ℂ)) :
    (∫⁻ i, W i ∂ν) ≠ ∞ ∧ (∫ i, u i ∂ν) = ((∫⁻ i, W i ∂ν).toReal : ℂ) := by
  have h : u =ᵐ[ν] fun i => ((W i).toReal : ℂ) := he.mono fun i hi => hi.2
  constructor
  · refine ne_top_of_le_ne_top (hasFiniteIntegral_def _ _ |>.mp hi.2).ne
      (lintegral_mono_ae ?_)
    filter_upwards [he] with i he
    simp only [he.2,eNorm_complex_ofReal,Real.eNorm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal he.1,le_refl]
  · rw [integral_congr_ae h,integral_complex_ofReal,integral_toReal hm.aemeasurable
      (he.mono fun _ h => lt_top_iff_ne_top.mpr h.1)]

theorem phase_meas₂ {I : Type*} [MeasurableSpace I] {f g : I → Space d}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun i => phase (f i) (g i) := by
  simpa only [Function.comp_def] using (phase_continuous (d := d)).measurable.comp (hf.prodMk hg)

theorem spatial_mix (b : RapidMeasure μ) (a : SpectralPair κ h)
    (hn : ∀ v, 0 ≤ κ v) (hc : spatialCost μ κ ≠ ∞)
    (c : Represented F τ) (r : Space d) :
    spatialStep μ κ F r ≠ ∞ ∧
    (∫ ζ, ∫ ξ, phase r (ξ+ζ) * ((freqWeight μ h ζ ξ).toReal : ℂ) ∂volume ∂τ) =
      ((spatialStep μ κ F r).toReal : ℂ) := by
  let _ := b.finite
  let _ := c.finite
  have hm := (auto_meas a.kernel.1).comp (gap_meas r)
  have hf := gap_auto_finite a.kernel.1 hc r
  let H (ζ : Space d) (p : Space d × Space d) :=
    phase (gap r p) ζ * ((auto κ (gap r p)).toReal : ℂ)
  have hi : Integrable (Function.uncurry H) (τ.prod (μ.prod μ)) := by
    have ha : Measurable (fun z : Space d × Space d × Space d => auto κ (gap r z.2)) :=
      hm.comp measurable_snd
    refine bounded_character ha (phase_meas₂ ((gap_meas r).comp measurable_snd)
      measurable_fst) (fun z => phase_norm _ _) ?_
    rw [lintegral_prod _ ha.aemeasurable]
    simp only [lintegral_const]
    exact ENNReal.mul_ne_top hf (measure_ne_top _ _)
  simp_rw [spatial_character b a hn hc r]
  rw [integral_integral_swap hi,spatialStep_prod a.kernel.1 c.meas]
  refine represented_integral (W := fun p => F (gap r p)*auto κ (gap r p))
    (u := fun p => ∫ ζ, H ζ p ∂τ) ((c.meas.comp (gap_meas r)).mul hm) hi.integral_prod_right ?_
  filter_upwards [ae_lt_top hm hf] with p hp
  refine ⟨ENNReal.mul_ne_top (c.point _) hp.ne,?_⟩
  simp only [H,integral_mul_const,c.fourier,ENNReal.toReal_mul,Complex.ofReal_mul]

end BJ2026
