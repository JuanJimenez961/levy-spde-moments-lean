module

public import BJ2026.PowerEstimate
public import BJ2026.KernelSemigroup
public import WavePLC.Initial.One
public import WavePLC.Radial

/-!
# Spatial estimates for the heat and wave densities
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
open scoped Real
variable {a b p q t s : ℝ}
variable {c u r₀ β : ℝ} {F : ℝ → ℝ≥0∞} {C : ℝ≥0∞}

/-- Spatial q-th power of the density of G, before convolution. -/
def DensityEstimate (G : Kernel ℝ (Space d)) (q a : ℝ) :=
  ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ t, 0 < t → ∃ f : Space d → ℝ≥0∞, Measurable f ∧
    G t = spatialLaw f ∧ (∫⁻ x, f x ^ q) ≤ C * timePower a t

theorem DensityEstimate.bessel (h : DensityEstimate G p b) (ha : 0 < a)
    (hp : 1 ≤ p) (hb : -1 < b) :
    PowerEstimate (kPower G (BJ2026.bessel d a) p) (1+b) := by
  obtain ⟨C,hC,h⟩ := h
  refine PowerEstimate.from_bound hb hC fun t ht => ?_
  obtain ⟨f,hf,hg,he⟩ := h t ht
  exact (kPower_bessel ha hp hf hg).trans he

theorem DensityEstimate.riesz (h : DensityEstimate G q b) (r : RieszRange d a p q)
    (hb : -1 < b*q⁻¹*p) :
    PowerEstimate (kPower G (BJ2026.riesz d a) p) (1+b*q⁻¹*p) := by
  obtain ⟨C,hC,h⟩ := h
  have hq := zero_lt_one.trans r.source
  have hp := r.target
  have hB := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp.le (rieszBound_finite r))
    (ENNReal.rpow_ne_top_of_nonneg hp.le
      (ENNReal.rpow_ne_top_of_nonneg (inv_pos.mpr hq).le hC))
  refine PowerEstimate.from_bound hb hB fun t ht => ?_
  obtain ⟨f,hf,hg,he⟩ := h t ht
  have hn : spatialNorm q f ≤ C^q⁻¹ * timePower (b*q⁻¹) t := by
    rw [← timePower_pow,← ENNReal.mul_rpow_of_nonneg _ _ (inv_pos.mpr hq).le]
    exact ENNReal.rpow_le_rpow he (inv_pos.mpr hq).le
  have hf' := ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (inv_pos.mpr hq).le hC) (timePower_finite _ ht)) hn
  refine (kPower_riesz r hf hg hf').trans ?_
  rw [mul_assoc,← timePower_pow,← ENNReal.mul_rpow_of_nonneg (C^q⁻¹) _ hp.le]
  exact mul_le_mul_right (ENNReal.rpow_le_rpow hn hp.le) _

theorem heat_density (d : ℕ) (hp : 0 < p) :
    DensityEstimate (heatG d) p ((d:ℝ)*(1-p)/2) :=
  ⟨heatConstant d p,ENNReal.ofReal_ne_top,fun t ht =>
    ⟨_,(heat_continuous d t).measurable.eNorm,heatG_apply d ht,(heat_power d hp ht).le⟩⟩

def waveG1 := physicalKernel WavePLC.greenOne 0
def waveG2 := physicalKernel WavePLC.greenTwo 0

instance : IsSFiniteKernel waveG1 := by unfold waveG1; infer_instance
instance : IsSFiniteKernel waveG2 := by unfold waveG2; infer_instance

theorem greenOne_joint : Measurable (Function.uncurry WavePLC.greenOne) :=
  Measurable.ite (measurableSet_lt measurable_snd.norm measurable_fst)
    measurable_const measurable_const

theorem greenTwo_joint : Measurable (Function.uncurry WavePLC.greenTwo) := by
  unfold WavePLC.greenTwo Function.uncurry
  exact Measurable.ite (measurableSet_lt measurable_snd.norm measurable_fst)
    (by fun_prop) measurable_const

theorem waveG1_apply (ht : 0 < t) :
    waveG1 t = spatialLaw (fun x => ‖WavePLC.greenOne t x‖ₑ) :=
  physicalKernel_pos greenOne_joint _ ht

theorem waveG2_apply (ht : 0 < t) :
    waveG2 t = spatialLaw (fun x => ‖WavePLC.greenTwo t x‖ₑ) :=
  physicalKernel_pos greenTwo_joint _ ht

theorem waveG1_density (hp : 0 < p) : DensityEstimate waveG1 p 1 := by
  refine ⟨ENNReal.ofReal ((2:ℝ)^(1-p)),ENNReal.ofReal_ne_top,fun t ht =>
    ⟨_,(greenOne_joint.comp measurable_prodMk_left).eNorm,waveG1_apply ht,?_⟩⟩
  change WavePLC.cost volume p (WavePLC.greenOne t) ≤ _
  rw [WavePLC.greenOne_power hp ht,ENNReal.ofReal_mul (by positivity),timePower,ENNReal.rpow_one]

theorem waveG2_density (hp : 0 < p) (hp' : p < 2) :
    DensityEstimate waveG2 p (2-p) := by
  refine ⟨ENNReal.ofReal ((2*π)^(1-p)/(2-p)),ENNReal.ofReal_ne_top,fun t ht =>
    ⟨_,(greenTwo_joint.comp measurable_prodMk_left).eNorm,waveG2_apply ht,?_⟩⟩
  change WavePLC.cost volume p (WavePLC.greenTwo t) ≤ _
  rw [WavePLC.greenTwo_mass hp hp' ht,timePower,ENNReal.ofReal_rpow_of_pos ht,
    ← ENNReal.ofReal_mul (by have := sub_pos.mpr hp'; positivity)]
  exact le_of_eq (by congr 1; ring)

end BJ2026
