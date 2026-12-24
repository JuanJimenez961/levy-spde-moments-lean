module

public import BJ2026.SpatialSpectrum
public import Mathlib.Probability.Kernel.WithDensity

/-!
# The measurable kernel of successive frequency sums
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

variable {ρ : Kernel ℝ (Space d)} {t s : ℝ}

def duringK : Kernel ℝ ℝ :=
  Kernel.withDensity (Kernel.const ℝ volume)
    (fun t => (Ioo 0 t).indicator (fun _ => 1))

instance : IsSFiniteKernel duringK := by
  refine Kernel.IsSFiniteKernel.withDensity _ fun t s => ?_
  simp only [indicator]
  split <;> simp

theorem duringK_apply (t : ℝ) : duringK t = during t := by
  have hm : Measurable (Function.uncurry (fun t : ℝ => (Ioo 0 t).indicator
      (fun _ => (1 : ℝ≥0∞)))) := by
    exact measurable_const.indicator ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst))
  rw [duringK,Kernel.withDensity_apply _ hm,Kernel.const_apply,withDensity_indicator measurableSet_Ioo]
  exact withDensity_one

theorem ft_kernel_meas (G : Kernel ℝ (Space d)) [IsSFiniteKernel G] :
    Measurable (fun z : ST d => measureFT (G z.1) z.2) := by
  have hm : Measurable (fun z : ST d × Space d => phase z.2 z.1.2 * 1) :=
    (phase_meas₂ measurable_snd measurable_fst.snd).mul measurable_const
  exact (hm.stronglyMeasurable.integral_kernel_prod_right'
    (κ := G.comap Prod.fst measurable_fst)).measurable

theorem freqWeight_meas {I : Type*} [MeasurableSpace I] {f : I → ℝ}
    {x y : I → Space d} [IsSFiniteKernel G] (hh : Measurable h)
    (hf : Measurable f) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun i => freqWeight (G (f i)) h (x i) (y i)) :=
  (((ft_kernel_meas G).comp (hf.prodMk (hy.add hx))).mul (hh.comp hy)).eNorm.pow_const _

abbrev FreqVariables (d : ℕ) := ℝ × Space d × Space d

def freqSpace (ρ : Kernel ℝ (Space d)) : Kernel ℝ (Space d × Space d) :=
  ρ ×ₖ Kernel.const ℝ volume

instance (ρ : Kernel ℝ (Space d)) : IsSFiniteKernel (freqSpace ρ) := by
  unfold freqSpace
  infer_instance

theorem freqSpace_apply (ρ : Kernel ℝ (Space d)) [IsSFiniteKernel ρ] (s : ℝ) :
    freqSpace ρ s = (ρ s).prod volume := by rw [freqSpace,Kernel.prod_apply,Kernel.const_apply]

def freqBase (ρ : Kernel ℝ (Space d)) : Kernel ℝ (FreqVariables d) :=
  duringK ⊗ₖ Kernel.prodMkLeft ℝ (freqSpace ρ)

instance (ρ : Kernel ℝ (Space d)) : IsSFiniteKernel (freqBase ρ) := by
  unfold freqBase
  infer_instance

theorem freqBase_apply (ρ : Kernel ℝ (Space d)) (t : ℝ) :
    freqBase ρ t = during t ⊗ₘ freqSpace ρ := by
  ext D hD
  rw [freqBase,Kernel.compProd_apply hD,Measure.compProd_apply hD,duringK_apply]
  exact lintegral_congr fun s => rfl

def moveWeight (G : Kernel ℝ (Space d)) (h : Space d → ℂ) (t : ℝ) (z : FreqVariables d) :=
  freqWeight (G (t-z.1)) h z.2.1 z.2.2

theorem moveWeight_meas [IsSFiniteKernel G] (hh : Measurable h) :
    Measurable (Function.uncurry (moveWeight G h)) :=
  freqWeight_meas hh (measurable_fst.sub measurable_snd.fst) measurable_snd.snd.fst
    measurable_snd.snd.snd

theorem moveWeight_finite (G : Kernel ℝ (Space d)) (h : Space d → ℂ) (t : ℝ) (z : FreqVariables d) :
    moveWeight G h t z ≠ ∞ :=
  ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top

def newFreq (z : FreqVariables d) := z.2.2 + z.2.1
theorem newFreq_meas : Measurable (newFreq (d := d)) := measurable_snd.snd.add measurable_snd.fst

def advance (G : Kernel ℝ (Space d)) (h : Space d → ℂ) (ρ : Kernel ℝ (Space d)) :=
  ((freqBase ρ).withDensity (moveWeight G h)).map newFreq

instance (G : Kernel ℝ (Space d)) (h : Space d → ℂ) (ρ : Kernel ℝ (Space d)) :
    IsSFiniteKernel (advance G h ρ) := by
  have := Kernel.IsSFiniteKernel.withDensity (freqBase ρ) (moveWeight_finite G h)
  unfold advance
  infer_instance

def freqChain (G : Kernel ℝ (Space d)) (h : Space d → ℂ) : ℕ → Kernel ℝ (Space d)
  | 0 => Kernel.const ℝ (Measure.dirac 0)
  | j+1 => advance G h (freqChain G h j)

instance (G : Kernel ℝ (Space d)) (h : Space d → ℂ) (j : ℕ) :
    IsSFiniteKernel (freqChain G h j) := by
  cases j <;> rw [freqChain] <;> infer_instance

theorem advance_apply [IsSFiniteKernel G] (hh : Measurable h) (ρ : Kernel ℝ (Space d)) (t : ℝ) :
    advance G h ρ t = ((during t ⊗ₘ freqSpace ρ).withDensity (moveWeight G h t)).map newFreq := by
  rw [advance,Kernel.map_apply _ newFreq_meas,Kernel.withDensity_apply _ (moveWeight_meas hh),freqBase_apply]

end BJ2026
