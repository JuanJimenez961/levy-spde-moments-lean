module

public import BJ2026.MarkSpace

/-!
# Elementary tensors in real L² spaces
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → ℝ} {g : β → ℝ}

theorem product_memLp (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    MemLp (fun z : α × β => f z.1 * g z.2) 2 (μ.prod ν) := by
  have hm := hf.aestronglyMeasurable.aemeasurable.comp_fst.mul
    hg.aestronglyMeasurable.aemeasurable.comp_snd
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
  simp only [Pi.mul_apply,mul_pow]
  exact hf.integrable_sq.mul_prod hg.integrable_sq

def tensorPair (u : Lp ℝ 2 μ) (v : Lp ℝ 2 ν) :=
  (product_memLp (Lp.memLp u) (Lp.memLp v)).toLp _

theorem tensorPair_ae (u : Lp ℝ 2 μ) (v : Lp ℝ 2 ν) :
    ⇑(tensorPair u v) =ᵐ[μ.prod ν] fun z => u z.1 * v z.2 :=
  MemLp.coeFn_toLp _

theorem tensorPair_toLp (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    tensorPair (hf.toLp f) (hg.toLp g) = (product_memLp hf hg).toLp _ := by
  apply MemLp.toLp_congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf.coeFn_toLp,
    Measure.quasiMeasurePreserving_snd.ae hg.coeFn_toLp] with z hz hw
  exact congrArg₂ (· * ·) hz hw

theorem inner_tensorPair [SFinite μ] [SFinite ν] (u u' : Lp ℝ 2 μ) (v v' : Lp ℝ 2 ν) :
    ⟪tensorPair u v,tensorPair u' v'⟫ = ⟪u,u'⟫ * ⟪v,v'⟫ := by
  rw [tensorPair,tensorPair,inner_toLp,L2.inner_def u,L2.inner_def v]
  simp only [RCLike.inner_apply,conj_trivial]
  rw [← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with z
  ring

theorem inner_indicator_pair {A B : Set α} (hA : MeasurableSet A) (ha : μ A ≠ ∞)
    (hB : MeasurableSet B) (hb : μ B ≠ ∞) :
    ⟪indicatorConstLp 2 hA ha (1:ℝ),indicatorConstLp 2 hB hb (1:ℝ)⟫ =
      (μ (A ∩ B)).toReal := by
  rw [L2.inner_indicatorConstLp_one]
  refine (integral_congr_ae (ae_restrict_of_ae indicatorConstLp_coeFn)).trans ?_
  rw [integral_indicator hB,Measure.restrict_restrict hB,setIntegral_const,smul_eq_mul,
    mul_one,measureReal_def,inter_comm]

end BJ2026
