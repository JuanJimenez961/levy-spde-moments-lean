module

public import BJ2026.RealFrequencyDense

/-!
# Real time factors and complex spatial factors in product L²
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace Topology
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {ν : Measure A} {μ : Measure B} {U : Lp ℂ 2 (ν.prod μ)}
    {a b : Lp ℝ 2 ν} {u v : Lp ℂ 2 μ}

theorem complexTensor_mem (a : Lp ℝ 2 ν) (v : Lp ℂ 2 μ) :
    MemLp (fun z : A × B => (a z.1:ℂ) * v z.2) 2 (ν.prod μ) := by
  have hm : Measurable (fun z : A × B => (a z.1:ℂ) * v z.2) := (Complex.continuous_ofReal.measurable.comp
    ((Lp.stronglyMeasurable a).measurable.comp (measurable_fst (β := B)))).mul
      ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr ?_
  simp only [norm_mul,mul_pow,Complex.norm_real]
  exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp a).aestronglyMeasurable).mp (Lp.memLp a)).mul_prod
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp v).aestronglyMeasurable).mp (Lp.memLp v))

def complexTensor (a : Lp ℝ 2 ν) (v : Lp ℂ 2 μ) :=
  (complexTensor_mem a v).toLp _

theorem complexTensor_ae (a : Lp ℝ 2 ν) (v : Lp ℂ 2 μ) :
    ⇑(complexTensor a v) =ᵐ[ν.prod μ] fun z => (a z.1:ℂ) * v z.2 :=
  (complexTensor_mem a v).coeFn_toLp

theorem scalar_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : Lp E 2 μ) : ‖g‖^2 = ∫ x, ‖g x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

theorem complexTensor_norm [SFinite μ] [SFinite ν] (a : Lp ℝ 2 ν) (v : Lp ℂ 2 μ) :
    ‖complexTensor a v‖ = ‖a‖ * ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,scalar_norm_sq,scalar_norm_sq,scalar_norm_sq,← integral_prod_mul]
  exact integral_congr_ae ((complexTensor_ae a v).mono fun z e => by
    simp only [e,norm_mul,Complex.norm_real,mul_pow])

theorem complexTensor_sub_left (a b : Lp ℝ 2 ν) (v : Lp ℂ 2 μ) :
    complexTensor (a-b) v = complexTensor a v - complexTensor b v := by
  apply Lp.ext
  filter_upwards [complexTensor_ae (a-b) v,complexTensor_ae a v,complexTensor_ae b v,
    Lp.coeFn_sub (complexTensor a v) (complexTensor b v),
    Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_sub a b)] with z h h₁ h₂ he hd
  simp only [h,he,Pi.sub_apply,h₁,h₂,hd,Complex.ofReal_sub,sub_mul]

theorem complexTensor_sub_right (a : Lp ℝ 2 ν) (u v : Lp ℂ 2 μ) :
    complexTensor a (u-v) = complexTensor a u - complexTensor a v := by
  apply Lp.ext
  filter_upwards [complexTensor_ae a (u-v),complexTensor_ae a u,complexTensor_ae a v,
    Lp.coeFn_sub (complexTensor a u) (complexTensor a v),
    Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_sub u v)] with z h h₁ h₂ he hd
  simp only [h,he,Pi.sub_apply,h₁,h₂,hd,mul_sub]

theorem complexTensor_cont_left [SFinite μ] [SFinite ν] (v : Lp ℂ 2 μ) :
    Continuous (fun a : Lp ℝ 2 ν => complexTensor a v) := by
  refine continuous_iff_continuousAt.mpr fun a => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  simp_rw [← complexTensor_sub_left,complexTensor_norm]
  simpa using (tendsto_iff_norm_sub_tendsto_zero.mp
    (tendsto_id (α := Lp ℝ 2 ν) (x := 𝓝 a))).mul_const ‖v‖

theorem complexTensor_cont_right [SFinite μ] [SFinite ν] (a : Lp ℝ 2 ν) :
    Continuous (complexTensor a (μ := μ)) := by
  refine continuous_iff_continuousAt.mpr fun v => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  simp_rw [← complexTensor_sub_right,complexTensor_norm]
  simpa using (tendsto_iff_norm_sub_tendsto_zero.mp
    (tendsto_id (α := Lp ℂ 2 μ) (x := 𝓝 v))).const_mul ‖a‖

end BJ2026
