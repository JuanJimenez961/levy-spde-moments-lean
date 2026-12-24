module

public import BJ2026.LineCoordinates
public import BJ2026.Rapid
public import BJ2026.Correlation
public import BJ2026.FractionalSymbol

/-!
# Oriented interval transforms on the line
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap Metric
open scoped ComplexConjugate RealInnerProductSpace Topology Real
variable {a b c d s t r H : ℝ} {x : Space 1}

def spatialInterval (a b : ℝ) : Set (Space 1) := linePoint.symm ⁻¹' Ioc a b

def intervalFT (a b : ℝ) (x : Space 1) :=
  ∫ s in a..b, phase (linePoint s) x

theorem intervalFT_eq (h : a ≤ b) :
    𝓕 ((spatialInterval a b).indicator fun _ => (1:ℂ)) = intervalFT a b := by
  funext x
  rw [← massFT_volume,massFT,← linePoint.measurePreserving.integral_comp
    linePoint.toHomeomorph.measurableEmbedding _,intervalFT,intervalIntegral.integral_of_le h,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  by_cases hs : s ∈ Ioc a b <;> simp [spatialInterval,indicator,hs]

theorem intervalFT_continuous_of_le (h : a ≤ b) : Continuous (intervalFT a b) := by
  rw [← intervalFT_eq h]
  apply ft_continuous
  rw [← linePoint.measurePreserving.integrable_comp_emb linePoint.toHomeomorph.measurableEmbedding]
  have e : (spatialInterval a b).indicator (fun _ => (1:ℂ)) ∘ linePoint =
      (Ioc a b).indicator (fun _ => (1:ℂ)) := by
    ext1 s
    simp [spatialInterval,indicator]
  rw [e,integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const (by simp)

theorem intervalFT_swap (a b : ℝ) (x : Space 1) :
    intervalFT b a x = -intervalFT a b x := intervalIntegral.integral_symm _ _

theorem intervalFT_continuous (a b : ℝ) : Continuous (intervalFT a b) := by
  rcases le_total a b with h | h
  · exact intervalFT_continuous_of_le h
  have e : intervalFT a b = -intervalFT b a := funext (intervalFT_swap b a)
  rw [e]
  exact (intervalFT_continuous_of_le h).neg

theorem intervalFT_length (a b : ℝ) (x : Space 1) :
    ‖intervalFT a b x‖ ≤ |b-a| := by
  simpa only [one_mul] using! intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (C := 1) (f := fun s => phase (linePoint s) x) (by simp)

theorem intervalFT_zero (a b : ℝ) : intervalFT a b 0 = (↑(b-a):ℂ) := by
  simp [intervalFT,phase,intervalIntegral.integral_const,Complex.real_smul]

theorem intervalFT_append (a b c : ℝ) (x : Space 1) :
    intervalFT a b x + intervalFT b c x = intervalFT a c x := by
  have hc : Continuous (fun s => phase (linePoint s) x) :=
    phase_continuous.comp (linePoint.continuous.prodMk continuous_const)
  exact intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a b) (hc.intervalIntegrable b c)

theorem intervalFT_shift (a b : ℝ) (x : Space 1) :
    intervalFT a b x = intervalFT 0 (b-a) x * phase (linePoint a) x := by
  have h := intervalIntegral.integral_comp_add_right (a := 0) (b := b-a)
    (fun s => phase (linePoint s) x) a
  simp only [map_add,phase_add,intervalIntegral.integral_mul_const,zero_add,sub_add_cancel] at h
  exact h.symm

theorem intervalFT_dilate (ht : 0 < t) (x : Space 1) :
    intervalFT 0 t x = (t:ℂ) * intervalFT 0 1 (t • x) := by
  have h := intervalIntegral.integral_comp_mul_right (a := 0) (b := 1)
    (fun s => phase (linePoint s) x) ht.ne'
  have e (s : ℝ) : phase (linePoint (s*t)) x = phase (linePoint s) (t • x) := by
    rw [mul_comm,← smul_eq_mul,map_smul,phase,phase,real_inner_smul_left,real_inner_smul_right]
  simp only [e,zero_mul,one_mul,Complex.real_smul,Complex.ofReal_inv] at h
  rw [intervalFT,intervalFT,h,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr ht.ne')]

def axisGenerator (x : Space 1) : ℂ := ↑(-(2*π)*linePoint.symm x) * Complex.I

theorem axisGenerator_norm (x : Space 1) : ‖axisGenerator x‖ = angular x := by
  simp [axisGenerator,angular,Real.norm_of_nonneg Real.pi_pos.le]

theorem phase_axis_exp (s : ℝ) (x : Space 1) :
    phase (linePoint s) x = Complex.exp ((s:ℂ) * axisGenerator x) := by
  have e : ⟪linePoint s,x⟫ = (linePoint.symm x) * s := by
    rw [← Real.inner_apply,← linePoint.inner_map_map,linePoint.apply_symm_apply,real_inner_comm]
  rw [phase,e,Real.fourierChar_apply,axisGenerator]
  push_cast
  congr 1
  ring

theorem intervalFT_boundary (a b : ℝ) (x : Space 1) :
    intervalFT a b x * axisGenerator x = phase (linePoint b) x - phase (linePoint a) x := by
  rw [intervalFT,← intervalIntegral.integral_mul_const]
  simp_rw [phase_axis_exp]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro s _
    simpa only [Complex.ofReal_one,one_mul] using
      ((hasDerivAt_id' s).ofReal_comp.mul_const (axisGenerator x)).cexp
  exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem intervalFT_tail (a b : ℝ) (x : Space 1) :
    ‖intervalFT a b x‖ * angular x ≤ 2 := by
  rw [← axisGenerator_norm,← norm_mul,intervalFT_boundary]
  exact (norm_sub_le _ _).trans (by simp; norm_num)

end BJ2026
