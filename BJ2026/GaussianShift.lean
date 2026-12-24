module

public import BJ2026.GammaInverse
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# An elementary Gaussian substitution for the Poisson kernel
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped Real ComplexConjugate RealInnerProductSpace Topology
variable {a b r s t x u : ℝ} {d : ℕ}

def subInv (b x : ℝ) := x - b/x

def shiftedBell (b x : ℝ) := Real.exp (-(subInv b x)^2)

theorem subInv_deriv (b : ℝ) (hx : 0 < x) :
    HasDerivAt (subInv b) (1+b/x^2) x := by
  have h := (hasDerivAt_id' x).sub ((hasDerivAt_const x b).div (hasDerivAt_id' x) hx.ne')
  simpa only [zero_mul,zero_sub,mul_one,neg_div,sub_neg_eq_add] using! h

theorem subInv_mono (hb : 0 < b) : StrictMonoOn (subInv b) (Ioi 0) := by
  intro x hx y _ h
  unfold subInv
  linarith [div_le_div_of_nonneg_left hb.le (show 0 < x from hx) h.le]

theorem subInv_image (hb : 0 < b) : subInv b '' Ioi 0 = univ := by
  refine eq_univ_of_forall fun y => ?_
  let v := Real.sqrt (y^2+4*b)
  have hv : v^2 = y^2+4*b := Real.sq_sqrt (by positivity)
  have hn : 0 ≤ v := Real.sqrt_nonneg _
  have hp : 0 < (y+v)/2 := by nlinarith
  refine ⟨(y+v)/2,hp,?_⟩
  rw [subInv,sub_eq_iff_eq_add',← sub_eq_iff_eq_add,eq_div_iff hp.ne']
  nlinarith

theorem shiftedBell_total (hb : 0 < b) :
    (∫ x in Ioi (0:ℝ), (1+b/x^2) * shiftedBell b x) = Real.sqrt π := by
  have he := integral_image_eq_integral_abs_deriv_smul
    (s := Ioi (0:ℝ)) (f := subInv b) (f' := fun x => 1+b/x^2)
    measurableSet_Ioi (fun x hx => (subInv_deriv b hx).hasDerivWithinAt)
    (subInv_mono hb).injOn (fun y => Real.exp (-1 * y^2))
  rw [subInv_image hb,setIntegral_univ,integral_gaussian,div_one] at he
  rw [he]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp only [smul_eq_mul,abs_of_nonneg (by positivity : 0 ≤ 1+b/x^2),neg_one_mul,shiftedBell]

theorem shiftedBell_symmetry (hb : 0 < b) :
    (∫ x in Ioi (0:ℝ), b/x^2 * shiftedBell b x) =
      ∫ x in Ioi (0:ℝ), shiftedBell b x := by
  have he := integral_comp_mul_left_Ioi (shiftedBell b) 0 hb
  rw [mul_zero,smul_eq_mul,← integral_comp_rpow_Ioi (fun x => shiftedBell b (b*x))
    (show (-1:ℝ) ≠ 0 by norm_num)] at he
  rw [← mul_inv_cancel_left₀ hb.ne' (∫ x in Ioi (0:ℝ), shiftedBell b x),← he,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  change 0 < x at hx
  have hs : subInv b (b*x⁻¹) = -subInv b x := by
    unfold subInv
    field_simp
    ring
  rw [Real.rpow_neg_one]
  simp only [shiftedBell,smul_eq_mul,hs,neg_sq,abs_neg,abs_one,one_mul,
    show (-1:ℝ)-1 = -2 by norm_num,Real.rpow_neg hx.le,Real.rpow_two,div_eq_mul_inv,
    mul_assoc]

theorem shiftedBell_integral (hb : 0 ≤ b) :
    (∫ x in Ioi (0:ℝ), shiftedBell b x) = Real.sqrt π / 2 := by
  rcases hb.eq_or_lt with he|hb
  · subst b
    simpa only [shiftedBell,subInv,zero_div,sub_zero,neg_one_mul,div_one] using integral_gaussian_Ioi 1
  have hi : IntegrableOn (fun x => (1+b/x^2) * shiftedBell b x) (Ioi 0) := by
    exact Integrable.of_integral_ne_zero ((shiftedBell_total hb).trans_ne (by positivity))
  have hm : Measurable (shiftedBell b) := by unfold shiftedBell subInv; fun_prop
  have hg : IntegrableOn (shiftedBell b) (Ioi 0) := by
    refine hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have h := Real.exp_pos (-(subInv b x)^2)
    rw [Real.norm_of_nonneg (show 0 ≤ shiftedBell b x from h.le)]
    exact le_mul_of_one_le_left h.le (le_add_of_nonneg_right (by positivity))
  have he : (fun x => (1+b/x^2) * shiftedBell b x) =
      fun x => shiftedBell b x + b/x^2 * shiftedBell b x := by
    funext x
    rw [add_mul,one_mul]
  have hf : IntegrableOn (fun x => b/x^2 * shiftedBell b x) (Ioi 0) := by
    rw [he] at hi
    exact (hi.sub hg).congr_fun (fun _ _ => add_sub_cancel_left _ _) measurableSet_Ioi
  have h := shiftedBell_total hb
  rw [he,integral_add hg hf,shiftedBell_symmetry hb] at h
  linarith

end BJ2026
