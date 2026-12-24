module

public import BJ2026.WaveAxis

/-!
# Slices of the normalized two-dimensional wave density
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

open WavePLC

def plane : (ℝ × ℝ) ≃ᵐ Space 2 :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

theorem plane_mp : MeasurePreserving plane volume volume :=
  ((volume_preserving_finTwoArrow ℝ).symm _).trans
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm _)

theorem plane_first (x y : ℝ) : plane (x,y) 0 = x := rfl
theorem plane_second (x y : ℝ) : plane (x,y) 1 = y := rfl

theorem plane_norm (x y : ℝ) : ‖plane (x,y)‖^2 = x^2+y^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,plane_first,plane_second]
  simp

theorem plane_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space 2 → E} (hf : Integrable f) :
    (∫ x, f x) = ∫ s : ℝ, ∫ z : ℝ, f (plane (s,z)) := by
  have hi := (plane_mp.integrable_comp_emb plane.measurableEmbedding).mpr hf
  simp only [Measure.volume_eq_prod,Function.comp_def] at hi
  rw [← plane_mp.integral_comp plane.measurableEmbedding,Measure.volume_eq_prod,
    integral_prod _ hi]

theorem greenTwo_int (ht : 0 < t) : Integrable (greenTwo t) := by
  simpa only [Real.rpow_one] using greenTwo_power_integrable zero_lt_one one_lt_two ht

theorem plane_inside (ht : 0 < t) (u v : ℝ) :
    ‖plane (u,v)‖ < t ↔ u^2+v^2 < t^2 := by
  rw [← plane_norm,sq_lt_sq,abs_of_nonneg (norm_nonneg _),abs_of_pos ht]

theorem vertical_scale {R : ℝ} (ht : 0 < t) (u : ℝ) (hr : 0 < R)
    (he : t^2-u^2 = R^2) (z : ℝ) :
    greenTwo t (plane (u,R*z)) = R⁻¹ * greenTwo 1 (plane (0,z)) := by
  have hid : t^2-(u^2+(R*z)^2) = R^2*(1-z^2) := by rw [mul_pow]; nlinarith
  have h : u^2+(R*z)^2 < t^2 ↔ 0^2+z^2 < 1^2 := by
    rw [← sub_pos,hid,mul_pos_iff_of_pos_left (sq_pos_of_pos hr)]
    norm_num
  simp only [greenTwo,plane_inside ht,plane_inside zero_lt_one,h,plane_norm,hid]
  split
  · simp only [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le,zero_pow (by decide : 2 ≠ 0),
      zero_add,one_pow]
    rw [show 2 * π * (R * √(1-z^2)) = R * (2*π*√(1-z^2)) by ring,mul_inv]
  · rw [mul_zero]

def planeCenter := ∫ y : ℝ, greenTwo 1 (plane (0,y))

theorem vertical_slice (ht : 0 < t) (u : ℝ) :
    (∫ y : ℝ, greenTwo t (plane (u,y))) = if |u| < t then planeCenter else 0 := by
  split
  next h =>
    let R := √(t^2-u^2)
    have h' : 0 < t^2-u^2 := sub_pos.mpr (sq_lt_sq.mpr (by rwa [abs_of_pos ht]))
    have hr : 0 < R := Real.sqrt_pos.mpr h'
    have hs : t^2-u^2 = R^2 := (Real.sq_sqrt h'.le).symm
    have e := Measure.integral_comp_smul_of_nonneg volume
      (fun y : ℝ => greenTwo t (plane (u,y))) R (hR := hr.le)
    simp only [smul_eq_mul,Module.finrank_self,pow_one,vertical_scale ht u hr hs,integral_const_mul] at e
    exact (mul_left_cancel₀ (inv_ne_zero hr.ne') e).symm
  next h =>
    have h' : t^2 ≤ u^2 := sq_le_sq.mpr (by rw [abs_of_pos ht]; exact not_lt.mp h)
    have he (y : ℝ) : greenTwo t (plane (u,y)) = 0 := by
      rw [greenTwo,ite_eq_right (mt (plane_inside ht _ _).mp (by linarith [sq_nonneg y]))]
    simp only [he,integral_zero]

theorem planeCenter_eq : planeCenter = 1/2 := by
  have e := plane_integral (greenTwo_int zero_lt_one)
  have he (x : ℝ) : (if |x| < 1 then planeCenter else 0) =
      (Ioo (-1) 1).indicator (fun _ => planeCenter) x := by simp [indicator,abs_lt]
  simp_rw [vertical_slice zero_lt_one,he] at e
  rw [greenTwo_integral zero_lt_one,integral_indicator measurableSet_Ioo,setIntegral_const,
    Measure.real,Real.volume_Ioo,smul_eq_mul] at e
  norm_num at e
  linarith

theorem greenTwo_meas (t : ℝ) : Measurable (greenTwo t) := by
  simpa only [Function.comp_def,Function.uncurry_apply_pair] using
    greenTwo_joint.comp (show Measurable (fun x : Space 2 => (t,x)) from measurable_prodMk_left)

theorem greenTwo_transform (ht : 0 < t) (u : Space 2) :
    𝓕 (complexify (greenTwo t)) u = (waveFactor t (angular u) : ℂ) := by
  have hr (x y : Space 2) (he : ‖x‖ = ‖y‖) : greenTwo t x = greenTwo t y := by
    simp only [greenTwo,he]
  have hi : Integrable (fun x : Space 2 => harmonic (angular u) (x 0) * (greenTwo t x : ℂ)) := by
    refine (greenTwo_int ht).mono' ?_ ?_
    · exact ((show Continuous (fun x : Space 2 => harmonic (angular u) (x 0)) from by
        unfold harmonic; fun_prop).measurable.mul (Complex.continuous_ofReal.measurable.comp (greenTwo_meas t))).aestronglyMeasurable
    filter_upwards with x
    rw [norm_mul,harmonic_norm,one_mul,Complex.norm_real,Real.norm_of_nonneg (greenTwo_nonneg t x)]
  rw [radial_transform _ hr 0,plane_integral hi]
  simp_rw [plane_first,integral_const_mul,integral_complex_ofReal,vertical_slice ht,planeCenter_eq]
  exact harmonic_greenOne ht _

theorem waveG2_symbol : WaveSymbol waveG2 := by
  intro t ht u
  rw [waveG2_apply ht,measureFT_density (greenTwo_meas t) (greenTwo_nonneg t)]
  exact greenTwo_transform ht u

end BJ2026
