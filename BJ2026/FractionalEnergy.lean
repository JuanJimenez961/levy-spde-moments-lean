module

public import BJ2026.IntervalSymbol

/-!
# Square integrability and normalization of the fractional increment
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap Metric
open scoped ComplexConjugate RealInnerProductSpace Topology Real
variable {a b c d s t r H : ℝ} {x : Space 1}

def fractionalIncrement (H a b : ℝ) (x : Space 1) :=
  intervalFT a b x * fractionalH H x

def incrementVariance (H a b : ℝ) : ℝ :=
  ∫ x, ‖fractionalIncrement H a b x‖^2

theorem fractionalIncrement_meas (hh : H < 1) (a b : ℝ) :
    Measurable (fractionalIncrement H a b) :=
  (intervalFT_continuous a b).measurable.mul (fractional_tempered hh).1

theorem fractionalIncrement_sq (H a b : ℝ) (x : Space 1) :
    ‖fractionalIncrement H a b x‖^2 = ‖intervalFT a b x‖^2 * angular x^(1-2*H) := by
  rw [fractionalIncrement,norm_mul,mul_pow,fractional_square]

theorem fractionalIncrement_tail (H a b : ℝ) (hx : x ≠ 0) :
    ‖fractionalIncrement H a b x‖^2 ≤ 4 * (2*π)^(-1-2*H) * ‖x‖^(-1-2*H) := by
  have ht := angular_pos hx
  calc
    _ = (‖intervalFT a b x‖ * angular x)^2 * angular x^(-1-2*H) := by
      rw [fractionalIncrement_sq,mul_pow,mul_assoc,← Real.rpow_two (angular x),
        ← Real.rpow_add ht,show 2+(-1-2*H) = 1-2*H by ring]
    _ ≤ 4 * angular x^(-1-2*H) := by
      gcongr
      nlinarith [intervalFT_tail a b x,mul_nonneg (norm_nonneg (intervalFT a b x)) ht.le]
    _ = _ := by rw [angular,Real.mul_rpow (by positivity) (norm_nonneg _),mul_assoc]

theorem fractionalIncrement_integrable (hp : 0 < H) (hh : H < 1) (a b : ℝ) :
    Integrable (fun x => ‖fractionalIncrement H a b x‖^2) := by
  rw [← integrableOn_univ,← union_compl_self (ball (0 : Space 1) 1),integrableOn_union]
  constructor
  · have h := (fractional_square_tempered hh).local.continuous_mul
      ((intervalFT_continuous a b).norm.pow 2)
    simpa only [fractionalIncrement,norm_mul,mul_pow] using!
      (h.integrableOn_isCompact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hl := (radial_tail_iff (d := 1) (a := -1-2*H) one_pos zero_lt_one).mpr
    (by push_cast; linarith)
  refine (hl.const_mul (4 * (2*π)^(-1-2*H))).mono'
    (((fractionalIncrement_meas hh a b).norm.pow_const 2).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact fractionalIncrement_tail H a b (by rintro rfl; simp at hx)

theorem fractionalIncrement_memLp (hp : 0 < H) (hh : H < 1) (a b : ℝ) :
    MemLp (fractionalIncrement H a b) 2 :=
  (memLp_two_iff_integrable_sq_norm (fractionalIncrement_meas hh _ _).aestronglyMeasurable).mpr
    (fractionalIncrement_integrable hp hh a b)

theorem fractional_unit_positive (hp : 0 < H) (hh : H < 1) :
    0 < incrementVariance H 0 1 := by
  rw [incrementVariance,integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun _ => sq_nonneg _) (fractionalIncrement_integrable hp hh _ _)]
  have he : Function.support (fun x => ‖fractionalIncrement H 0 1 x‖^2) =ᵐ[volume]
      Function.support (intervalFT 0 1) := by
    filter_upwards [show ∀ᵐ x : Space 1, x ≠ 0 from ae_iff.mpr (by simp)] with x hx
    have hn : fractionalH H x ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos (angular_pos hx) _).ne'
    simp [Function.mem_support,fractionalIncrement,hn]
  rw [measure_congr he]
  exact (intervalFT_continuous 0 1).isOpen_support.measure_pos _
    ⟨0,by simp [Function.mem_support,intervalFT_zero]⟩

theorem fractionalIncrement_scale (ht : 0 < t) (H : ℝ) (x : Space 1) :
    ‖fractionalIncrement H 0 t x‖^2 =
      (t^(2*H)*t) * ‖fractionalIncrement H 0 1 (t • x)‖^2 := by
  have e : t^(2*H) * t * t^(1-2*H) = t^2 := by
    rw [mul_right_comm,← Real.rpow_add ht,show 2*H + (1-2*H) = 1 by ring,Real.rpow_one,sq]
  rw [fractionalIncrement_sq,fractionalIncrement_sq,intervalFT_dilate ht,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg ht.le,mul_pow,angular_dilate ht,
    Real.mul_rpow ht.le (angular_nonneg _),← e]
  ring

theorem incrementVariance_scale (ht : 0 < t) (H : ℝ) :
    incrementVariance H 0 t = t^(2*H) * incrementVariance H 0 1 := by
  unfold incrementVariance
  simp_rw [fractionalIncrement_scale ht]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume
    (fun y => ‖fractionalIncrement H 0 1 y‖^2) t (hR := ht.le)]
  simp only [Space,finrank_euclideanSpace,Fintype.card_fin,pow_one,smul_eq_mul]
  field_simp

theorem incrementVariance_swap (H a b : ℝ) :
    incrementVariance H b a = incrementVariance H a b := by
  simp only [incrementVariance,fractionalIncrement,intervalFT_swap a b,neg_mul,norm_neg]

theorem incrementVariance_length (H a b : ℝ) :
    incrementVariance H a b = incrementVariance H 0 (b-a) := by
  simp only [incrementVariance,fractionalIncrement,intervalFT_shift a b,norm_mul,phase_norm,mul_one]

theorem incrementVariance_formula (hp : 0 < H) (a b : ℝ) :
    incrementVariance H a b = |b-a|^(2*H) * incrementVariance H 0 1 := by
  rcases lt_trichotomy a b with h | h | h
  · rw [incrementVariance_length,incrementVariance_scale (sub_pos.mpr h),abs_of_pos (sub_pos.mpr h)]
  · subst b
    simp [incrementVariance,fractionalIncrement,intervalFT,Real.zero_rpow (by positivity : 2*H ≠ 0)]
  rw [incrementVariance_swap H b a,incrementVariance_length,
    incrementVariance_scale (sub_pos.mpr h),abs_sub_comm,abs_of_pos (sub_pos.mpr h)]

end BJ2026
