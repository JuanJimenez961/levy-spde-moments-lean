module

public import BJ2026.HardyLittlewood
public import BJ2026.Gamma

/-!
# Theorem 4.1(b). The Riesz convolution estimate in the normalization of Example 4
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {f g k : Space d → ℝ≥0∞} {p q z a t : ℝ} {A B C : ℝ≥0∞}

open scoped Real

def rieszScale (d : ℕ) (a : ℝ) :=
  Real.Gamma (((d:ℝ)-a)/2) / ((2:ℝ)^a * π ^ ((d:ℝ)/2) * Real.Gamma (a/2))

def riesz (d : ℕ) (a : ℝ) (x : Space d) :=
  rieszScale d a * ‖x‖ ^ (a-d)

theorem rieszScale_pos (ha : 0 < a) (hd : a < d) : 0 < rieszScale d a := by
  have : 0 < ((d:ℝ)-a)/2 := by linarith
  unfold rieszScale
  positivity

theorem riesz_nonneg (ha : 0 < a) (hd : a < d) (x : Space d) : 0 ≤ riesz d a x :=
  mul_nonneg (rieszScale_pos ha hd).le (by positivity)

theorem riesz_meas (d : ℕ) (a : ℝ) : Measurable (riesz d a) :=
  measurable_const.mul (measurable_id.norm.pow_const _)

theorem riesz_even (d : ℕ) (a : ℝ) : Function.Even (riesz d a) :=
  fun x => by simp only [riesz,norm_neg]

theorem riesz_scaling (ht : 0 < t) (a : ℝ) (x : Space d) :
    riesz d a (t • x) = t ^ (a-d) * riesz d a x := by
  rw [riesz,riesz,norm_smul,Real.norm_of_nonneg ht.le,Real.mul_rpow ht.le (norm_nonneg _)]
  ring

theorem riesz_norm (d : ℕ) (a : ℝ) (x : Space d) :
    ‖riesz d a x‖ₑ = ‖rieszScale d a‖ₑ * radialPow d (a-d) x := by
  rw [riesz,eNorm_mul,Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  rfl

def rieszBound (d : ℕ) (a p q : ℝ) := ‖rieszScale d a‖ₑ * rieszConstant d a p q

theorem rieszBound_finite (r : RieszRange d a p q) : rieszBound d a p q ≠ ∞ :=
  ENNReal.mul_ne_top eNorm_ne_top (rieszConstant_finite r)

theorem rieszYoung (r : RieszRange d a p q) (hf : Measurable f)
    (hfin : spatialNorm q f ≠ ∞) :
    spatialNorm p (posConv f (fun y => ‖riesz d a y‖ₑ)) ≤
      rieszBound d a p q * spatialNorm q f := by
  simp_rw [riesz_norm]
  rw [posConv_comm,posConv_mul (radialPow_meas _ _) hf,posConv_comm (radialPow _ _),
    spatialNorm_mul r.target (posConv_meas hf (radialPow_meas _ _)),rieszBound,mul_assoc]
  exact mul_le_mul_right (hardyLittlewoodSobolev r hf hfin) _

theorem convolutionRiesz {α : ℝ} (hα : 0 < α) (hd : α < d) (hq : 1 < q)
    (hu : q < 2*d/α) (he : 1/p = 1/q - α/(2*d))
    {u : Space d → ℝ} (hm : Measurable u) (huq : spatialNorm q (fun x => ‖u x‖ₑ) ≠ ∞) :
    ∃ C : ℝ≥0∞, C = rieszBound d (α/2) p q ^ (2:ℕ) ∧ C ≠ ∞ ∧
      spatialNorm p (fun x => ‖spConv (riesz d (α/2)) volume u x‖ₑ) ^ (2:ℕ) ≤
        C * spatialNorm q (fun x => ‖u x‖ₑ) ^ (2:ℕ) := by
  have hr : RieszRange d (α/2) p q := by
    apply RieszRange.of_order (by positivity) (by linarith) hq
    · rw [div_div_eq_mul_div, mul_comm (d:ℝ)]
      exact hu
    · rw [he,div_div]
  refine ⟨_,rfl,ENNReal.pow_ne_top (rieszBound_finite hr),?_⟩
  rw [← mul_pow]
  refine pow_le_pow_left₀ zero_le (le_trans (spatialNorm_mono hr.target ?_)
    (rieszYoung hr hm.eNorm huq)) _
  intro x
  simpa only [spConv,posConv,eNorm_mul] using
    eNorm_integral_le_lintegral_eNorm (fun y => u y * riesz d (α/2) (x-y))

theorem kPower_riesz {G : Kernel ℝ (Space d)} (r : RieszRange d a p q)
    (hf : Measurable f) (hg : G t = spatialLaw f) (hfin : spatialNorm q f ≠ ∞) :
    kPower G (riesz d a) p t ≤ rieszBound d a p q ^ p * spatialNorm q f ^ p := by
  rw [kPower_density hf (riesz_meas _ _) hg,← spatialNorm_pow r.target,
    ← ENNReal.mul_rpow_of_nonneg _ _ r.target.le]
  exact ENNReal.rpow_le_rpow (rieszYoung r hf hfin) r.target.le

end BJ2026
