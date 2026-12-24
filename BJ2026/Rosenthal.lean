module

public import BJ2026.Approximation

/-!
# Proposition 2.1

The time horizon is included in the field by setting it to zero after
the endpoint. The coefficient has the paper's form
2^(p−1) B_p^p max(m₂^(p/2), m_p). We choose a finite admissible B_p for
the terminal estimate. No optimality assertion is made.
-/

@[expose] public section
open MeasureTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {H : LevyIntegration.Field d Ω} {I : Ω → ℝ} {p : ℝ}

def scaleFor (p : ℝ) : ℝ :=
  if hp : 0 < p then (Layer.exists_scale hp).choose else 1

private theorem scaleFor_spec (hp : 0 < p) : Layer.Scale p (scaleFor p) := by
  rw [scaleFor,dite_eq_left hp]
  exact (Layer.exists_scale hp).choose_spec

/-- A noise-independent, admissible terminal coefficient. -/
def rosB (p : ℝ) := (2 * Layer.cost p (scaleFor p)) ^ p⁻¹

def rosFactor (p : ℝ) := (2:ℝ≥0∞) ^ (p-1) * rosB p ^ p

def rosConstant (ν : Measure ℝ) (p : ℝ) :=
  rosFactor p * max (markMoment ν 2 ^ (p/2)) (markMoment ν p)

theorem rosB_finite (hp : 0 < p) : rosB p ≠ ∞ :=
  ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top (by norm_num) (Layer.cost_finite hp _))

theorem rosB_pos (hp : 0 < p) : 0 < rosB p :=
  ENNReal.rpow_pos (ENNReal.mul_pos (by norm_num)
    (Layer.cost_pos _ (scaleFor_spec hp).pos).ne')
    (ENNReal.mul_ne_top (by norm_num) (Layer.cost_finite hp _))

theorem rosFactor_finite (hp : 2 ≤ p) : rosFactor p ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (rosB_finite (by linarith)))

theorem rosConstant_finite (hw : ξ.White) (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞) :
    rosConstant ξ.ν p ≠ ∞ := by
  refine ENNReal.mul_ne_top (rosFactor_finite hp) (lt_top_iff_ne_top.mp (max_lt ?_ ?_))
  · exact lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by linarith) hw.finite)
  · exact lt_top_iff_ne_top.mpr hm

/-- The two terms in braces in Proposition 2.1. -/
def whiteCost (P : Measure Ω) (H : LevyIntegration.Field d Ω) (p : ℝ) : ℝ≥0∞ :=
  (∫⁻ ω, moment (base d) 2 (fun y => H (y,ω)) ^ (p/2) ∂P) +
    ∫⁻ ω, moment (base d) p (fun y => H (y,ω)) ∂P

theorem jump_moment_path (hH : ξ.Predictable H) (hp : 0 ≤ p) (ω : Ω) :
    moment ξ.intensity p (jump H ω) =
      markMoment ξ.ν p * moment (base d) p (fun y => H (y,ω)) := by
  let _ := ξ.sigmaFinite
  rw [mul_comm]
  exact moment_marked _ _ (hH.measurable.comp measurable_prodMk_right) hp

theorem path_moment_meas (hH : Measurable H) (p : ℝ) :
    Measurable (fun ω => moment (base d) p (fun y => H (y,ω))) :=
  ((hH.comp measurable_swap).eNorm.pow_const p).lintegral_prod_right'

theorem jump_cost (hH : ξ.Predictable H) (hp : 0 < p) :
    markedCost ξ (jump H) p ≤
      max (markMoment ξ.ν 2 ^ (p/2)) (markMoment ξ.ν p) * whiteCost P H p := by
  unfold markedCost whiteCost
  simp_rw [jump_moment_path hH (by norm_num : (0:ℝ) ≤ 2),jump_moment_path hH hp.le,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ p/2)]
  rw [lintegral_const_mul _ ((path_moment_meas hH.measurable 2).pow_const (p/2)),
    lintegral_const_mul _ (path_moment_meas hH.measurable p), mul_add]
  exact add_le_add (mul_le_mul_left (le_max_left _ _) _) (mul_le_mul_left (le_max_right _ _) _)

/-- Proposition 2.1 for a predictable integrand in the white L² domain.
The right-hand side may be infinite. -/
theorem poissonRosenthal (hw : ξ.White) (hp : 2 ≤ p)
    (hH : ξ.Predictable H) (h₂ : fieldEnergy H P ≠ ∞) (hi : ξ.IsIntegral H I) :
    moment P p I ≤ rosConstant ξ.ν p * whiteCost P H p := by
  have hpos : 0 < p := by linarith
  have h := compensatedRosenthal hp (scaleFor_spec hpos) hH.jump
    (hw.finite_energy hH h₂) ((hw.integral_iff hH h₂).mp hi)
  have hf : 2 * Layer.cost p (scaleFor p) ≤ rosFactor p := by
    rw [rosFactor,rosB,ENNReal.rpow_inv_rpow hpos.ne']
    exact le_mul_of_one_le_left zero_le (ENNReal.one_le_rpow (by norm_num : (1:ℝ≥0∞) ≤ 2) (by linarith : 0 < p - 1))
  rw [rosConstant,mul_assoc]
  exact h.trans (mul_le_mul' hf (jump_cost hH hpos))

/-- Explicit endpoint form on (0,t] × ℝᵈ. -/
theorem poissonRosenthalAt (hw : ξ.White) (hp : 2 ≤ p)
    (hH : ξ.Predictable H) (h₂ : LocallySquareIntegrable H P)
    {X : ℝ≥0 → Ω → ℝ} (hi : ξ.IsIntegralProcess H X) (t : ℝ≥0) :
    moment P p (X t) ≤ rosConstant ξ.ν p * whiteCost P (upTo t H) p :=
  poissonRosenthal hw hp (hH.upTo t) (h₂ t) (hi t)

end BJ2026
