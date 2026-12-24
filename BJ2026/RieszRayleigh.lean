module

public import BJ2026.RealRayleigh

/-!
# The constant ρ of Theorem 7.9 with angular frequencies and real tests
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open Metric
open scoped Topology
variable {d : ℕ} {m : Measure (Space d)} {W : Space d → Space d → ℝ≥0∞}
  {F H U V : Space d → ℝ≥0∞} {x y : Space d} {c b M ε : ℝ≥0∞} {R S : ℝ}

open FourierTransform SchwartzMap
open scoped ComplexConjugate Real
variable {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
  {α a t s β : ℝ} {μ : Measure (Space d)}

variable {δ u v r q γ T : ℝ} {C : ℝ≥0∞}

variable {J : Space d → Space d → ℝ≥0∞}

def rieszUnitWeight (x : Space d) := (2*π)^(-(d:ℝ)/2) * besselFactor 1 ‖x‖

def rieszFormKernel (d : ℕ) (α : ℝ) (x y : Space d) :=
  rieszUnitWeight x * rieszUnitWeight y * ‖y-x‖^(-α)

def rieszRho (d : ℕ) (α : ℝ) := realRayleigh (rieszFormKernel d α)

theorem rieszUnitWeight_pos (x : Space d) : 0 < rieszUnitWeight x := by
  unfold rieszUnitWeight besselFactor
  positivity

theorem rieszFormKernel_nonneg (x y : Space d) : 0 ≤ rieszFormKernel d α x y :=
  mul_nonneg (mul_pos (rieszUnitWeight_pos x) (rieszUnitWeight_pos y)).le
    (Real.rpow_nonneg (norm_nonneg _) _)

theorem rieszUnitWeight_meas : Measurable (rieszUnitWeight (d := d)) := by
  unfold rieszUnitWeight besselFactor
  fun_prop

theorem rieszFormKernel_meas (d : ℕ) (α : ℝ) :
    Measurable (Function.uncurry (rieszFormKernel d α)) :=
  ((rieszUnitWeight_meas.comp measurable_fst).mul (rieszUnitWeight_meas.comp measurable_snd)).mul
    ((measurable_snd.sub measurable_fst).norm.pow_const _)

theorem rieszFormKernel_eq (x y : Space d) :
    rieszFormKernel d α x y = (1/(2*π)^d) * (‖x-y‖^(-α) /
      (Real.sqrt (1+‖x‖^2) * Real.sqrt (1+‖y‖^2))) := by
  have he : (2*π)^(-(d:ℝ)/2) * (2*π)^(-(d:ℝ)/2) = (1/(2*π)^d) := by
    rw [← Real.rpow_add (by positivity),show -(d:ℝ)/2+ -(d:ℝ)/2 = -d by ring,
      Real.rpow_neg (by positivity),Real.rpow_natCast,one_div]
  have hb (u : ℝ) : besselFactor 1 u = (Real.sqrt (1+u^2))⁻¹ := by
    rw [besselFactor,neg_div,Real.sqrt_eq_rpow,Real.rpow_neg (by positivity)]
  rw [rieszFormKernel,rieszUnitWeight,rieszUnitWeight,norm_sub_rev,hb,hb,← he,
    div_eq_mul_inv (‖x-y‖^(-α)),mul_inv]
  ring

def angularUnitWeight (x : Space d) := ENNReal.ofReal (rieszUnitWeight ((2*π) • x))

theorem angularUnitWeight_square (x : Space d) :
    timePower d (2*π) * (angularUnitWeight x * angularUnitWeight x) = greenWeight 1 x := by
  have hp : 0 < 2*π := by positivity
  have he : (2*π)^(d:ℝ) * ((2*π)^(-(d:ℝ)/2) * (2*π)^(-(d:ℝ)/2)) = 1 := by
    rw [← Real.rpow_add hp,← Real.rpow_add hp,show (d:ℝ)+(-(d:ℝ)/2+ -(d:ℝ)/2) = 0 by ring,
      Real.rpow_zero]
  rw [timePower,ENNReal.ofReal_rpow_of_pos hp,angularUnitWeight,
    ← ENNReal.ofReal_mul (rieszUnitWeight_pos _).le,← ENNReal.ofReal_mul (by positivity),
    rieszUnitWeight,norm_smul,Real.norm_of_nonneg hp.le,greenWeight,
    ← ENNReal.ofReal_inv_of_pos (by positivity),← bessel_one_square]
  unfold angular
  rw [mul_mul_mul_comm ((2*π)^(-(d:ℝ)/2)),← mul_assoc,he,one_mul,sq]

theorem riesz_jump (x y : Space d) :
    greenJump (rieszH d (α/2)) x y = ENNReal.ofReal (angular (y-x)^(-α)) := by
  simp only [greenJump,evenDensity,riesz_density,angular,norm_neg,max_self]

theorem riesz_form_dilation (ha : 0 < α) (hd : α < d) :
    FormDilation (greenJump (rieszH d (α/2))) (positiveKernel (rieszFormKernel d α))
      (2*π) angularUnitWeight := by
  have hp : 0 < 2*π := by positivity
  refine ⟨greenJump_meas (riesz_A1 ha hd).a.symbol.1,
    positiveKernel_meas (rieszFormKernel_meas d α),hp,
    (rieszUnitWeight_meas.comp (measurable_const_smul (2*π))).ennreal_ofReal,
    fun _ => ENNReal.ofReal_ne_top,fun _ => ENNReal.ofReal_pos.mpr (rieszUnitWeight_pos _),
    angularUnitWeight_square,fun x y => ?_⟩
  rw [positiveKernel,rieszFormKernel,← smul_sub,norm_smul,Real.norm_of_nonneg hp.le,
    ENNReal.ofReal_mul (mul_pos (rieszUnitWeight_pos _) (rieszUnitWeight_pos _)).le,
    ENNReal.ofReal_mul (rieszUnitWeight_pos _).le,riesz_jump]
  rfl

theorem rieszRho_eq (ha : 0 < α) (hd : α < d) (hu : (d:ℝ)-α < 2) :
    rieszRho d α = rho (rieszH d (α/2)) ∧ rieszRho d α ≠ ∞ := by
  have hs := green_symmetric (by exact_mod_cast ha.trans hd) (riesz_A1 ha hd).a
    (riesz_nonneg (by positivity) (by linarith)) (riesz_dalang ha hd hu)
  have he := (riesz_form_dilation ha hd).unit.trans hs.unit
  have hi := he.trans_ne hs.rayleigh_finite
  have hq := realRayleigh_eq (rieszFormKernel_meas _ _) rieszFormKernel_nonneg hi
  exact ⟨hq.trans he,hq.trans_ne hi⟩

end BJ2026
