module

public import BJ2026.WaveSmoothing
public import BJ2026.DalangParameters

/-!
# Exact finite-time spectral integrals in Section 4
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

open scoped RealInnerProductSpace
variable {f k : Space d → ℝ} {φ ψ g j : Space d → ℂ}

variable {L : ℝ → ℝ → ℝ} {R₀ : ℝ}

def symbolWindow (L : ℝ → ℝ → ℝ) (T r : ℝ) := ∫ t in (0:ℝ)..T, L t r ^ 2

def weightedWindow (L : ℝ → ℝ → ℝ) (T r : ℝ) := (1+r^2) * symbolWindow L T r

theorem heat_joint_factor : Continuous (Function.uncurry heatFactor) := by
  unfold heatFactor Function.uncurry
  fun_prop

theorem wave_joint_factor : Continuous (Function.uncurry waveFactor) := by
  change Continuous (fun p : ℝ × ℝ => waveFactor p.1 p.2)
  simp only [waveFactor_sinc]
  exact continuous_fst.mul (Real.continuous_sinc.comp (continuous_fst.mul continuous_snd))

theorem symbolWindow_cont (hl : Continuous (Function.uncurry L)) (ht : 0 < T) :
    Continuous (symbolWindow L T) := by
  have hh : Continuous (Function.uncurry (fun r t => L t r ^ 2)) :=
    (hl.comp continuous_swap).pow 2
  have he (r : ℝ) : symbolWindow L T r = ∫ t in Icc 0 T, L t r ^ 2 := by
    rw [symbolWindow,intervalIntegral.integral_of_le ht.le,integral_Icc_eq_integral_Ioc]
  rw [funext he]
  exact continuous_parametric_integral_of_continuous hh isCompact_Icc

theorem symbolWindow_energy (hl : Continuous (Function.uncurry L)) (ht : 0 < T) (r : ℝ) :
    (∫⁻ t, ‖(L t r : ℂ)‖ₑ ^ (2:ℝ) ∂during T) = ENNReal.ofReal (symbolWindow L T r) := by
  have hc : Continuous (fun t => L t r ^ 2) :=
    (hl.comp (continuous_id.prodMk continuous_const)).pow 2
  rw [symbolWindow,intervalIntegral.integral_of_le ht.le,integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (ae_of_all _ fun _ => sq_nonneg _)]
  simp only [during,ENNReal.rpow_two,← ofReal_norm,Complex.norm_real,
    ← ENNReal.ofReal_pow (abs_nonneg _),Real.norm_eq_abs,sq_abs]

theorem heat_window_zero (T : ℝ) : symbolWindow heatFactor T 0 = T := by
  simp [symbolWindow,heatFactor]

theorem heat_window (T : ℝ) (hr : r ≠ 0) :
    symbolWindow heatFactor T r = (1-Real.exp (-T*r^2))/r^2 := by
  have e (t : ℝ) : heatFactor t r ^ 2 = Real.exp (t * (-(r^2))) := by
    rw [heatFactor,sq,← Real.exp_add]
    congr 1
    ring
  simp only [symbolWindow,e]
  rw [intervalIntegral.integral_comp_mul_right Real.exp (neg_ne_zero.mpr (pow_ne_zero 2 hr)),
    integral_exp,zero_mul,Real.exp_zero,smul_eq_mul,mul_neg,neg_mul]
  ring

theorem wave_window_zero (T : ℝ) : symbolWindow waveFactor T 0 = T^3/3 := by
  norm_num [symbolWindow,waveFactor,integral_pow]

theorem wave_window (T : ℝ) (hr : r ≠ 0) :
    symbolWindow waveFactor T r = T/(2*r^2) - Real.sin (2*T*r)/(4*r^3) := by
  have e (t : ℝ) : waveFactor t r ^ 2 = (1-Real.cos (t*(2*r)))/(2*r^2) := by
    rw [waveFactor,ite_eq_right hr,div_pow,Real.sin_sq_eq_half_sub,show 2*(t*r) = t*(2*r) by ring]
    ring
  simp only [symbolWindow,e]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _) ((show Continuous (fun t => Real.cos (t*(2*r)))
      by fun_prop).intervalIntegrable _ _),intervalIntegral.integral_const,
    intervalIntegral.integral_comp_mul_right Real.cos (mul_ne_zero two_ne_zero hr),
    integral_cos,zero_mul,Real.sin_zero,smul_eq_mul,smul_eq_mul,
    show T*(2*r) = 2*T*r by ring]
  field_simp
  ring

theorem heat_window_pos (ht : 0 < T) (hr : 0 ≤ r) :
    0 < weightedWindow heatFactor T r := by
  apply mul_pos (by positivity : 0 < 1+r^2)
  rcases hr.eq_or_lt with e|h
  · rw [← e,heat_window_zero]
    exact ht
  rw [heat_window T h.ne']
  exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (by linarith) (by positivity)))) (by positivity)

theorem wave_window_pos (ht : 0 < T) (hr : 0 ≤ r) :
    0 < weightedWindow waveFactor T r := by
  apply mul_pos (by positivity : 0 < 1+r^2)
  rcases hr.eq_or_lt with e|h
  · rw [← e,wave_window_zero]
    positivity
  rw [wave_window T h.ne',sub_pos]
  field_simp
  nlinarith [Real.sin_lt (by positivity : 0 < 2*T*r)]

end BJ2026
