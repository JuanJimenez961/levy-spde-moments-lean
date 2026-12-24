module

public import BJ2026.BallSlice
public import BJ2026.WaveSmoothing

/-!
# The transform of the three-dimensional sphere measure by differentiating the ball integral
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

open Metric
open scoped Topology

theorem symmetric_derivative {f : ℝ → ℂ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun r => ∫ x in -r..r, f x) (f t+f (-t)) t := by
  have h := (right_integral_deriv hf t).sub
    ((right_integral_deriv hf (-t)).scomp t (hasDerivAt_id' t).neg)
  simp only [neg_smul,one_smul,sub_neg_eq_add] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  dsimp only [Pi.sub_apply,Function.comp_def]
  rw [sub_eq_add_neg,← intervalIntegral.integral_symm,add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]

theorem disk_derivative {f : ℝ → ℂ} (hf : Continuous f) (ht : 0 < t) :
    HasDerivAt (fun r => ∫ x : Space 3 in ball 0 r, f (x 0))
      ((π * (2*t)) • ∫ s in -t..t, f s) t := by
  have hc : Continuous (fun s : ℝ => s^2 • f s) := (continuous_id.pow 2).smul hf
  have h := ((((hasDerivAt_id' t).pow 2).smul
    (symmetric_derivative hf t)).sub (symmetric_derivative hc t)).const_smul π
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,neg_sq,smul_add,
    add_sub_cancel_left,← mul_smul] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with r hr
  change _ = π • (r^2 • (∫ x in -r..r, f x) - ∫ x in -r..r, x^2 • f x)
  rw [disk_slice hr hf,← intervalIntegral.integral_smul,
    ← intervalIntegral.integral_sub ((show Continuous (fun x => r^2 • f x) by fun_prop).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),← intervalIntegral.integral_smul]
  congr 1
  funext s
  rw [← sub_smul,← mul_smul,mul_comm]

theorem ball_phase (u : Space 3) (t : ℝ) :
    (∫ x in ball 0 t, phase x u) = ∫ x : Space 3 in ball 0 t, harmonic (angular u) (x 0) := by
  let k := (ball (0:Space 3) t).indicator (fun _ => (1:ℝ))
  have hr (x y : Space 3) (he : ‖x‖ = ‖y‖) : k x = k y := by simp [k,indicator,he]
  have h := radial_transform k hr 0 u
  rw [← massFT_volume,massFT] at h
  have e (x : Space 3) (z : ℂ) : z * complexify k x =
      (ball 0 t).indicator (fun _ => z) x := by
    by_cases hx : x ∈ ball 0 t <;> simp [k,indicator,complexify,hx]
  have e' (f : Space 3 → ℂ) :
      (∫ x, f x * complexify k x) = ∫ x in ball 0 t, f x := by
    rw [← integral_indicator measurableSet_ball]
    exact integral_congr_ae (ae_of_all _ fun x => by
      dsimp only; rw [e]; simp [indicator])
  rw [← e',← e']
  exact h

theorem shell_phase (u : Space 3) (ht : 0 < t) :
    (t:ℂ) * shell (fun x => phase x u) t = (4*π : ℂ) * waveH 3 t u := by
  have hp := polar_derivative (f := fun x => phase x u)
    (phase_continuous.comp (continuous_id.prodMk continuous_const)) (by simp) ht
  have hh : Continuous (harmonic (angular u)) := by unfold harmonic; fun_prop
  have hd := disk_derivative hh ht
  have he := hp.unique (hd.congr_of_eventuallyEq (Eventually.of_forall (ball_phase u)))
  rw [intervalIntegral.integral_of_le (by linarith),integral_Ioc_eq_integral_Ioo,
    harmonic_interval ht,Complex.real_smul,Complex.real_smul] at he
  push_cast at he
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne')
  rw [← mul_assoc,← sq,he,waveH]
  ring

end BJ2026
