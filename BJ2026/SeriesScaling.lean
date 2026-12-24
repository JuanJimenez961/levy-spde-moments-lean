module

public import BJ2026.ChainScaling

/-!
# Rescaling the coefficients and their Laplace integrals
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

variable [IsSFiniteKernel G]

theorem Similarity.J_one (S : Similarity G h δ) (ht : 0 < t) (n : ℕ) :
    Jterm G h n t = timePower δ t ^ n * Jterm G h n 1 := by
  simpa only [mul_one] using S.J ht n 1

theorem Similarity.mono (S : Similarity G h δ) (hp : 0 ≤ δ) (C c : ℝ≥0∞) :
    MonotoneOn (momentSeries G h C c) (Ioi 0) := by
  intro u hu v hv huv
  refine mul_le_mul_right (tsum_le_tsum (fun n => mul_le_mul_right ?_ _)) _
  rw [S.J_one hu n,S.J_one hv n]
  exact mul_le_mul_left (pow_le_pow_left' (ENNReal.rpow_le_rpow
    (ENNReal.ofReal_le_ofReal huv) hp) n) _

theorem Similarity.series (S : Similarity G h δ) (ht : 0 < t) (C c : ℝ≥0∞) (u : ℝ) :
    momentSeries G h C c (t*u) = momentSeries G h C (c*timePower δ t) u := by
  unfold momentSeries
  simp_rw [S.J ht,mul_pow,mul_assoc]

theorem Qterm_eq (G : Kernel ℝ (Space d)) [IsSFiniteKernel G] (hh : Measurable h)
    (hb : 0 < β) (n : ℕ) :
    Qterm G h β n = ENNReal.ofReal β * laplace dt β (Jterm G h n) := by
  rw [laplace_Jterm hh hb,← mul_assoc,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hb).ne'
    ENNReal.ofReal_ne_top,one_mul]

theorem Similarity.Q (S : Similarity G h δ) (hb : 0 < β) (hg : 0 < γ) (n : ℕ) :
    Qterm G h β n = timePower δ (γ/β) ^ n * Qterm G h γ n := by
  have hm : Measurable (fun s => expo (-β) s * Jterm G h n s) :=
    (expo_meas _).mul (Jterm_meas G h n)
  have hr := div_pos hg hb
  rw [Qterm_eq G S.meas hb,Qterm_eq G S.meas hg,laplace,laplace,dt_dilate hr hm,
    ← mul_assoc,← ENNReal.ofReal_mul hb.le,mul_div_cancel₀ _ hb.ne',mul_left_comm _ (ENNReal.ofReal γ),
    ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (timePower_finite _ hr))]
  refine congrArg (_ * ·) (lintegral_congr fun s => ?_)
  rw [S.J hr,expo,expo,show -β * (γ/β*s) = -γ*s by field_simp,mul_left_comm]

omit [IsSFiniteKernel G] in
/-- Normalizing the resolvent at γ reduces its iterates to one symmetric operator. -/
theorem Qterm_green (A : SpectralPair κ h)
    (hb : ∀ x, resolvent G γ x = b * greenWeight 1 x) (hb' : b ≠ ∞) (n : ℕ) :
    Qterm G h γ n = b^n * (greenStep h)^[n] 1 0 := by
  suffices he : (spectralStep G h γ)^[n] 1 =
      (fun x => b^n * (greenStep h)^[n] 1 x) from congrFun he 0
  induction n with
  | zero => funext x; simp
  | succ n ih =>
    have hf : Measurable ((greenStep h)^[n] 1) := by
      clear ih
      induction n with
      | zero => exact measurable_one
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact ((greenJump_meas A.symbol.1).mul (ih.comp measurable_snd)).lintegral_prod_right'
    funext x
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,
      greenStep_spectral A hf,spectralStep,
      ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hb')]
    refine lintegral_congr fun y => ?_
    rw [hb,pow_succ]
    ring

end BJ2026
