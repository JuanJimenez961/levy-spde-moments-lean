module

public import BJ2026.LaplaceGrowth

/-!
# A tangent bound for the monomials in the moment series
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

def peakTime (δ α : ℝ) (k : ℕ) := δ*k/α

theorem peak_pos (hd : 0 < δ) (ha : 0 < α) {k : ℕ} (hk : 0 < k) :
    0 < peakTime δ α k := by unfold peakTime; positivity

theorem peak_power (hd : 0 < δ) (ha : 0 < α) {k : ℕ} (hk : 0 < k)
    (hs : 0 < s) :
    timePower δ (s/peakTime δ α k) ^ k ≤ expo α (s-peakTime δ α k) := by
  let u := peakTime δ α k
  have hu : 0 < u := peak_pos hd ha hk
  have hp := div_pos hs hu
  change timePower δ (s/u) ^ k ≤ expo α (s-u)
  rw [timePower,ENNReal.ofReal_rpow_of_pos hp,← ENNReal.ofReal_pow (by positivity),
    ← Real.rpow_mul_natCast hp.le,Real.rpow_def_of_pos hp,expo]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  refine le_trans (mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hp) (by positivity)) ?_
  have he : δ*k = α*u := by unfold u peakTime; field_simp
  rw [he]
  exact le_of_eq (by field_simp)

variable [IsSFiniteKernel G]

theorem Similarity.peak (S : Similarity G h δ) (hd : 0 < δ) (ha : 0 < α)
    {k : ℕ} (hk : 0 < k) (hs : 0 < s) :
    Jterm G h k s ≤ expo α (s-peakTime δ α k) * Jterm G h k (peakTime δ α k) := by
  have hu := peak_pos hd ha hk
  have he := S.J (div_pos hs hu) k (peakTime δ α k)
  rw [div_mul_cancel₀ _ hu.ne'] at he
  rw [he]
  exact mul_le_mul_left (peak_power hd ha hk hs) _

def peakFactor (α β : ℝ) := ENNReal.ofReal β * (ENNReal.ofReal (β-α))⁻¹

theorem peakFactor_finite (hab : α < β) : peakFactor α β ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne')

theorem Similarity.Q_peak (S : Similarity G h δ) (hd : 0 < δ) (ha : 0 < α) (hab : α < β)
    {k : ℕ} (hk : 0 < k) :
    Qterm G h β k ≤ peakFactor α β *
      (expo (-α) (peakTime δ α k) * Jterm G h k (peakTime δ α k)) := by
  rw [Qterm_eq G S.meas (ha.trans hab),peakFactor,mul_assoc,
    ← laplace_one (sub_pos.mpr hab),← lintegral_mul_const _ (expo_meas _)]
  apply mul_le_mul_right
  apply lintegral_mono_ae
  filter_upwards [show ∀ᵐ s ∂dt, 0 < s from ae_restrict_mem measurableSet_Ioi] with s hs
  refine (mul_le_mul_right (S.peak hd ha hk hs) _).trans_eq ?_
  rw [expo_sub,show -(β-α) = -β+α by ring,expo_add]
  ring

theorem series_term_le (G : Kernel ℝ (Space d)) (h : Space d → ℂ) (C c : ℝ≥0∞)
    (t : ℝ) (k : ℕ) :
    C * (c^k * Jterm G h k t) ≤ momentSeries G h C c t :=
  mul_le_mul_right (le_tsum (fun n => c^n * Jterm G h n t) k) C

theorem series_constant_le (G : Kernel ℝ (Space d)) (h : Space d → ℂ) (C c : ℝ≥0∞) (t : ℝ) :
    C ≤ momentSeries G h C c t := by
  simpa only [pow_zero,Jterm_zero,mul_one] using series_term_le G h C c t 0

theorem Similarity.peak_lower (S : Similarity G h δ) (hd : 0 < δ) (ha : 0 < α)
    (hab : α < β) {k : ℕ} (hk : 0 < k) (he : M ≤ c^k * Qterm G h β k) (C : ℝ≥0∞) :
    C * (M / peakFactor α β) * expo α (peakTime δ α k) ≤
      momentSeries G h C c (peakTime δ α k) := by
  let u := peakTime δ α k
  have hb : M / peakFactor α β ≤ expo (-α) u * (c^k * Jterm G h k u) := by
    refine ENNReal.div_le_of_le_mul' ((he.trans
      (mul_le_mul_right (S.Q_peak hd ha hab hk) _)).trans_eq ?_)
    unfold u
    ring
  rw [mul_assoc]
  refine le_trans (mul_le_mul_right (mul_le_mul_left hb (expo α u)) C) ?_
  rw [mul_right_comm (expo (-α) u),expo_cancel,one_mul]
  exact series_term_le G h C c _ k

end BJ2026
