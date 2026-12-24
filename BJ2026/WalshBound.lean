module

public import BJ2026.WalshStep

/-!
# The L² estimate for one Gaussian Picard step
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace Topology
variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {s t : ℝ≥0} {A C : Set Ω} {B D : Set (ST d)} {X : Ω → ℝ}

variable {w : GaussianWhite d P} {Z Y : LevyIntegration.Field d Ω}
  {G : Kernel ℝ (Space d)} {κ : Space d → ℝ} {a : ST d} {T θ η : ℝ}

variable {U V : LevyIntegration.Field d Ω} {C D₀ : ℝ≥0∞} {β : ℝ}
  {Seq : ℕ → LevyIntegration.Field d Ω}

def walshFactor (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) (θ T β : ℝ) :=
  ‖θ‖ₑ * (laplace (during T) (2*β) (kPower G κ 2))^((2:ℝ)⁻¹)

theorem small_walsh [IsSFiniteKernel G] (b : LinearData G κ) (θ T : ℝ) :
    ∃ β : ℝ, 0 < β ∧ walshFactor G κ θ T β ≤ WavePLC.ratio 1 := by
  have h₀ : 0 < WavePLC.ratio 1 := by
    apply pos_iff_ne_zero.mpr
    intro hh
    have he := WavePLC.ratio_id zero_lt_one
    rw [hh,mul_zero] at he
    exact (show (2:ℝ≥0∞)⁻¹ ≠ 0 by simp) he.symm
  have h := ((laplace_local (during_le T) (kPower_meas G b.meas 2) (b.linear.finite T)).comp
    (tendsto_id.const_mul_atTop zero_lt_two)).ennrpow_const ((2:ℝ)⁻¹)
  rw [ENNReal.zero_rpow_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)] at h
  have ht : Tendsto (walshFactor G κ θ T) atTop (𝓝 0) :=
    en_mul_zero (eNorm_ne_top (x := θ)) h
  exact ((eventually_gt_atTop (0:ℝ)).and (ht.eventually (gt_mem_nhds h₀))).exists.imp
    fun _ h => ⟨h.1,h.2.le⟩

variable [IsSFiniteKernel G]

theorem walsh_lift_bound (b : LinearData G κ) (hz : w.clock.Predictable Z)
    (hβ : 0 ≤ β) (he : WeightedOn P 2 β T Z C) (ha : a.1 ≤ T) :
    pnorm ((base d).prod P) 2 (lift (lag G a) κ Z) ≤
      (laplace (during T) (2*β) (kPower G κ 2))^((2:ℝ)⁻¹) *
      (C * expo β (max a.1 0)) := by
  let _ := w.probability
  have hm : Measurable (fun r => C * expo β r) := measurable_const.mul (expo_meas _)
  have hu := lift_energy (lag G a) b.meas (WavePLC.predictable_past hz a).measurable hm
    (past_envelope zero_lt_two hz.measurable (he.window ha))
  rw [past_lift,fieldEnergy_prod (lift_meas _ b.meas hz.measurable),
    lag_exponential b zero_lt_two] at hu
  rw [pnorm_le zero_lt_two (lift_meas _ b.meas hz.measurable).aemeasurable,
    ENNReal.mul_rpow_of_nonneg _ _ zero_lt_two.le,ENNReal.rpow_inv_rpow zero_lt_two.ne',
    mul_comm]
  exact hu.trans (mul_le_mul' (ENNReal.rpow_le_rpow (mul_le_mul_right
    (expo_mono hβ (le_max_left _ _)) _) zero_lt_two.le)
    (laplace_mono (during_mono ha) _ _))

theorem WalshStep.affine (h : WalshStep w G κ η θ Z U) (b : LinearData G κ)
    (hz : w.clock.Predictable Z) (hb : BoundedP P 2 Z) (hβ : 0 ≤ β)
    (he : WeightedOn P 2 β T Z C) :
    WeightedOn P 2 β T U (‖η‖ₑ + walshFactor G κ θ T β * C) := by
  let _ := w.probability
  intro a ha
  rw [pnorm_congr 2 (h a),add_mul]
  refine (pnorm_add (P := P) (by norm_num : (1:ℝ) ≤ 2) (fun _ => η)
    (fun ω => pt (w.convolution G κ Z) a ω * θ)).trans (add_le_add ?_ ?_)
  · rw [pnorm_const zero_lt_two]
    exact le_mul_of_one_le_right zero_le (one_le_expo hβ (le_max_right _ _))
  rw [pnorm_mul,walshFactor,mul_assoc,mul_assoc]
  have h₁ := w.walsh_norm (lift_predictable _ b.meas hz) (lag_plus b hz hb a).memLp
  exact mul_le_mul_right (h₁.le.trans (walsh_lift_bound b hz hβ he ha)) _

theorem lift_difference (b : LinearData G κ) (hz : w.clock.Predictable Z)
    (hb : BoundedP P 2 Z) (hy : w.clock.Predictable Y) (hd : BoundedP P 2 Y) (a : ST d) :
    lift (lag G a) κ Z - lift (lag G a) κ Y =ᵐ[(base d).prod P]
      lift (lag G a) κ (Z-Y) := by
  filter_upwards [(lag_domain b hz hb a).absolute,(lag_domain b hy hd a).absolute]
    with z hz' hy'
  simp only [lift,Pi.sub_apply,← integral_sub hz' hy']
  apply integral_congr_ae
  filter_upwards with y
  simp [liftIntegrand,sub_mul]

theorem WalshStep.lip (h : WalshStep w G κ η θ Z U) (g : WalshStep w G κ η θ Y V)
    (b : LinearData G κ) (hz : w.clock.Predictable Z) (hb : BoundedP P 2 Z)
    (hy : w.clock.Predictable Y) (hd : BoundedP P 2 Y) (hβ : 0 ≤ β)
    (he : WeightedOn P 2 β T (Z-Y) C) :
    WeightedOn P 2 β T (U-V) (walshFactor G κ θ T β * C) := by
  intro a ha
  change pnorm P 2 (pt U a - pt V a) ≤ _
  rw [walsh_difference (h a) (g a),walshFactor,mul_assoc,mul_assoc]
  have hh := w.walsh_diff (lift_predictable _ b.meas hz) (lag_plus b hz hb a).memLp
    (lift_predictable _ b.meas hy) (lag_plus b hy hd a).memLp
  rw [pnorm_congr 2 (lift_difference b hz hb hy hd a)] at hh
  exact mul_le_mul_right (hh.le.trans (walsh_lift_bound b (hz.sub hy) hβ he ha)) _

end BJ2026
