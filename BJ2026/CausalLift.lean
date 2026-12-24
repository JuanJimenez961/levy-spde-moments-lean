module

public import BJ2026.Drift

/-!
# The spatial lift in lag coordinates
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {Z Y U : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)}
    {p q t T β η : ℝ} {C : ℝ≥0∞} {a : ST d}


theorem pnorm_mul (f : Ω → ℝ) (c : ℝ) (p : ℝ) :
    pnorm P p (fun ω => f ω * c) = ‖c‖ₑ * pnorm P p f := by
  rw [show (fun ω => f ω * c) = c • f by ext ω; simp [mul_comm]]
  exact eLpNorm_const_smul _ _ _ _

/-- Windowed profile that dominates the lag-coordinate lift. -/
def lagProfile (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) (T : ℝ) (u : ST d) :=
  (Ioo 0 T).indicator (fun _ => (1:ℝ≥0∞)) u.1 * profile G κ u

def weightedSlice (Z : LevyIntegration.Field d Ω) (κ : Space d → ℝ) (u : ST d) (v : Space d × Ω) :=
  Z ((u.1,v.1),v.2) * κ (u.2-v.1)

theorem slice_meas (hz : Measurable Z) (hk : Measurable κ) (u : ST d) :
    Measurable (weightedSlice Z κ u) :=
  (hz.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).mul
    (hk.comp (measurable_const.sub measurable_fst))

theorem slice_bound (κ : Space d → ℝ) (ha : a.1 ≤ T)
    (h : ∀ v : ST d, v.1 ≤ T → pnorm P p (pt Z v) ≤ C) (u : ST d) (y : Space d) :
    pnorm P p (fun ω => weightedSlice (causal Z a) κ u (y,ω)) ≤
      (C * (Ioo 0 T).indicator (fun _ => (1:ℝ≥0∞)) u.1) * ‖κ (u.2-y)‖ₑ := by
  have he := causal_bound_const ha h (u.1,y)
  change pnorm P p (fun ω => pt (causal Z a) (u.1,y) ω * κ (u.2-y)) ≤ _
  rw [pnorm_mul,mul_comm]
  refine mul_le_mul_left (he.trans_eq ?_) _
  by_cases hu : u.1 ∈ Ioo 0 T <;> simp [hu]

variable [IsSFiniteKernel G]

theorem profile_energy (G : Kernel ℝ (Space d)) [IsSFiniteKernel G] (hk : Measurable κ)
    (T : ℝ) :
    (∫⁻ u, lagProfile G κ T u ^ (2:ℝ)) = kernelMoment G κ 2 T := by
  have hm : Measurable (lagProfile G κ T) :=
    ((measurable_const.indicator measurableSet_Ioo).comp measurable_fst).mul (profile_meas G hk)
  rw [Measure.volume_eq_prod,lintegral_prod _ (hm.pow_const (2:ℝ)).aemeasurable,
    kernelMoment,during,← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Ioo 0 T <;> simp [hs,lagProfile,kPower]

theorem lagProfile_meas (G : Kernel ℝ (Space d)) [IsSFiniteKernel G] (hk : Measurable κ)
    (T : ℝ) : Measurable (lagProfile G κ T) :=
  ((measurable_const.indicator measurableSet_Ioo).comp measurable_fst).mul (profile_meas G hk)

theorem lagProfile_finite (b : KernelData G κ) (T : ℝ) :
    ∀ᵐ u ∂volume, lagProfile G κ T u ≠ ∞ := by
  have h := b.linear.finite T
  rw [← profile_energy G b.meas] at h
  filter_upwards [ae_lt_top ((lagProfile_meas G b.meas T).pow_const (2:ℝ)) h] with u hu
  exact fun e => hu.ne (by simp [e])

theorem causal_lift_bound [IsProbabilityMeasure P] (hk : Measurable κ) (hz : Measurable Z)
    (ha : a.1 ≤ T) (h : ∀ v : ST d, v.1 ≤ T → pnorm P 2 (pt Z v) ≤ C) (u : ST d) :
    pnorm P 2 (pt (lift G κ (causal Z a)) u) ≤ C * lagProfile G κ T u := by
  have hm := slice_meas (causal_meas hz a) hk u
  refine (pnorm_integral (μ := G u.1) hm (by norm_num : (1:ℝ) ≤ 2)).trans
    ((lintegral_mono (slice_bound κ ha h u)).trans_eq ?_)
  rw [lagProfile,← mul_assoc,profile,lintegral_const_mul _
    (show Measurable (fun y => ‖κ (u.2-y)‖ₑ) from (hk.comp (measurable_const.sub measurable_id)).eNorm)]

theorem nhds_time (ha : a.1 < T) : ∀ᶠ u in 𝓝 a, u.1 ≤ T :=
  (continuousAt_fst.eventually (gt_mem_nhds ha)).mono fun _ hu => hu.le

theorem causal_lift_point [IsProbabilityMeasure P] (b : KernelData G κ) (hz : Measurable Z)
    (ha : a.1 < T) (hC : C ≠ ∞) (h : ∀ v : ST d, v.1 ≤ T → pnorm P 2 (pt Z v) ≤ C)
    (hc : MeanContinuous P Z) {u : ST d} (hu : u.1 ≠ a.1) (hf : lagProfile G κ T u ≠ ∞) :
    Tendsto (fun v => pnorm P 2
      (pt (lift G κ (causal Z v)) u - pt (lift G κ (causal Z a)) u)) (𝓝 a) (𝓝 0) := by
  let F (v : ST d) := weightedSlice (causal Z v) κ u
  let M (y : Space d) := (C * (Ioo 0 T).indicator (fun _ => (1:ℝ≥0∞)) u.1) * ‖κ (u.2-y)‖ₑ
  have hm (v : ST d) : Measurable (F v) := slice_meas (causal_meas hz _) b.meas _
  have hM : (∫⁻ y, M y ∂G u.1) ≠ ∞ := by
    unfold M
    rw [lintegral_const_mul _ (show Measurable (fun y => ‖κ (u.2-y)‖ₑ) from
      (b.meas.comp (measurable_const.sub measurable_id)).eNorm),mul_assoc]
    exact ENNReal.mul_ne_top hC hf
  change Tendsto (fun v => pnorm P 2 (avg (G u.1) (F v) - avg (G u.1) (F a))) (𝓝 a) (𝓝 0)
  refine avg_tendsto (hm a) hm (by norm_num : (1:ℝ) ≤ 2) hM
    (ae_of_all _ (slice_bound κ ha.le h u)) ?_ ?_
  · filter_upwards [nhds_time ha] with v hv
    exact ae_of_all _ (slice_bound κ hv h u)
  · refine ae_of_all _ fun y => ?_
    have hy := causal_tendsto (u := (u.1,y)) (a := a) hc hu
    have ht := en_mul_zero (C := ‖κ (u.2-y)‖ₑ) eNorm_ne_top hy
    refine ht.congr' (Eventually.of_forall fun v => ?_)
    rw [← pnorm_mul]
    simp only [Pi.sub_apply,F,weightedSlice,pt,sub_mul]

end BJ2026
