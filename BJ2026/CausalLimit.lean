module

public import BJ2026.CausalLift

/-!
# Continuity in mean square before translating the lift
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


theorem pnorm_zero_limit {ι : Type*} {l : Filter ι} {F : ι → Ω → ℝ} (hp : 0 < p)
    (hm : ∀ i, Measurable (F i)) (h : Tendsto (fun i => moment P p (F i)) l (𝓝 0)) :
    Tendsto (fun i => pnorm P p (F i)) l (𝓝 0) := by
  have ht := h.ennrpow_const p⁻¹
  rw [ENNReal.zero_rpow_of_pos (by positivity : 0 < p⁻¹)] at ht
  exact ht.congr' (Eventually.of_forall fun i => (pnorm_eq hp (hm i).aemeasurable).symm)

theorem moment_zero_limit {ι : Type*} {l : Filter ι} {F : ι → Ω → ℝ} (hp : 0 < p)
    (hm : ∀ i, Measurable (F i)) (h : Tendsto (fun i => pnorm P p (F i)) l (𝓝 0)) :
    Tendsto (fun i => moment P p (F i)) l (𝓝 0) := by
  have ht := h.ennrpow_const p
  rw [ENNReal.zero_rpow_of_pos hp] at ht
  exact ht.congr' (Eventually.of_forall fun i => pnorm_pow hp (hm i).aemeasurable)

theorem moment_by_pt [SFinite P] (hz : Measurable Z) (hp : 0 < p) :
    moment (volume.prod P) p Z = ∫⁻ u, pnorm P p (pt Z u) ^ p := by
  rw [moment,lintegral_prod _ (hz.eNorm.pow_const p).aemeasurable]
  exact lintegral_congr fun u => (pnorm_pow hp (pt_meas hz u).aemeasurable).symm

theorem volume_fst_ne (t : ℝ) (d : ℕ) : ∀ᵐ u : ST d ∂volume, u.1 ≠ t :=
  (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae
    (show ∀ᵐ r : ℝ ∂volume, r ≠ t by simp [ae_iff])

variable [IsSFiniteKernel G] [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem lag_bound_finite (b : KernelData G κ) (hC : C ≠ ∞) (T : ℝ) :
    (∫⁻ u, (C * lagProfile G κ T u) ^ (2:ℝ)) ≠ ∞ := by
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  have hf := ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0:ℝ) ≤ 2) hC
  rw [lintegral_const_mul' _ _ hf,profile_energy G b.meas]
  exact ENNReal.mul_ne_top hf (b.linear.finite T)

theorem causal_lift_mem (b : KernelData G κ) (hz : Measurable Z) (hb : BoundedP P 2 Z)
    (a : ST d) : MemLp (lift G κ (causal Z a)) 2 (volume.prod P) := by
  obtain ⟨C,hC,h⟩ := hb (max 1 a.1) (lt_sup_of_lt_left zero_lt_one)
  have hm := lift_meas G b.meas (causal_meas hz a)
  apply (moment_two_iff hm.aemeasurable).mp
  rw [moment_by_pt hm (by norm_num)]
  exact ne_top_of_le_ne_top (lag_bound_finite b hC (max 1 a.1))
    (lintegral_mono fun u => ENNReal.rpow_le_rpow
      (causal_lift_bound b.meas hz (le_max_right _ _) h u) (by norm_num))

theorem causal_lift_tendsto (b : KernelData G κ) (hz : Measurable Z) (hb : BoundedP P 2 Z)
    (hc : MeanContinuous P Z) (a : ST d) :
    Tendsto (fun v => pnorm (volume.prod P) 2
      (lift G κ (causal Z v) - lift G κ (causal Z a))) (𝓝 a) (𝓝 0) := by
  obtain ⟨T,hT,ha⟩ : ∃ T, 0 < T ∧ a.1 < T :=
    ⟨max 1 (a.1+1),lt_sup_of_lt_left zero_lt_one,lt_sup_of_lt_right (lt_add_one _)⟩
  obtain ⟨C,hC,h⟩ := hb T hT
  let F (v : ST d) := lift G κ (causal Z v)
  have hm (v : ST d) : Measurable (F v - F a) :=
    (lift_meas G b.meas (causal_meas hz v)).sub (lift_meas G b.meas (causal_meas hz a))
  have h2 : (0:ℝ) < 2 := by norm_num
  refine pnorm_zero_limit h2 hm ?_
  rw [funext (fun v => moment_by_pt (P := P) (hm v) h2)]
  refine en_dominated_zero ?_ (lag_bound_finite b (ENNReal.add_ne_top.mpr ⟨hC,hC⟩) T) ?_ ?_
  · exact Eventually.of_forall fun v => (pnorm_meas (hm v) h2).pow_const _
  · filter_upwards [nhds_time ha] with v hv
    refine ae_of_all _ fun u => ENNReal.rpow_le_rpow ?_ h2.le
    rw [add_mul]
    exact (pnorm_sub (by norm_num : (1:ℝ) ≤ 2) (pt (F v) u) (pt (F a) u)).trans
      (add_le_add (causal_lift_bound b.meas hz hv h u) (causal_lift_bound b.meas hz ha.le h u))
  · filter_upwards [lagProfile_finite b T,volume_fst_ne a.1 d] with u hf hu
    have H := (causal_lift_point b hz ha hC h hc hu hf).ennrpow_const (2:ℝ)
    rw [ENNReal.zero_rpow_of_pos h2] at H
    exact H

end BJ2026
