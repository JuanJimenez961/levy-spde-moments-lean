module

public import BJ2026.Fundamental
public import BJ2026.RandomIntegral
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The ordinary convolution in the mild equation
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


/-- Input in lag coordinates (r,y). -/
def causal (Z : LevyIntegration.Field d Ω) (a : ST d) : LevyIntegration.Field d Ω :=
  fun z => if z.1.1 ∈ Ioo 0 a.1 then Z (a-z.1,z.2) else 0

def drift (G : Kernel ℝ (Space d)) (Z : LevyIntegration.Field d Ω) : LevyIntegration.Field d Ω :=
  fun z => avg (dt ⊗ₘ G) (causal Z z.1) z.2

theorem causal_meas (hz : Measurable Z) (a : ST d) : Measurable (causal Z a) :=
  Measurable.ite (measurableSet_Ioo.preimage measurable_fst.fst)
    (hz.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)) measurable_const

omit [MeasurableSpace Ω] in
theorem causal_in {u : ST d} (hu : u.1 ∈ Ioo 0 a.1) :
    pt (causal Z a) u = pt Z (a-u) := by
  funext ω
  simp [causal,pt,hu]

omit [MeasurableSpace Ω] in
theorem causal_out {u : ST d} (hu : u.1 ∉ Ioo 0 a.1) :
    pt (causal Z a) u = 0 := by
  funext ω
  simp [causal,pt,hu]

omit [MeasurableSpace Ω] in
theorem causal_upTo (Z : LevyIntegration.Field d Ω) (a : ST d) :
    causal Z a = causal (Noise.upTo a.1.toNNReal Z) a := by
  ext ⟨u,ω⟩
  by_cases hu : u.1 ∈ Ioo 0 a.1
  · have ha := hu.1.trans hu.2
    have h : 0 < a.1-u.1 ∧ a.1-u.1 ≤ a.1 := ⟨sub_pos.mpr hu.2, sub_le_self _ hu.1.le⟩
    simp [causal,hu,Noise.upTo,Real.coe_toNNReal _ ha.le,h]
  · simp [causal,hu]

theorem causal_bound {M : ℝ → ℝ≥0∞} (a : ST d)
    (h : ∀ u : ST d, u.1 ∈ Ioo 0 a.1 → pnorm P p (pt Z u) ≤ M u.1) (u : ST d) :
    pnorm P p (pt (causal Z a) u) ≤
      (Ioo 0 a.1).indicator (fun r => M (a.1-r)) u.1 := by
  by_cases hu : u.1 ∈ Ioo 0 a.1
  · rw [causal_in hu,indicator_of_mem hu]
    exact h (a-u) ⟨sub_pos.mpr hu.2,sub_lt_self _ hu.1⟩
  · rw [causal_out hu,pnorm_zero,indicator_of_notMem hu]

theorem causal_bound_const (ha : a.1 ≤ T) (h : ∀ u : ST d, u.1 ≤ T → pnorm P p (pt Z u) ≤ C)
    (u : ST d) : pnorm P p (pt (causal Z a) u) ≤ (Ioo 0 T).indicator (fun _ => C) u.1 := by
  by_cases hu : u.1 ∈ Ioo 0 a.1
  · rw [causal_in hu,indicator_of_mem ((Ioo_subset_Ioo_right ha) hu)]
    exact h (a-u) ((sub_le_self _ hu.1.le).trans ha)
  · rw [causal_out hu,pnorm_zero]
    exact zero_le

theorem causal_tendsto (h : MeanContinuous P Z) {u : ST d} (hu : u.1 ≠ a.1) :
    Tendsto (fun v => pnorm P 2 (pt (causal Z v) u - pt (causal Z a) u)) (𝓝 a) (𝓝 0) := by
  rcases lt_or_ge 0 u.1 with h0 | h0
  · rcases hu.lt_or_gt with hlt | hgt
    · refine ((h (a-u)).comp (continuousAt_id.sub continuousAt_const)).congr' ?_
      filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hlt)] with v hv
      rw [causal_in (show u.1 ∈ Ioo 0 v.1 from ⟨h0,hv⟩),causal_in (show u.1 ∈ Ioo 0 a.1 from ⟨h0,hlt⟩)]
      rfl
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hgt)] with v hv
      rw [causal_out (show u.1 ∉ Ioo 0 v.1 from fun hh => not_lt_of_ge hv.le hh.2),
        causal_out (show u.1 ∉ Ioo 0 a.1 from fun hh => not_lt_of_ge hgt.le hh.2),
        sub_zero,pnorm_zero]
  · have e (v : ST d) : u.1 ∉ Ioo 0 v.1 := fun hh => (not_lt_of_ge h0) hh.1
    simp_rw [fun v => causal_out (Z := Z) (e v),sub_zero,pnorm_zero]
    exact tendsto_const_nhds

variable [IsSFiniteKernel G]

omit [IsSFiniteKernel G] in
theorem drift_adapted (hz : ξ.Predictable Z) (a : ST d) :
    Measurable[ξ.F a.1.toNNReal] (pt (drift G Z) a) := by
  change Measurable[ξ.F a.1.toNNReal] (avg (dt ⊗ₘ G) (causal Z a))
  rw [causal_upTo]
  have h := hz.measurable_upTo a.1.toNNReal
  let _ := ξ.F a.1.toNNReal
  exact avg_meas (causal_meas h a)

theorem drift_weight (G : Kernel ℝ (Space d)) [IsSFiniteKernel G] (t : ℝ)
    {M : ℝ → ℝ≥0∞} (hm : Measurable M) :
    (∫⁻ u : ST d, (Ioo 0 t).indicator M u.1 ∂dt ⊗ₘ G) = ∫⁻ r, M r * mass G r ∂during t := by
  rw [Measure.lintegral_compProd (f := fun u : ST d => (Ioo 0 t).indicator M u.1) ((hm.indicator measurableSet_Ioo).comp measurable_fst),
    ← during_restrict,← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun r => ?_
  by_cases hr : r ∈ Ioo 0 t <;> simp [hr,mass]

theorem drift_bound [IsProbabilityMeasure P] (hp : 1 ≤ p)
    (hz : Measurable Z) (a : ST d) {M : ℝ → ℝ≥0∞} (hm : Measurable M)
    (h : ∀ u : ST d, u.1 ∈ Ioo 0 a.1 → pnorm P p (pt Z u) ≤ M u.1) :
    pnorm P p (pt (drift G Z) a) ≤ ∫⁻ r, M (a.1-r) * mass G r ∂during a.1 := by
  rw [← drift_weight G a.1 (M := fun r => M (a.1-r)) (hm.comp (measurable_const.sub measurable_id))]
  exact (pnorm_integral (causal_meas hz a) hp).trans (lintegral_mono (causal_bound a h))

theorem drift_dom (b : KernelData G κ) (hC : C ≠ ∞) (T : ℝ) :
    (∫⁻ u : ST d, (Ioo 0 T).indicator (fun _ => C) u.1 ∂dt ⊗ₘ G) ≠ ∞ := by
  rw [drift_weight G T measurable_const,lintegral_const_mul _ (mass_meas G)]
  exact ENNReal.mul_ne_top hC (b.drift T)

theorem drift_integrable [IsProbabilityMeasure P] (b : KernelData G κ)
    (hz : Measurable Z) (hb : BoundedP P 2 Z) (a : ST d) :
    Integrable (causal Z a) ((dt ⊗ₘ G).prod P) := by
  obtain ⟨T,hT,ha⟩ : ∃ T, 0 < T ∧ a.1 ≤ T := ⟨max 1 a.1,lt_sup_of_lt_left zero_lt_one,le_max_right _ _⟩
  obtain ⟨C,hC,h⟩ := hb T hT
  exact avg_integrable (causal_meas hz a) (by norm_num : (1:ℝ) ≤ 2) (drift_dom b hC T)
    (ae_of_all _ (causal_bound_const ha h))

theorem drift_meanContinuous [IsProbabilityMeasure P] (b : KernelData G κ)
    (hz : Measurable Z) (hb : BoundedP P 2 Z) (hc : MeanContinuous P Z) :
    MeanContinuous P (drift G Z) := by
  intro a
  obtain ⟨T,hT,ha⟩ : ∃ T, 0 < T ∧ a.1 < T :=
    ⟨max 1 (a.1+1),lt_sup_of_lt_left zero_lt_one,lt_sup_of_lt_right (lt_add_one _)⟩
  obtain ⟨C,hC,h⟩ := hb T hT
  change Tendsto (fun i => pnorm P 2 (avg (dt ⊗ₘ G) (causal Z i) - avg (dt ⊗ₘ G) (causal Z a))) (𝓝 a) (𝓝 0)
  refine avg_tendsto (μ := dt ⊗ₘ G) (l := 𝓝 a) (B := causal Z) (causal_meas hz a) (causal_meas hz) (by norm_num : (1:ℝ) ≤ 2)
    (drift_dom b hC T) (ae_of_all _ (causal_bound_const ha.le h)) ?_ ?_
  · filter_upwards [continuousAt_fst.eventually (gt_mem_nhds ha)] with u hu
    exact ae_of_all _ (causal_bound_const hu.le h)
  · have hh : ∀ᵐ s ∂dt, s ≠ a.1 :=
      ae_restrict_of_ae (by simp [ae_iff])
    filter_upwards [Measure.ae_compProd_of_ae_fst G (measurableSet_singleton _).compl hh] with u hu
    simpa only [pt,Pi.sub_def] using causal_tendsto (u := u) (a := a) hc hu

theorem drift_eq [IsProbabilityMeasure P] (b : KernelData G κ)
    (hz : Measurable Z) (hb : BoundedP P 2 Z) (a : ST d) :
    pt (drift G Z) a =ᵐ[P] fun ω =>
      ∫ r, ∫ y, Z ((a.1-r,a.2-y),ω) ∂G r ∂during a.1 := by
  filter_upwards [(drift_integrable b hz hb a).prod_left_ae] with ω hω
  change (∫ u, causal Z a (u,ω) ∂dt ⊗ₘ G) = _
  rw [Measure.integral_compProd hω,← during_restrict,← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  by_cases hr : r ∈ Ioo 0 a.1 <;> simp [causal,hr,Prod.sub_def]

theorem drift_sub [IsProbabilityMeasure P] (b : KernelData G κ)
    (hz : Measurable Z) (hb : BoundedP P 2 Z) (hy : Measurable Y) (hyb : BoundedP P 2 Y)
    (a : ST d) : pt (drift G (Z-Y)) a =ᵐ[P] pt (drift G Z) a - pt (drift G Y) a := by
  have h : causal (Z-Y) a = causal Z a - causal Y a := by
    funext z
    by_cases hh : z.1.1 ∈ Ioo 0 a.1 <;> simp [causal,hh]
  change avg _ (causal (Z-Y) a) =ᵐ[P] _
  rw [h]
  exact avg_sub (drift_integrable b hz hb a) (drift_integrable b hy hyb a)

omit [IsSFiniteKernel G] [MeasurableSpace Ω] in
theorem drift_zero_time (G : Kernel ℝ (Space d)) (Z : LevyIntegration.Field d Ω)
    (ha : a.1 ≤ 0) : pt (drift G Z) a = 0 := by
  ext ω
  simp [pt,drift,avg,causal,Ioo_eq_empty_of_le ha]

end BJ2026
