module

public import BJ2026.CausalLimit

/-!
# Translation back to the white-noise integrand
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


local instance stHaar (d : ℕ) : (volume : Measure (ST d)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

def reflect (a : ST d) (z : ST d × Ω) := (a-z.1,z.2)

theorem reflect_preserving [SFinite P] (a : ST d) :
    MeasurePreserving (reflect a) (volume.prod P) (volume.prod P) := by
  have ht : MeasurePreserving (fun x : ST d => a-x) volume volume := by
    simpa only [Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_left volume a).comp (Measure.measurePreserving_neg volume)
  exact ht.prod (MeasurePreserving.id _)

theorem lift_reflect (G : Kernel ℝ (Space d)) (hz : Measurable Z) (hk : Measurable κ)
    (he : Function.Even κ) (a : ST d) :
    lift (lag G a) κ Z = lift G κ (causal Z a) ∘ reflect a := by
  funext z
  have iff' : a.1-z.1.1 ∈ Ioo 0 a.1 ↔ z.1.1 ∈ Ioo 0 a.1 := by
    simp only [mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
  by_cases hs : z.1.1 ∈ Ioo 0 a.1
  · change (∫ y, Z ((z.1.1,y),z.2) * κ (z.1.2-y) ∂lag G a z.1.1) =
      ∫ y, causal Z a ((a.1-z.1.1,y),z.2) * κ (a.2-z.1.2-y) ∂G (a.1-z.1.1)
    have hm : Measurable (fun y => Z ((z.1.1,y),z.2) * κ (z.1.2-y)) :=
      (hz.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)).mul
        (hk.comp (measurable_const.sub measurable_id))
    rw [lag_in hs,integral_map (φ := fun y => a.2-y)
      (measurable_const.sub measurable_id).aemeasurable hm.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [show z.1.2 - (a.2-y) = -(a.2-z.1.2-y) by abel,he _]
    simp [causal,Prod.sub_def,iff',hs]
  · simp [lift,lag_out hs,reflect,liftIntegrand,causal,iff',hs]

omit [MeasurableSpace Ω] in
theorem lift_upTo (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) (Z : LevyIntegration.Field d Ω)
    (a : ST d) :
    Noise.upTo a.1.toNNReal (lift (lag G a) κ Z) = lift (lag G a) κ Z := by
  ext z
  by_cases hs : z.1.1 ∈ Ioo 0 a.1
  · have ha := hs.1.trans hs.2
    simp [Noise.upTo,Real.coe_toNNReal _ ha.le,hs.1,hs.2.le]
  · simp [Noise.upTo,lift,lag_out hs,Set.indicator]

omit [MeasurableSpace Ω] in
theorem lift_zero_time (G : Kernel ℝ (Space d)) (κ : Space d → ℝ)
    (Z : LevyIntegration.Field d Ω) (ha : a.1 ≤ 0) : lift (lag G a) κ Z = 0 := by
  ext z
  have hs : z.1.1 ∉ Ioo 0 a.1 := by simp [Ioo_eq_empty_of_le ha]
  simp [lift,lag_out hs]

theorem base_le_volume (d : ℕ) : base d ≤ volume :=
  Measure.prod_mono Measure.restrict_le_self le_rfl

theorem reflect_bound [SFinite P] (hz : Measurable Z) (a : ST d) :
    pnorm ((base d).prod P) 2 (Z ∘ reflect a) ≤ pnorm (volume.prod P) 2 Z := by
  refine (eLpNorm_mono_measure _ (Measure.prod_mono (base_le_volume d) le_rfl)).trans_eq ?_
  exact eLpNorm_comp_measurePreserving hz.aestronglyMeasurable (reflect_preserving a)

theorem reflect_diff [IsProbabilityMeasure P] (hz : Measurable Z) (hy : Measurable Y)
    (a v : ST d) :
    pnorm ((base d).prod P) 2 (Y ∘ reflect v - Z ∘ reflect a) ≤
      pnorm (volume.prod P) 2 (Y-Z) +
      pnorm (volume.prod P) 2 (Z ∘ shiftFirst (v-a) - Z) := by
  have e : Y ∘ reflect v - Z ∘ reflect a =
      (Y-Z) ∘ reflect v + (Z ∘ shiftFirst (v-a) - Z) ∘ reflect a := by
    funext z
    simp only [Pi.sub_apply,Pi.add_apply,Function.comp_apply,reflect,shiftFirst]
    rw [show a-z.1+(v-a) = v-z.1 by abel]; ring
  rw [e]
  exact (pnorm_add (by norm_num : (1:ℝ) ≤ 2) _ _).trans
    (add_le_add (reflect_bound (hy.sub hz) v)
      (reflect_bound ((hz.comp (shiftFirst_preserving volume P (v-a)).measurable).sub hz) a))

theorem lift_meanContinuous [IsSFiniteKernel G] [IsProbabilityMeasure P] (b : KernelData G κ)
    (hz : Measurable Z) (hb : BoundedP P 2 Z) (hc : MeanContinuous P Z) (a : ST d) :
    Tendsto (fun v => pnorm ((base d).prod P) 2
      (lift (lag G v) κ Z - lift (lag G a) κ Z)) (𝓝 a) (𝓝 0) := by
  let F (v : ST d) := lift G κ (causal Z v)
  have hm (v : ST d) : Measurable (F v) := lift_meas G b.meas (causal_meas hz v)
  have hu := shift_first_zero (hm a) (causal_lift_mem b hz hb a)
  have hu' := pnorm_zero_limit (by norm_num : (0:ℝ) < 2) (F := fun w : ST d =>
    F a ∘ shiftFirst w - F a) (fun w =>
      ((hm a).comp (shiftFirst_preserving volume P w).measurable).sub (hm a)) hu
  have he : Tendsto (fun v => v-a) (𝓝 a) (𝓝 0) := by
    simpa only [id_eq,sub_self] using (show Tendsto id (𝓝 a) (𝓝 a) from tendsto_id).sub (tendsto_const_nhds (x := a))
  have hd := (causal_lift_tendsto b hz hb hc a).add (hu'.comp he)
  rw [add_zero] at hd
  refine en_zero_le hd (Eventually.of_forall fun v => ?_)
  rw [lift_reflect G hz b.meas b.even v,lift_reflect G hz b.meas b.even a]
  exact reflect_diff (hm a) (hm v) a v

end BJ2026
