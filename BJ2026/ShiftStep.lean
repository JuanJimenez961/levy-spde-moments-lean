module

public import BJ2026.JointVersion

/-!
# Translation commutes with each convolution and with the Picard map
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {Z Y U : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)}
    {e : Equation} {a : ST d} {v : Space d} {I J : Ω → ℝ}


variable {F : Functional d}

theorem move_lift (G : Kernel ℝ (Space d)) (hk : Measurable κ) (hy : Measurable Y)
    (v : Space d) (a : ST d) :
    lift (lag G (move v a)) κ (shiftField (-v) Y) =
      shiftField (-v) (lift (lag G a) κ Y) := by
  ext z
  have hs : Measurable (shiftField (-v) Y) :=
    hy.comp (((move_meas _).comp measurable_fst).prodMk measurable_snd)
  let z' : ST d × Ω := (move (-v) z.1,z.2)
  by_cases h : z.1.1 ∈ Ioo 0 a.1
  · have hm : Measurable (liftIntegrand κ (shiftField (-v) Y) z) :=
      (liftIntegrand_meas hk hs).comp measurable_prodMk_left
    have hm' : Measurable (liftIntegrand κ Y z') :=
      (liftIntegrand_meas hk hy).comp measurable_prodMk_left
    change (∫ y, liftIntegrand κ (shiftField (-v) Y) z y ∂lag G (move v a) z.1.1) =
      ∫ y, liftIntegrand κ Y z' y ∂lag G a z.1.1
    rw [lag_in (a := move v a) h,lag_in h,
      integral_map (φ := fun y => (move v a).2-y)
        (measurable_const.sub measurable_id).aemeasurable hm.aestronglyMeasurable,
      integral_map (φ := fun y => a.2-y)
        (measurable_const.sub measurable_id).aemeasurable hm'.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [liftIntegrand,shiftField,z',move]
    rw [show a.2+v-y+-v = a.2-y by abel,
      show z.1.2-(a.2+v-y) = z.1.2 + -v - (a.2-y) by abel]
  · have he : z.1.1 ∉ Ioo 0 (move v a).1 := h
    unfold shiftField lift
    rw [lag_out he,lag_out (a := a) (s := (move (-v) z.1).1) h]
    simp

theorem Represents.lift_eq [IsSFiniteKernel G] {N : Ω → Config d} (h : Represents ξ N F Z)
    (hz : Measurable Z) (hk : Measurable κ) (a : ST d) :
    lift (lag G a) κ Z =ᵐ[(base d).prod P]
      lift (lag G a) κ (fun u => F (u.1,N u.2)) := by
  let _ := ξ.isProbability
  refine lift_congr _ hk hz h.1.measurable ?_
  filter_upwards [show ∀ᵐ s ∂dt, 0 < s from ae_restrict_mem measurableSet_Ioi] with s hs
  exact fun y => h.2 (s,y) hs

theorem shift_stochastic [IsSFiniteKernel G] (hz : ξ.Predictable Z)
    (hc : MeanContinuous P Z) (hk : Measurable κ) (h : Equivariant ξ v Z)
    (hu : Stochastic ξ G κ Z U) : Equivariant ξ v U := by
  let _ := ξ.isProbability
  obtain ⟨F,hf,h1,h2⟩ := joint_version hz hc h
  intro a
  let A := evaluate (translated ξ v) F
  let B := shiftField (-v) A
  have hp : ξ.Predictable A := h2.1
  have hb : ξ.Predictable B := shift_pred hp _
  have hy : lift (lag G (move v a)) κ Z =ᵐ[(base d).prod P]
      lift (lag G (move v a)) κ B := by
    refine lift_congr _ hk hz.measurable hb.measurable ?_
    filter_upwards [show ∀ᵐ s ∂dt, 0 < s from ae_restrict_mem measurableSet_Ioi] with s hs
    intro y
    have he := h2.2 (move (-v) (s,y)) hs
    filter_upwards [he] with ω hω
    simpa only [pt,shiftField,move_neg_cancel,B,A,evaluate] using hω
  have hj := integral_replace (hu (move v a)) (lift_predictable _ hk hz)
    (lift_predictable _ hk hb) hy
  unfold B at hj
  rw [move_lift G hk hp.measurable] at hj
  exact integral_pair (lift_meas (lag G a) hk hf) (integral_replace (hu a)
    (lift_predictable _ hk hz) (lift_predictable _ hk h1.1)
    (h1.lift_eq hz.measurable hk a)) hj

theorem Represents.drift_eq [IsSFiniteKernel G] {N : Ω → Config d} (h : Represents ξ N F Z)
    (hz : Measurable Z) (a : ST d) :
    pt (drift G Z) a =ᵐ[P] pt (drift G F) a ∘ N := by
  let _ := ξ.isProbability
  let Y : LevyIntegration.Field d Ω := fun z => F (z.1,N z.2)
  have hy : Measurable Y := h.1.measurable
  have he : causal Z a =ᵐ[(dt ⊗ₘ G).prod P] causal Y a := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (causal_meas hz a) (causal_meas hy a))).mpr (ae_of_all _ fun u => ?_)
    change pt (causal Z a) u =ᵐ[P] pt (causal Y a) u
    by_cases hu : u.1 ∈ Ioo 0 a.1
    · rw [causal_in hu,causal_in hu]
      exact h.2 (a-u) (sub_pos.mpr hu.2)
    · rw [causal_out hu,causal_out hu]
  filter_upwards [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)]
    with ω hω
  exact integral_congr_ae hω

omit [MeasurableSpace Ω] in
theorem drift_move (G : Kernel ℝ (Space d)) (Z : LevyIntegration.Field d Ω)
    (v : Space d) (a : ST d) :
    pt (drift G Z) (move v a) = pt (drift G (shiftField v Z)) a := by
  ext ω
  change (∫ u, causal Z (move v a) (u,ω) ∂dt ⊗ₘ G) =
    ∫ u, causal (shiftField v Z) a (u,ω) ∂dt ⊗ₘ G
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [causal,move,shiftField,Prod.sub_def]
  rw [show a.2+v-u.2 = a.2-u.2+v by abel]
  split <;> simp_all only [ite_true,ite_false]

theorem shift_drift [IsSFiniteKernel G] (hz : ξ.Predictable Z)
    (hc : MeanContinuous P Z) (h : Equivariant ξ v Z) :
    Equivariant ξ v (drift G Z) := by
  obtain ⟨F,hf,h1,h2⟩ := joint_version hz hc h
  intro a
  rw [drift_move]
  exact ⟨pt (drift G F) a,avg_meas (causal_meas hf a),h1.drift_eq hz.measurable a,
    h2.drift_eq (shift_pred hz v).measurable a⟩

theorem Step.equivariant [IsSFiniteKernel G] (s : Step ξ G κ e Z Y) (hk : Measurable κ)
    (hz : Regular ξ Z) (h : Equivariant ξ v Z) : Equivariant ξ v Y := by
  obtain ⟨U,hU,he⟩ := s
  have hσ := hz.comp e.noiseLip
  have hb := hz.comp e.driftLip
  have hn := shift_stochastic hσ.pred hσ.cont hk (h.comp e.noiseLip.continuous.measurable) hU
  have hd := shift_drift (G := G) hb.pred hb.cont (h.comp e.driftLip.continuous.measurable)
  exact fun a => (((ShiftPair.constant ξ v e.η).add (hn a)).add (hd a)).congr (he a) (he _)

end BJ2026
