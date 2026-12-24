module

public import BJ2026.PredictableL2

/-!
# Time restriction on the weighted completion
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {κ f : Space d → ℝ} {h : Space d → ℂ} {Z H J : LevyIntegration.Field d Ω}
  {C : ℝ≥0∞} {s t u v : ℝ≥0} {D E : NoiseSet d} {X Y : ℝ≥0 → Ω → ℝ}
  {A : Set Ω} {B : Set (ST d × Ω)}

theorem upTo_mem {H : LevyIntegration.Field d Ω} (h : MemLp H 2 ((base d).prod P)) (t : ℝ≥0) :
    MemLp (upTo t H) 2 ((base d).prod P) :=
  h.indicator ((measurableSet_lt measurable_const measurable_fst.fst).inter
    (measurableSet_le measurable_fst.fst measurable_const)).nullMeasurableSet

theorem upTo_congr (h : H =ᵐ[(base d).prod P] J) (t : ℝ≥0) :
    upTo t H =ᵐ[(base d).prod P] upTo t J := by
  filter_upwards [h] with z hz
  simp [upTo,indicator,hz]

def timeProjection (d : ℕ) (P : Measure Ω) (t : ℝ≥0) : WhiteL2 d P →L[ℝ] WhiteL2 d P := by
  let F (v : WhiteL2 d P) := (upTo_mem (Lp.memLp v) t).toLp _
  have hF (v : WhiteL2 d P) : ⇑(F v) =ᵐ[(base d).prod P] upTo t v :=
    (upTo_mem (Lp.memLp v) t).coeFn_toLp
  let G : WhiteL2 d P →ₗ[ℝ] WhiteL2 d P :=
    { toFun := F
      map_add' := by
        intro x y
        apply Lp.ext
        refine ((hF _).trans (upTo_congr (Lp.coeFn_add x y) t)).trans
          (EventuallyEq.trans ?_ (((hF x).add (hF y)).symm.trans (Lp.coeFn_add _ _).symm))
        filter_upwards with z
        simp only [upTo,indicator,Pi.add_apply]
        split <;> simp
      map_smul' := by
        intro c x
        apply Lp.ext
        refine ((hF _).trans (upTo_congr (Lp.coeFn_smul c x) t)).trans
          (EventuallyEq.trans ?_ (((hF x).const_smul c).symm.trans (Lp.coeFn_smul _ _).symm))
        filter_upwards with z
        simp only [upTo,indicator,Pi.smul_apply]
        split <;> simp }
  refine G.mkContinuous 1 fun x => ?_
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hF x] with z hz
  change ‖F x z‖ ≤ _
  rw [hz]
  exact norm_indicator_le_norm_self _ _

theorem timeProjection_ae (v : WhiteL2 d P) (t : ℝ≥0) :
    ⇑(timeProjection d P t v) =ᵐ[(base d).prod P] upTo t v :=
  (upTo_mem (Lp.memLp v) t).coeFn_toLp

omit [MeasurableSpace Ω] in
theorem upTo_weight (H Z : LevyIntegration.Field d Ω) (t : ℝ≥0) :
    upTo t H * Z = upTo t (H*Z) := by
  ext z
  simp only [Pi.mul_apply,upTo,indicator]
  split <;> simp

theorem Plus.time (a : Plus P (spaceVolume d) κ H) (t : ℝ≥0) :
    Plus P (spaceVolume d) κ (upTo t H) := by
  have he : upTo t H = H * upTo t 1 := by
    ext z
    simp only [Pi.mul_apply,upTo,indicator,Pi.one_apply]
    split <;> simp
  rw [he]
  apply a.mul_bounded _ ENNReal.one_ne_top
  · intro z
    simp only [upTo,indicator,Pi.one_apply]
    split <;> simp
  · exact measurable_one.indicator ((measurableSet_lt measurable_const measurable_fst.fst).inter
      (measurableSet_le measurable_fst.fst measurable_const))

theorem Plus.restrict_weight (a : Plus P (spaceVolume d) κ (H*Z)) (t : ℝ≥0) :
    Plus P (spaceVolume d) κ (upTo t H * Z) := by
  rw [upTo_weight]
  exact a.time t

theorem Plus.time_vec (a : Plus P (spaceVolume d) κ H) (t : ℝ≥0) :
    timeProjection d P t a.vec = (a.time t).vec := by
  apply Lp.ext
  refine ((timeProjection_ae a.vec t).trans (upTo_congr a.memLp.coeFn_toLp t)).trans ?_
  refine EventuallyEq.trans ?_ (a.time t).memLp.coeFn_toLp.symm
  exact EventuallyEq.of_eq (color_upTo κ H t).symm

theorem CellDomain.time_mem (b : CellDomain ξ κ Z) (t : ℝ≥0) {v : WhiteL2 d P}
    (hv : v ∈ b.completion) : timeProjection d P t v ∈ b.completion := by
  refine span_map (timeProjection d P t) (Submodule.isClosed_topologicalClosure _) ?_ hv
  intro i
  have ha : Plus P (spaceVolume d) κ (i.val.indicator (fun _ => 1) * Z) := by
    have e : i.val.indicator (fun _ => (1:ℝ)) * Z = i.val.indicator Z := by
      ext z
      by_cases h : z ∈ i.val <;> simp [h]
    rw [e]
    exact b _ i.property
  have hd := b.density ((cells_pred i.property).upTo t) (ha.restrict_weight t)
  suffices he : timeProjection d P t (b.generator i) = (ha.restrict_weight t).vec by rwa [he]
  rw [generator,Plus.time_vec]
  apply Lp.ext
  refine (((b _ i.property).time t).memLp.coeFn_toLp).trans ?_
  refine EventuallyEq.trans ?_ (ha.restrict_weight t).memLp.coeFn_toLp.symm
  apply EventuallyEq.of_eq
  rw [upTo_weight]
  congr 2
  ext z
  by_cases h : z ∈ i.val <;> simp [h]

def CellDomain.toTime (b : CellDomain ξ κ Z) (t : ℝ≥0) : b.completion →L[ℝ] b.completion :=
  ((timeProjection d P t).comp b.completion.subtypeL).codRestrict _
    (fun v => b.time_mem t v.property)

end BJ2026
