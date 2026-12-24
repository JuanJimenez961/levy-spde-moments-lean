module

public import BJ2026.Marked
public import BJ2026.Grid

/-!
# Past-event identities for finite windows

Run the integrand to t on A and to s on its complement. Since A is
known at s this field remains predictable. Subtract the global shifted
isometries of the two stopped integrands to obtain the identity on A.
-/

@[expose] public section
open Classical MeasureTheory Set Filter LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {R : MarkField d Ω} {D : Set (Mark d)} {K : ℝ}

def slab (d : ℕ) (s t : ℝ≥0) : Set (Mark d) :=
  {a | (s:ℝ) < a.1.1 ∧ a.1.1 ≤ (t:ℝ)}

theorem slab_meas (d : ℕ) (s t : ℝ≥0) : MeasurableSet (slab d s t) :=
  (measurableSet_lt measurable_const measurable_fst.fst).inter
    (measurableSet_le measurable_fst.fst measurable_const)

def atTime (R : MarkField d Ω) (t : ℝ≥0) : MarkField d Ω :=
  fun ω => (slab d 0 t).indicator (R ω)

def switched (R : MarkField d Ω) (s t : ℝ≥0) (A : Set Ω) : MarkField d Ω :=
  fun ω => ({a | a ∈ slab d 0 s ∨ (a ∈ slab d s t ∧ ω ∈ A)} : Set (Mark d)).indicator (R ω)

omit m in
theorem switched_eq {s t : ℝ≥0} (hst : s ≤ t) (A : Set Ω) (ω : Ω) :
    switched R s t A ω = A.piecewise (atTime R t) (atTime R s) ω := by
  classical
  have he : (s:ℝ) ≤ (t:ℝ) := hst
  have hs := s.coe_nonneg
  by_cases h : ω ∈ A
  · rw [piecewise_eq_of_mem _ _ _ h]
    unfold switched atTime
    congr 1
    ext a
    simp only [slab,mem_ofPred,h,and_true,NNReal.coe_zero]
    constructor
    · rintro (p | p) <;> constructor <;> linarith [p.1,p.2]
    · intro p
      rcases le_or_gt a.1.1 (s:ℝ) with h'|h'
      · exact .inl ⟨p.1,h'⟩
      · exact .inr ⟨h',p.2⟩
  · simp [switched,atTime,piecewise,h]

namespace BoundedMark
variable (h : BoundedMark ξ R D K)
include h

theorem restrict (W : Set (Mark d)) (hw : MeasurableSet W) :
    BoundedMark ξ (fun ω => W.indicator (R ω)) D K := by
  refine ⟨pred_restrict h.pred hw,h.meas,h.finite,h.pos,?_,?_⟩
  · intro ω a
    by_cases ha : a ∈ W
    · rw [indicator_of_mem ha]; exact h.bound _ _
    · simp [ha,h.pos]
  · intro ω a ha
    exact indicator_apply_eq_zero.mpr fun _ => h.support ω a ha

theorem cut (t : ℝ≥0) : BoundedMark ξ (atTime R t) D K :=
  h.restrict _ (slab_meas _ _ _)

theorem switch {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (ha : MeasurableSet[ξ.F s] A) :
    BoundedMark ξ (switched R s t A) D K := by
  refine ⟨⟨?_,?_⟩,h.meas,h.finite,h.pos,?_,?_⟩
  · exact h.pred.measurable.indicator (((slab_meas d 0 s).preimage measurable_snd).union
      (((slab_meas d s t).preimage measurable_snd).inter ((ξ.F.le s _ ha).preimage measurable_fst)))
  · have h0 : MeasurableSet[ξ.F.predictable] {z : ℝ≥0 × Ω | 0 < z.1 ∧ z.1 ≤ s} := by
      convert measurableSet_predictable_Ioc_prod (𝓕 := ξ.F) 0 s MeasurableSet.univ using 1
      ext z; simp
    exact h.pred.predictable.indicator
      ((h0.preimage
        (measurable_fst.comp measurable_fst)).union
        ((measurableSet_predictable_Ioc_prod (𝓕 := ξ.F) s t ha).preimage
          (measurable_fst.comp measurable_fst)))
  · intro ω a
    rw [switched_eq hst]
    by_cases hω : ω ∈ A
    · rw [piecewise_eq_of_mem _ _ _ hω]; exact (h.cut t).bound _ _
    · rw [piecewise_eq_of_notMem _ _ _ hω]; exact (h.cut s).bound _ _
  · intro ω a hab
    exact indicator_apply_eq_zero.mpr fun _ => h.support ω a hab

theorem adapted_cut (t : ℝ≥0) :
    Measurable[ξ.F t] (ξ.centered (atTime R t)) ∧
      Measurable[ξ.F t] (clock ξ (atTime R t)) := by
  apply (h.cut t).adapted
  intro ω a ha
  exact indicator_of_notMem (by simpa [slab] using ha) _

theorem clock_mono (ω : Ω) : Monotone (fun t => clock ξ (atTime R t) ω) := by
  intro s t hst
  apply integral_mono ((h.cut s).path_square _) ((h.cut t).path_square _)
  intro a
  dsimp only [atTime]
  by_cases ha : a ∈ slab d 0 s
  · have ht : a ∈ slab d 0 t := ⟨ha.1,ha.2.trans (show (s:ℝ) ≤ t from hst)⟩
    rw [indicator_of_mem ha,indicator_of_mem ht]
  · rw [indicator_of_notMem ha,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact sq_nonneg _

theorem square_event {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω}
    (ha : MeasurableSet[ξ.F s] A) (x : ℝ) :
    (∫ ω in A, ((ξ.centered (atTime R t) ω - x)^2 - clock ξ (atTime R t) ω) -
        ((ξ.centered (atTime R s) ω - x)^2 - clock ξ (atTime R s) ω) ∂P) = 0 := by
  let F (B : MarkField d Ω) (ω : Ω) := (ξ.centered B ω - x)^2 - clock ξ B ω
  have e : A.indicator (F (atTime R t) - F (atTime R s)) =
      F (switched R s t A) - F (atTime R s) := by
    funext ω
    by_cases hω : ω ∈ A <;>
      simp [F,centered,clock,switched_eq hst,hω]
  change (∫ ω in A, (F (atTime R t) - F (atTime R s)) ω ∂P) = 0
  rw [← integral_indicator (ξ.F.le s A ha),e]
  have hw := (h.switch hst ha).shifted x
  have hu := (h.cut s).shifted x
  exact (integral_sub hw.1 hu.1).trans (by rw [hw.2,hu.2,sub_self])

theorem squareLaw (τ : ℕ → ℝ≥0) (hm : Monotone τ) (h0 : τ 0 = 0) :
    Grid.SquareLaw P (fun j => ξ.F (τ j)) (fun j => ξ.centered (atTime R (τ j)))
      (fun j => clock ξ (atTime R (τ j))) := by
  refine ⟨fun _ _ e => ξ.F.mono (hm e),fun _ => ξ.F.le _,fun j => (h.adapted_cut _).1,
    fun j => (h.adapted_cut _).2,?_,fun _ _ => clock_nonneg _ _ _,
    fun ω => (h.clock_mono ω).comp hm,?_,?_⟩
  · filter_upwards with ω
    have he : slab d 0 0 = ∅ := by
      exact eq_empty_of_forall_notMem fun a ha => ha.1.not_ge ha.2
    simp [h0,atTime,he,centered]
  · intro x i
    exact ((h.cut _).shifted x).1.sub ((h.cut _).shifted x).1
  · intro x i A ha
    exact h.square_event (hm (Nat.le_succ i)) ha x

end BoundedMark
end BJ2026
