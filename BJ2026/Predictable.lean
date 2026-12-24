module

public import LevyIntegration.Noise

/-!
# Predictability on space-time

The coordinates are ((time, sample), space). The generator with a past
event is the level set of an elementary field with indicator coefficient.
The last theorem treats the restriction to strictly positive time.
-/

@[expose] public section
open MeasureTheory MeasurableSpace Set LevyIntegration
open scoped NNReal
noncomputable section
namespace BJ2026

variable {Ω : Type*} {m : MeasurableSpace Ω} (F : Filtration ℝ≥0 m)

def pastIntervals : Set (Set (ℝ≥0 × Ω)) :=
  {B | ∃ a b : ℝ≥0, ∃ A, MeasurableSet[F a] A ∧ B = Ioc a b ×ˢ A}

def pastCells : Set (Set (ℝ≥0 × Ω)) :=
  {B | ∃ A, MeasurableSet[F 0] A ∧ B = {(0 : ℝ≥0)} ×ˢ A} ∪ pastIntervals F

def boundedBorel (d : ℕ) : Set (Set (Space d)) :=
  {D | MeasurableSet D ∧ Bornology.IsBounded D}

theorem pastCells_generate : generateFrom (pastCells F) = F.predictable := by
  apply le_antisymm
  · refine generateFrom_le ?_
    rintro _ (⟨A,hA,rfl⟩ | ⟨a,b,A,hA,rfl⟩)
    · exact measurableSet_predictable_singleton_bot_prod (𝓕 := F) hA
    · exact measurableSet_predictable_Ioc_prod (𝓕 := F) a b hA
  · refine generateFrom_le ?_
    rintro _ (⟨A,hA,rfl⟩ | ⟨a,A,hA,rfl⟩)
    · exact measurableSet_generateFrom (.inl ⟨A,hA,rfl⟩)
    · have he : Ioi a ×ˢ A = ⋃ n : ℕ, Ioc a (n : ℝ≥0) ×ˢ A := by
        ext x
        simp only [mem_prod, mem_Ioi, mem_iUnion, mem_Ioc]
        exact ⟨fun h => ⟨_, ⟨h.1, (exists_nat_ge x.1).choose_spec⟩, h.2⟩,
          fun ⟨_,h,h'⟩ => ⟨h.1,h'⟩⟩
      rw [he]
      exact MeasurableSet.iUnion fun n =>
        measurableSet_generateFrom (.inr ⟨a,n,A,hA,rfl⟩)

theorem pastCells_span : IsCountablySpanning (pastCells F) := by
  refine ⟨fun n => if n = 0 then {(0 : ℝ≥0)} ×ˢ (univ : Set Ω)
    else Ioc 0 (n : ℝ≥0) ×ˢ univ, ?_, ?_⟩
  · intro n
    dsimp only
    split
    · exact .inl ⟨_, MeasurableSet.univ, rfl⟩
    · exact .inr ⟨0,n,_,MeasurableSet.univ,rfl⟩
  · refine eq_univ_of_forall fun x => mem_iUnion.mpr ?_
    by_cases hx : x.1 = 0
    · exact ⟨0, by simp [hx]⟩
    · obtain ⟨n,hn⟩ := exists_nat_gt x.1
      have hp : 0 < x.1 := pos_iff_ne_zero.mpr hx
      have h : n ≠ 0 := by rintro rfl; simp at hn
      exact ⟨n, by simp [h,hp,hn.le]⟩

theorem boundedBorel_span (d : ℕ) : IsCountablySpanning (boundedBorel d) :=
  ⟨fun n => Metric.closedBall 0 n, fun _ =>
    ⟨measurableSet_closedBall, Metric.isBounded_closedBall⟩, Metric.iUnion_closedBall_nat 0⟩

theorem boundedBorel_generate (d : ℕ) :
    generateFrom (boundedBorel d) = borel (Space d) := by
  rw [← BorelSpace.measurable_eq]
  refine le_antisymm (generateFrom_le fun _ h => h.1) ?_
  intro D hD
  obtain ⟨s, hs, hu⟩ := boundedBorel_span d
  rw [show D = ⋃ n, D ∩ s n by rw [← inter_iUnion, hu, inter_univ]]
  exact MeasurableSet.iUnion fun n => measurableSet_generateFrom
    ⟨hD.inter (hs n).1, (hs n).2.subset inter_subset_right⟩

/-- Lemma A.2, with the initial time slice and bounded spatial cells. -/
theorem predictableProd (d : ℕ) :
    generateFrom (image2 (· ×ˢ ·) (pastCells F) (boundedBorel d)) =
      F.predictable.prod (borel (Space d)) := by
  rw [← generateFrom_prod_eq (pastCells_span F) (boundedBorel_span d),
    pastCells_generate, boundedBorel_generate]
  rfl

/-- Restriction along any parametrization supported on positive times. -/
theorem predictableProdPositive {d : ℕ} {α : Type*}
    (ι : α → (ℝ≥0 × Ω) × Space d) (hι : ∀ z, 0 < (ι z).1.1) :
    (F.predictable.prod (borel (Space d))).comap ι =
      (generateFrom (image2 (· ×ˢ ·) (pastIntervals F) (boundedBorel d))).comap ι := by
  rw [← predictableProd, comap_generateFrom, comap_generateFrom]
  apply le_antisymm
  · refine generateFrom_le ?_
    rintro _ ⟨_, ⟨A,hA,D,hD,rfl⟩, rfl⟩
    rcases hA with ⟨A,hA,rfl⟩ | hA
    · have he : ι ⁻¹' (({(0 : ℝ≥0)} ×ˢ A) ×ˢ D) = ∅ := by
        exact eq_empty_of_forall_notMem fun z hz => (hι z).ne' hz.1.1
      rw [he]
      exact @MeasurableSet.empty _ (generateFrom _)
    · exact measurableSet_generateFrom ⟨_, ⟨_,hA,_,hD,rfl⟩, rfl⟩
  · refine generateFrom_le ?_
    rintro _ ⟨_, ⟨A,hA,D,hD,rfl⟩, rfl⟩
    exact measurableSet_generateFrom ⟨_, ⟨A,.inr hA,D,hD,rfl⟩, rfl⟩

end BJ2026
