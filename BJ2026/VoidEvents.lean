module

public import BJ2026.VoidExpansion

/-!
# The sigma-algebra of empty regions

For a deterministic region L the void events on finite-intensity
subsets form a pi-system. All its L² random variables are approximated
by products supported in L, using the expansions on those events.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
open MeasurableSpace

variable {d : ℕ} {Ω : Type*} {m' : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {L : Set (Mark d)}

def voidEvents (ξ : Noise d P) (L : Set (Mark d)) :=
  {A | ∃ D : MarkCell ξ, D.region ⊆ L ∧ A = D.emptyEvent}

abbrev voidSigma (ξ : Noise d P) (L : Set (Mark d)) := generateFrom (voidEvents ξ L)

theorem void_le (ξ : Noise d P) (L : Set (Mark d)) : voidSigma ξ L ≤ m := by
  apply generateFrom_le
  rintro _ ⟨D,_,rfl⟩
  exact D.empty_meas

theorem void_univ (ξ : Noise d P) (L : Set (Mark d)) : univ ∈ voidEvents ξ L := by
  refine ⟨⟨0,∅,MeasurableSet.empty,by simp,by simp⟩,empty_subset _,?_⟩
  ext; simp [MarkCell.emptyEvent]

theorem void_pi (ξ : Noise d P) (L : Set (Mark d)) : IsPiSystem (voidEvents ξ L) := by
  rintro _ ⟨D,hd,rfl⟩ _ ⟨E,he,rfl⟩ _
  let F : MarkCell ξ := {
    start := 0
    region := D.region ∪ E.region
    meas := D.meas.union E.meas
    finite := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨D.finite,E.finite⟩)
      (measure_union_le _ _)
    future := fun a ha => ha.elim (D.positive a) (E.positive a) }
  refine ⟨F,union_subset hd he,?_⟩
  ext ω
  simp only [MarkCell.emptyEvent,mem_inter_iff,mem_ofPred_eq,F]
  exact ⟨fun h => measure_union_null h.1 h.2,fun h =>
    ⟨measure_mono_null subset_union_left h,measure_mono_null subset_union_right h⟩⟩

theorem void_density {ι : Type*} {u : ι → Lp ℝ 2 P}
    (hm : m' ≤ m) (hd : m' ≤ eventuallyMeasurableSpace (voidSigma ξ L) (ae P))
    (hv : ∀ D : MarkCell ξ, D.region ⊆ L → D.voidVector ∈ closedSpan u)
    {X : Lp ℝ 2 P} (hx : AEStronglyMeasurable[m'] X P) : X ∈ closedSpan u := by
  let _ := ξ.isProbability
  refine closedSpan_test fun Y hy => l2_orthogonal_of_integrals hm (fun A ha _ => ?_) hx
  obtain ⟨B,hb,he⟩ := hd A ha
  have H : ∀ E ∈ voidEvents ξ L, (∫ ω in E, Y ω ∂P) = 0 := by
    rintro _ ⟨D,hD,rfl⟩
    rw [← L2.inner_indicatorConstLp_one D.empty_meas D.empty_finite]
    exact inner_zero_span hy (hv D hD)
  rw [setIntegral_congr_set he]
  exact setIntegral_zero_generated (void_le ξ L) rfl (void_pi ξ L)
    ((Lp.memLp Y).integrable (by norm_num)) (by simpa using H univ (void_univ ξ L)) H _ hb

def pastRegion (d : ℕ) (t : ℝ≥0) := {a : Mark d | stamp a ≤ (t:ℝ)}

theorem void_past_dense (h : ∀ t, ξ.F t ≤
    eventuallyMeasurableSpace (voidSigma ξ (pastRegion d t)) (ae P)) :
    HasPastExpansion ξ := by
  intro t A ha hf
  refine void_density (ξ.F.le t) (h t) (fun D hD => D.void_past hD) ?_
  exact (stronglyMeasurable_const.indicator ha).aestronglyMeasurable.congr
    indicatorConstLp_coeFn.symm

end BJ2026
