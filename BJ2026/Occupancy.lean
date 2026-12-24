module

public import BJ2026.VoidEvents
public import BJ2026.Dyadic

/-!
# Recovering counts from empty events on a finite window

Outside a null set some dyadic subdivision has no collision. The
supremum of the finite occupied-bin counts then equals the full count,
simultaneously for all the Borel subsets of that window.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open MeasurableSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {L A : Set (Mark d)}

namespace Box
variable (B : Box ξ)

theorem clear_ae : ∀ᵐ ω ∂P, ∃ n, ω ∉ B.collision n := by
  rw [ae_iff]
  apply le_zero_iff.mp
  refine ENNReal.le_of_forall_pos_le_add fun ε he _ => ?_
  obtain ⟨n,hn⟩ := (B.collision_small he).exists
  rw [zero_add]
  exact (measure_mono (show {ω | ¬ ∃ n, ω ∉ B.collision n} ⊆ B.collision n from
    fun _ h => by_contra fun he => h ⟨n,he⟩)).trans hn

theorem sum_bin (N : Measure (Mark d)) (A : Set (Mark d)) (n : ℕ) :
    ∑ j ∈ Finset.range (B.size n), N (A ∩ B.bin n j) = N (A ∩ B.all) := by
  have h (m : ℕ) :
      ∑ j ∈ Finset.range m, N (A ∩ B.bin n j) = N (A ∩ B.cell 0 (time n m)) := by
    induction m with
    | zero => simp [cell]
    | succ m ih =>
      rw [Finset.sum_range_succ,ih,bin,← B.diff_cell (time n m) (time n (m+1))]
      have e := measure_inter_add_sdiff (μ := N) (A ∩ B.cell 0 (time n (m+1)))
        (B.measurable 0 (time n m))
      rw [inter_assoc,inter_eq_self_of_subset_right (B.cell_mono (time_mono n (Nat.le_succ m))),
        inter_sdiff_assoc] at e
      exact e
  rw [h,size,time_end,all]

def occupied (A : Set (Mark d)) (n j : ℕ) (ω : Ω) : ℝ≥0∞ :=
  if ξ.N ω (A ∩ B.bin n j) = 0 then 0 else 1

def occupiedCount (A : Set (Mark d)) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n, ∑ j ∈ Finset.range (B.size n), B.occupied A n j ω

theorem count_eq_occupied (A : Set (Mark d)) :
    (fun ω => ξ.N ω (A ∩ B.all)) =ᵐ[P] B.occupiedCount A := by
  filter_upwards [ξ.ae_null_of_lt_one,B.clear_ae] with ω hgap hclear
  obtain ⟨k,hk⟩ := hclear
  have h (n j) : B.occupied A n j ω ≤ ξ.N ω (A ∩ B.bin n j) := by
    unfold occupied
    split
    · exact zero_le
    · next h => exact le_of_not_gt fun he => h (hgap _ he)
  apply le_antisymm
  · refine le_iSup_of_le k ?_
    rw [← B.sum_bin (ξ.N ω) A k]
    apply Finset.sum_le_sum
    intro j hj
    have hb : ξ.N ω (B.bin k j) ≤ 1 := le_of_not_gt fun e =>
      hk (mem_iUnion.mpr ⟨⟨j,Finset.mem_range.mp hj⟩,e⟩)
    unfold occupied
    split
    · next e => exact e.le
    · exact (measure_mono inter_subset_right).trans hb
  · exact iSup_le fun n => (Finset.sum_le_sum fun j _ => h n j).trans_eq (B.sum_bin _ _ n)

theorem occupied_meas (ha : MeasurableSet A) (hl : A ⊆ L) :
    Measurable[voidSigma ξ L] (B.occupiedCount A) := by
  refine Measurable.iSup fun n => Finset.measurable_sum _ fun j _ => ?_
  let D : MarkCell ξ := {
    start := time n j
    region := A ∩ B.bin n j
    meas := ha.inter (B.measurable _ _)
    finite := ne_top_of_le_ne_top (B.finite _ _) (measure_mono inter_subset_right)
    future := fun _ h => h.2.1.1.1 }
  have he : MeasurableSet[voidSigma ξ L] D.emptyEvent :=
    measurableSet_generateFrom ⟨D,inter_subset_left.trans hl,rfl⟩
  exact Measurable.ite he measurable_const measurable_const

end Box

end BJ2026
