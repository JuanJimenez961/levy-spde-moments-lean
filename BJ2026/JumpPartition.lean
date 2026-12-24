module

public import BJ2026.JumpMarks

/-!
# Truncated increments on an observed time interval
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {f g : Space d → ℝ} {X Y : ℝ≥0 → Ω → ℝ} {s t u v : ℝ≥0} {r : ℝ}
  {D E : NoiseSet d} {N : Measure (Mark d)} {U V : Set ℝ} {k n T j : ℕ}
  {x : ℝ≥0 → ℝ} {ε δ c : ℝ} {L : NoiseSet d → ℝ≥0 → Ω → ℝ}

def clippedTime (t : ℝ≥0) (n j : ℕ) := min t (time n j)

theorem clipped_mono (t : ℝ≥0) (n : ℕ) : Monotone (clippedTime t n) :=
  fun _ _ h => min_le_min le_rfl (time_mono n h)

theorem clipped_step (t : ℝ≥0) (n j : ℕ) :
    |(clippedTime t n (j+1):ℝ) - clippedTime t n j| ≤ mesh n := by
  rw [abs_of_nonneg (sub_nonneg.mpr (show (clippedTime t n j:ℝ) ≤ clippedTime t n (j+1)
    from clipped_mono t n (Nat.le_succ _)))]
  have hm := mesh_pos n
  have ht := time_step n j
  simp only [clippedTime,NNReal.coe_min]
  rcases le_total (t:ℝ) (time n j) with h|h
  · rw [min_eq_left h,min_eq_left (show (t:ℝ) ≤ time n (j+1) by linarith)]
    linarith
  rw [min_eq_right h]
  linarith [min_le_right (t:ℝ) (time n (j+1):ℝ)]

def NoiseSet.markSlab (D : NoiseSet d) (t : ℝ≥0) (U : Set ℝ) : Set (Mark d) :=
  D.slab t ×ˢ U

theorem NoiseSet.markSlab_meas (D : NoiseSet d) (t : ℝ≥0) (hu : MeasurableSet U) :
    MeasurableSet (D.markSlab t U) := (D.slab_meas _).prod hu

theorem NoiseSet.markSlab_sub (D : NoiseSet d) (ξ : Noise d P) (ht : t ≤ (T:ℝ≥0))
    (hu : U ⊆ activeMarks id k) : D.markSlab t U ⊆ (D.jumpBox ξ T k).all :=
  fun _ ha => ⟨⟨⟨ha.1.1.1,ha.1.1.2.trans (show (t:ℝ) ≤ T by exact_mod_cast ht)⟩,
    ha.1.2⟩,hu ha.2⟩

def Box.clippedCell (B : Box ξ) (t : ℝ≥0) (n j : ℕ) :=
  B.cell (clippedTime t n j) (clippedTime t n (j+1))

theorem Box.clipped_eq (B : Box ξ) (t : ℝ≥0) (n j : ℕ) :
    B.clippedCell t n j = pastRegion d t ∩ B.bin n j := by
  ext z
  have hm : (time n j:ℝ) ≤ time n (j+1) := time_mono n (Nat.le_succ j)
  simp only [clippedCell,cell,clippedTime,NNReal.coe_min,bin,pastRegion,stamp,mem_inter_iff,
    mem_prod,mem_ofPred_eq,mem_Ioc,min_lt_iff]
  grind

theorem NoiseSet.markSlab_inter (D : NoiseSet d) (ξ : Noise d P) (T k : ℕ)
    (t : ℝ≥0) (U : Set ℝ) (n j : ℕ) :
    D.markSlab t U ∩ (D.jumpBox ξ T k).bin n j =
      Prod.snd ⁻¹' U ∩ (D.jumpBox ξ T k).clippedCell t n j := by
  rw [Box.clipped_eq]
  ext z
  have h := (time n j).coe_nonneg
  simp only [markSlab,slab,Box.bin,Box.cell,jumpBox,pastRegion,stamp,mem_inter_iff,mem_prod,
    mem_ofPred_eq,mem_Ioc,mem_preimage]
  grind

def sampleDelta (x : ℝ≥0 → ℝ) (t : ℝ≥0) (n j : ℕ) :=
  x (clippedTime t n (j+1)) - x (clippedTime t n j)

theorem JumpHistory.partition (h : JumpHistory ξ D T N x)
    (ht : t ≤ (T:ℝ≥0)) (hu : U ⊆ activeMarks id k) (hm : MeasurableSet U)
    (hc : ∀ j < (D.jumpBox ξ T k).size n, N ((D.jumpBox ξ T k).bin n j) ≤ 1) :
    N (D.markSlab t U) = ∑ j ∈ Finset.range (T * 2^n),
      markHit U (sampleDelta ((D.jumpBox ξ T k).jumpSum N) t n j) := by
  let B := D.jumpBox ξ T k
  have hz : (0:ℝ) ∉ U := by
    intro he
    have hh : 1 / ((k:ℝ) + 1) < |(0:ℝ)| := hu he
    simp at hh
    exact (show 0 ≤ (k:ℝ)+1 by positivity).not_gt hh
  have e := B.sum_bin N (D.markSlab t U) n
  rw [inter_eq_self_of_subset_left (D.markSlab_sub ξ ht hu)] at e
  rw [← e]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : N (B.clippedCell t n j) ≤ 1 := by
    rw [B.clipped_eq]
    exact (measure_mono inter_subset_right).trans (hc j (Finset.mem_range.mp hj))
  rw [D.markSlab_inter,count_single_mark h.gap hle hm hz,sampleDelta,
    Box.jumpSum_sub _ (h.finite k) (clipped_mono t n (Nat.le_succ j))
      ((min_le_left t _).trans ht)]
  rfl

end BJ2026
