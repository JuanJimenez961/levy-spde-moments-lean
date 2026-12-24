module

public import BJ2026.MarkCell
public import BJ2026.Ordered

/-!
# Time-ordered rectangles and products of compensated counts

The proof works with arbitrary Borel subsets of deterministic time
strips, so it also applies to intersections of rectangles.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {n m : ℕ} {t : ℝ≥0}

def stamp (a : Mark d) := a.1.1

structure TimeBox (ξ : Noise d P) (n : ℕ) where
  cell : Fin n → MarkCell ξ
  earlier : ∀ i j, i < j → ∀ a ∈ (cell i).region, stamp a ≤ ((cell j).start:ℝ)

namespace TimeBox

def Before (A : TimeBox ξ n) (t : ℝ≥0) :=
  ∀ i, ∀ a ∈ (A.cell i).region, stamp a ≤ (t:ℝ)

def emptyBox (ξ : Noise d P) : TimeBox ξ 0 := ⟨Fin.elim0,fun i => Fin.elim0 i⟩

def snoc (A : TimeBox ξ n) (B : MarkCell ξ) (h : A.Before B.start) : TimeBox ξ (n+1) where
  cell := Fin.snoc (α := fun _ => MarkCell ξ) A.cell B
  earlier := by
    intro i j
    cases i using Fin.lastCases with
    | last => exact fun hij => (Fin.le_last _ |>.not_gt hij).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last => simpa only [Fin.snoc_castSucc,Fin.snoc_last] using fun _ : i.castSucc < Fin.last n => h i
      | cast j =>
        simp only [Fin.snoc_castSucc,Fin.castSucc_lt_castSucc_iff]
        exact A.earlier i j

def init (A : TimeBox ξ (n+1)) : TimeBox ξ n where
  cell i := A.cell i.castSucc
  earlier i j h := A.earlier i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr h)

def last (A : TimeBox ξ (n+1)) := A.cell (Fin.last n)

theorem init_before (A : TimeBox ξ (n+1)) : A.init.Before A.last.start :=
  fun i => A.earlier _ _ (Fin.castSucc_lt_last i)

def counts (A : TimeBox ξ n) (ω : Ω) := ∏ i, (A.cell i).count ω

theorem counts_meas (A : TimeBox ξ n) : Measurable A.counts :=
  Finset.measurable_prod _ fun i _ => (A.cell i).count_meas

theorem counts_past {A : TimeBox ξ n} (ht : A.Before t) :
    Measurable[ξ.F t] A.counts :=
  Finset.measurable_prod _ fun i _ => (A.cell i).count_adapted (ht i)

theorem counts_last (A : TimeBox ξ (n+1)) :
    A.counts = (fun ω => A.init.counts ω * A.last.count ω) :=
  funext fun _ => Fin.prod_univ_castSucc _

theorem counts_snoc (A : TimeBox ξ n) (B : MarkCell ξ) (h : A.Before B.start) :
    (A.snoc B h).counts = fun ω => A.counts ω * B.count ω := by
  funext ω
  simp [counts,Fin.prod_univ_castSucc,snoc]

theorem counts_mem (A : TimeBox ξ n) : MemLp A.counts 2 P := by
  let _ := ξ.isProbability
  induction n with
  | zero =>
    rw [show A.counts = fun _ => 1 by funext; simp [counts]]
    exact memLp_const 1
  | succ n ih =>
    rw [counts_last]
    exact A.last.product_mem (counts_past A.init_before) (ih A.init)

def value (A : TimeBox ξ n) := A.counts_mem.toLp A.counts

theorem counts_mean (A : TimeBox ξ (n+1)) :
    (∫ ω, A.counts ω ∂P) = 0 := by
  rw [counts_last]
  exact A.last.product_mean (counts_past A.init_before) A.init.counts_mem

theorem counts_cross (A : TimeBox ξ (n+1)) (B : TimeBox ξ (m+1)) :
    (∫ ω, A.counts ω * B.counts ω ∂P) =
      (∫ ω, A.init.counts ω * B.init.counts ω ∂P) *
        (ξ.intensity (A.last.region ∩ B.last.region)).toReal := by
  rw [A.counts_last,B.counts_last]
  exact A.last.product_covariance B.last (counts_past A.init_before) A.init.counts_mem
    (counts_past B.init_before) B.init.counts_mem

theorem counts_orthogonal (A : TimeBox ξ n) (B : TimeBox ξ m) (hne : n ≠ m) :
    (∫ ω, A.counts ω * B.counts ω ∂P) = 0 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => contradiction
    | succ m => simpa only [show A.counts = fun _ => 1 by funext; simp [counts],one_mul] using B.counts_mean
  | succ n ih =>
    cases m with
    | zero =>
      rw [show B.counts = fun _ => 1 by funext; simp [counts]]
      simpa using A.counts_mean
    | succ m => rw [counts_cross,ih A.init B.init (by omega),zero_mul]

theorem counts_covariance (A B : TimeBox ξ n) :
    (∫ ω, A.counts ω * B.counts ω ∂P) =
      ∏ i, (ξ.intensity ((A.cell i).region ∩ (B.cell i).region)).toReal := by
  let _ := ξ.isProbability
  induction n with
  | zero => simp [counts]
  | succ n ih =>
    rw [counts_cross,ih A.init B.init,Fin.prod_univ_castSucc (n := n)]
    rfl

theorem value_orthogonal (A : TimeBox ξ n) (B : TimeBox ξ m) (hne : n ≠ m) :
    ⟪A.value,B.value⟫ = 0 := by
  rw [value,value,inner_toLp,A.counts_orthogonal B hne]

end TimeBox

end BJ2026
