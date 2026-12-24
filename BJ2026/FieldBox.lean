module

public import BJ2026.PartialSym

/-!
# Elementary marked chaos

For a rectangle B of random arguments and a set A for the free mark,
the random field is the product of the compensated counts on B times
the indicator of A. There is no time restriction relating B and A.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {n m : ℕ}

structure FieldBox (ξ : Noise d P) (n : ℕ) where
  box : TimeBox ξ n
  free : MarkCell ξ

namespace FieldBox
variable (A B : FieldBox ξ n)

def side : Fin (n+1) → MarkCell ξ :=
  Fin.snoc (α := fun _ => MarkCell ξ) A.box.cell A.free

@[simp] theorem side_last : A.side (Fin.last n) = A.free := by simp [side]
@[simp] theorem side_cast (i : Fin n) : A.side i.castSucc = A.box.cell i := by simp [side]

def rect := univ.pi (fun i => (A.side i).region)

theorem rect_meas : MeasurableSet A.rect :=
  MeasurableSet.univ_pi fun i => (A.side i).meas

theorem rect_finite : tensorMeasure ξ.intensity (n+1) A.rect ≠ ∞ := by
  rw [rect,tensorMeasure,Measure.pi_pi]
  exact ENNReal.prod_ne_top fun i _ => (A.side i).finite

def ordered := indicatorConstLp 2 A.rect_meas A.rect_finite (1:ℝ)
def kernel := partialSym A.ordered
def value := tensorPair A.box.value A.free.vector

theorem support : PrefixOrdered stamp A.ordered := by
  have h : ⇑A.ordered =ᵐ[tensorMeasure ξ.intensity (n+1)] A.rect.indicator (fun _ => (1:ℝ)) :=
    indicatorConstLp_coeFn
  filter_upwards [h] with x hx he
  have hm : x ∈ A.rect := by
    by_contra hn
    exact he (hx.trans (indicator_of_notMem hn _))
  have H (i : Fin n) : x i.castSucc ∈ (A.box.cell i).region := by
    rw [← A.side_cast]
    exact hm _ (mem_univ _)
  intro i j hij
  exact (A.box.earlier i j hij _ (H i)).trans_lt ((A.box.cell j).future _ (H j))

theorem gram : ⟪A.value,B.value⟫ = factorialWeight n * ⟪A.kernel,B.kernel⟫ := by
  let _ := ξ.isProbability
  rw [value,value,inner_tensorPair,TimeBox.value,TimeBox.value,inner_toLp,
    TimeBox.counts_covariance,MarkCell.vector,MarkCell.vector,inner_indicator_pair,
    kernel,kernel,prefix_inner A.support B.support,ordered,ordered,inner_indicator_pair]
  have hi : A.rect ∩ B.rect = univ.pi
      (fun i => (A.side i).region ∩ (B.side i).region) := by
    ext x
    simp [rect,Set.mem_pi,forall_and]
  rw [hi,tensorMeasure,Measure.pi_pi,ENNReal.toReal_prod,Fin.prod_univ_castSucc (n := n)]
  simp only [side_cast,side_last]

theorem orthogonal (C : FieldBox ξ m) (hne : n ≠ m) : ⟪A.value,C.value⟫ = 0 := by
  let _ := ξ.isProbability
  rw [value,value,inner_tensorPair,TimeBox.value_orthogonal _ _ hne,zero_mul]

def cut (D : Fin (n+1) → Set (Mark d)) (hm : ∀ i, MeasurableSet (D i)) : FieldBox ξ n where
  box := A.box.cut (D ∘ Fin.castSucc) (fun _ => hm _)
  free := {
    start := A.free.start
    region := D (Fin.last n) ∩ A.free.region
    meas := (hm _).inter A.free.meas
    finite := ne_top_of_le_ne_top A.free.finite (measure_mono inter_subset_right)
    future := fun a ha => A.free.future a ha.2 }

theorem cut_rect (D : Fin (n+1) → Set (Mark d)) (hm : ∀ i, MeasurableSet (D i)) :
    (A.cut D hm).rect = univ.pi D ∩ A.rect := by
  unfold rect
  rw [← pi_inter_distrib]
  congr 1
  funext i
  cases i using Fin.lastCases <;> simp [cut,TimeBox.cut]

theorem orthogonal_zero_on_box {f : Tensor ξ.intensity (n+1)}
    (h : ∀ B : FieldBox ξ n, ⟪B.ordered,f⟫ = 0) :
    f =ᵐ[(tensorMeasure ξ.intensity (n+1)).restrict A.rect] (0 : (Fin (n+1) → Mark d) → ℝ) := by
  have H (B : FieldBox ξ n) : (∫ x in B.rect, f x ∂tensorMeasure ξ.intensity (n+1)) = 0 := by
    rw [← L2.inner_indicatorConstLp_one B.rect_meas B.rect_finite]
    exact h B
  refine zero_on_test A.rect_finite generateFrom_pi.symm isPiSystem_pi (H A) ?_
  rintro _ ⟨D,hD,rfl⟩
  rw [← A.cut_rect D (fun i => hD i (mem_univ i))]
  exact H _

end FieldBox

end BJ2026
