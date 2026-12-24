module

public import BJ2026.BoxKernel
public import BJ2026.Gram

/-!
# Testing L² on products of disjoint time strips

Inside a fixed ordered box the intersections with arbitrary Borel
rectangles are again ordered boxes. A monotone class argument therefore
identifies the function almost everywhere in that entire box.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {f : α → ℝ} {C : Set (Set α)}

theorem setIntegral_zero_generated {m' : MeasurableSpace α} (hm : m' ≤ m)
    (hgen : m' = MeasurableSpace.generateFrom C) (hp : IsPiSystem C)
    (hi : Integrable f μ) (h₀ : (∫ x, f x ∂μ) = 0)
    (ht : ∀ A ∈ C, (∫ x in A, f x ∂μ) = 0) (A : Set α) (ha : MeasurableSet[m'] A) :
    (∫ x in A, f x ∂μ) = 0 := by
  induction A,ha using MeasurableSpace.induction_on_inter hgen hp with
  | empty => simp
  | basic A h => exact ht A h
  | compl A h ih => rw [setIntegral_compl (hm A h) hi,h₀,ih,sub_zero]
  | iUnion B hd hb ih =>
    rw [integral_iUnion (fun i => hm _ (hb i)) hd hi.integrableOn]
    simp_rw [ih]
    exact tsum_zero

theorem zero_on_test {g : Lp ℝ 2 μ} {W : Set α} (hw : μ W ≠ ∞)
    (hgen : m = MeasurableSpace.generateFrom C) (hp : IsPiSystem C)
    (h₀ : (∫ x in W, g x ∂μ) = 0)
    (ht : ∀ A ∈ C, (∫ x in A ∩ W, g x ∂μ) = 0) :
    g =ᵐ[μ.restrict W] (0 : α → ℝ) := by
  let _ : IsFiniteMeasure (μ.restrict W) := ⟨by simpa using lt_top_iff_ne_top.mpr hw⟩
  have hi := ((Lp.memLp g).restrict (s := W)).integrable (by norm_num)
  refine hi.ae_eq_zero_of_forall_setIntegral_eq_zero fun A hA _ =>
    setIntegral_zero_generated le_rfl hgen hp hi h₀ (fun B hB => ?_) A hA
  have hb : MeasurableSet B := hgen.symm ▸ MeasurableSpace.measurableSet_generateFrom hB
  rw [Measure.restrict_restrict hb]
  exact ht B hB

namespace TimeBox
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {n : ℕ} (A : TimeBox ξ n)

def cut (B : Fin n → Set (Mark d)) (hm : ∀ i, MeasurableSet (B i)) : TimeBox ξ n where
  cell i := {
    start := (A.cell i).start
    region := B i ∩ (A.cell i).region
    meas := (hm i).inter (A.cell i).meas
    finite := ne_top_of_le_ne_top (A.cell i).finite (measure_mono inter_subset_right)
    future := fun a ha => (A.cell i).future a ha.2 }
  earlier i j hij a ha := A.earlier i j hij a ha.2

theorem cut_rect (B : Fin n → Set (Mark d)) (hm : ∀ i, MeasurableSet (B i)) :
    (A.cut B hm).rect = univ.pi B ∩ A.rect := pi_inter_distrib

theorem orthogonal_zero_on_box {f : Tensor ξ.intensity n}
    (h : ∀ B : TimeBox ξ n, ⟪B.ordered,f⟫ = 0) :
    f =ᵐ[(tensorMeasure ξ.intensity n).restrict A.rect] (0 : (Fin n → Mark d) → ℝ) := by
  have H (B : TimeBox ξ n) : (∫ x in B.rect, f x ∂tensorMeasure ξ.intensity n) = 0 := by
    rw [← L2.inner_indicatorConstLp_one B.rect_meas B.rect_finite]
    exact h B
  refine zero_on_test A.rect_finite generateFrom_pi.symm isPiSystem_pi (H A) ?_
  rintro _ ⟨B,hB,rfl⟩
  rw [← A.cut_rect B (fun i => hB i (mem_univ i))]
  exact H _

end TimeBox

end BJ2026
