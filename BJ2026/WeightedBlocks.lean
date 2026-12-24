module

public import BJ2026.WeightedMeasure

/-!
# Agreement with stochastic increments on predictable rectangles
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

variable {W : ColoredFamily d Ω}

omit [MeasurableSpace Ω] in
theorem NoiseSet.pastBlock_weight (D : NoiseSet d) (Z : LevyIntegration.Field d Ω)
    (s t : ℝ≥0) (A : Set Ω) :
    (D.pastBlock s t A).indicator Z =
      {z : ST d × Ω | (z.1.1,z.2) ∈ Ioc (s:ℝ) (t:ℝ) ×ˢ A}.indicator (D.weight Z) := by
  ext q
  have he := D.mem_pastBlock s t A q
  simp only [indicator,D.weight_apply,mem_ofPred_eq,mem_prod,mem_Ioc]
  split_ifs <;> grind

def CellDomain.block (b : CellDomain ξ κ Z) (D : NoiseSet d) (t : ℝ≥0)
    (ha : MeasurableSet[ξ.F s] A) : b.completion :=
  let i : ↥(cells ξ) := ⟨D.pastBlock s t A,D.pastBlock_mem _ ha⟩
  ⟨b.generator i,generator_mem b.generator i⟩

theorem CellDomain.integral_generator (b : CellDomain ξ κ Z) (hw : ξ.White)
    (hz : ξ.Predictable Z) (i : ↥(cells ξ)) :
    ξ.ColoredIntegral κ (i.val.indicator Z)
      (b.integral hw hz ⟨b.generator i,generator_mem b.generator i⟩) := by
  have hp := weighted_cell_predictable hz i.property
  have he : b.multiply hz ⟨b.generator i,generator_mem b.generator i⟩ =
      ((b _ i.property).colorDomain hp).toColorSpace :=
    Subtype.ext ((b _ i.property).vec_color hp)
  rw [integral,ContinuousLinearMap.comp_apply,he]
  exact hw.coloredL2_eq _

theorem IsWeighted.block_integral (hW : IsWeighted ξ κ Z W) (b : CellDomain ξ κ Z)
    (hw : ξ.White) (hz : ξ.Predictable Z) (D : NoiseSet d)
    (hst : s ≤ t) (ha : MeasurableSet[ξ.F s] A) :
    ⇑(b.integral hw hz (b.block D t ha)) =ᵐ[P] A.indicator (W D t - W D s) := by
  let I := b.integral hw hz (b.block D t ha)
  have hi : ξ.IsIntegral (color κ ((D.pastBlock s t A).indicator Z)) I :=
    (b.integral_generator hw hz ⟨_,D.pastBlock_mem _ ha⟩).value
  rw [D.pastBlock_weight,color_indicator] at hi
  have hm := ξ.F.le s A ha
  have hp := (hW D).domain.transformed
  have hx := (hW D).integral
  have hsub := ξ.linear (hp.upTo t) (hp.upTo s) (hx t) (hx s)
  have h₁ : ⇑I =ᵐ[P.restrict A] W D t - W D s := by
    refine hi.locality hsub hm ?_
    intro ω hω z
    have ht : (s:ℝ) ≤ t := hst
    have hs := s.coe_nonneg
    simp only [indicator,mem_ofPred_eq,mem_prod,mem_Ioc,hω,and_true,Pi.sub_apply,upTo]
    split_ifs <;> grind
  have h₂ : ⇑I =ᵐ[P.restrict Aᶜ] 0 := by
    refine hi.locality ξ.isIntegral_zero hm.compl ?_
    intro ω hω z
    simp [indicator,show ω ∉ A from hω]
  filter_upwards [(ae_restrict_iff' hm).mp h₁,(ae_restrict_iff' hm.compl).mp h₂] with ω h₁ h₂
  by_cases he : ω ∈ A
  · rw [indicator_of_mem he]
    exact h₁ he
  rw [indicator_of_notMem he]
  exact h₂ he

theorem IsWeighted.block_span (hW : IsWeighted ξ κ Z W) (b : CellDomain ξ κ Z)
    (hw : ξ.White) (hz : ξ.Predictable Z) {ι : Type*} (S : Finset ι)
    (c : ι → ℝ) (D : ι → NoiseSet d) (s t : ι → ℝ≥0) (A : ι → Set Ω)
    (hst : ∀ i, s i ≤ t i) (ha : ∀ i, MeasurableSet[ξ.F (s i)] (A i)) :
    ⇑(b.integral hw hz (∑ i ∈ S, c i • b.block (D i) (t i) (ha i))) =ᵐ[P]
      ∑ i ∈ S, c i • (A i).indicator (W (D i) (t i) - W (D i) (s i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,map_zero]; exact Lp.coeFn_zero _ _ _
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,map_add,map_smul]
    exact (Lp.coeFn_add _ _).trans (((Lp.coeFn_smul _ _).trans
      ((hW.block_integral b hw hz (D i) (hst i) (ha i)).const_smul _)).add ih)

end BJ2026
