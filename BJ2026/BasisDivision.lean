module

public import BJ2026.CenteredLaw

/-!
# Equal-volume increments and infinite divisibility of the Lévy basis
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {D E : Set (ST d)} {X Y : Ω → ℝ} {ι : Type*} {B : ι → Set (ST d)} {Z : ι → Ω → ℝ}

open Metric
variable {n : ℕ}

theorem BasisIncrement.aemeasurable (hx : BasisIncrement ξ D X) : AEMeasurable X P :=
  hx.test.eval.aemeasurable (ξ.deterministic_predictable hx.test.meas)

theorem BasisIncrement.same_law (hx : BasisIncrement ξ D X) (hy : BasisIncrement ξ E Y)
    (he : (base d).real D = (base d).real E) : IdentDistrib X Y P P := by
  let _ := ξ.isProbability
  refine ⟨hx.aemeasurable,hy.aemeasurable,Measure.ext_of_charFun (funext fun u => ?_)⟩
  rw [hx.value.charFun hx.meas hx.finite,hy.value.charFun hy.meas hy.finite,he]

/-- Each rectangle has the prescribed volume, including when the volume is zero. -/
theorem equal_volume_rectangles (d n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ D : Fin n → Set (ST d), Pairwise (Function.onFun Disjoint D) ∧
      ∀ i, MeasurableSet (D i) ∧ base d (D i) ≠ ∞ ∧ (base d).real (D i) = r := by
  let K := ball (0:Space d) 1
  have hk : 0 < volume.real K := ENNReal.toReal_pos
    (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_ne_top
  let a := r / volume.real K
  have ha : 0 ≤ a := div_nonneg hr hk.le
  let J (i : Fin n) := Ioc ((i.val:ℝ)*a) ((i.val+1:ℝ)*a)
  have hj (i j : Fin n) (hij : i < j) : Disjoint (J i) (J j) := by
    apply Ioc_disjoint_Ioc_of_le
    have h : i.val+1 ≤ j.val := hij
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) ha
  refine ⟨fun i => J i ×ˢ K,fun i j hij => ?_,fun i => ?_⟩
  · have he : Disjoint (J i) (J j) := (lt_or_gt_of_ne hij).elim (hj _ _) (fun h => (hj _ _ h).symm)
    exact disjoint_left.mpr fun _ h₁ h₂ => disjoint_left.mp he h₁.1 h₂.1
  have ht : J i ⊆ Ioi 0 := fun _ h => lt_of_le_of_lt (by positivity) h.1
  have he : base d (J i ×ˢ K) = ENNReal.ofReal a * volume K := by
    rw [base,Measure.prod_prod,Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr ht]
    unfold J
    rw [Real.volume_Ioc,show ((i.val:ℝ)+1)*a-i.val*a=a by ring]
  refine ⟨measurableSet_Ioc.prod isOpen_ball.measurableSet,
    he.trans_ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_ne_top),?_⟩
  rw [measureReal_def,he,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha]
  exact div_mul_cancel₀ _ hk.ne'

theorem BasisIncrement.sum_law (hx : BasisIncrement ξ D X)
    (hb : ∀ i, BasisIncrement ξ (B i) (Z i)) [Fintype ι]
    (hd : Pairwise (Function.onFun Disjoint B))
    (hv : ∑ i, (base d).real (B i) = (base d).real D) :
    IdentDistrib (fun ω => ∑ i, Z i ω) X P P := by
  let _ := ξ.isProbability
  refine ⟨Finset.aemeasurable_fun_sum _ (fun i _ => (hb i).aemeasurable),
    hx.aemeasurable,Measure.ext_of_charFun ?_⟩
  rw [iIndepFun.charFun_map_fun_sum_eq_prod (fun i => (hb i).aemeasurable)
    (increment_independence hb hd)]
  funext u
  rw [Finset.prod_apply,hx.value.charFun hx.meas hx.finite,← hv,Finset.sum_smul,Complex.exp_sum]
  exact Finset.prod_congr rfl fun i _ => (hb i).value.charFun (hb i).meas (hb i).finite u

/-- Explicit iid summands for every positive n, on the given probability space. -/
theorem BasisIncrement.infinitely_divisible (hx : BasisIncrement ξ D X) (hn : 0 < n) :
    ∃ U : Fin n → Ω → ℝ, iIndepFun U P ∧ (∀ i j, IdentDistrib (U i) (U j) P P) ∧
      IdentDistrib (fun ω => ∑ i, U i ω) X P P := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨B,hd,hb⟩ := equal_volume_rectangles d n
    (div_nonneg (show 0 ≤ (base d).real D from measureReal_nonneg) hn'.le)
  choose U _ hu using fun i => increment_exists ξ (hb i).1 (hb i).2.1
  refine ⟨U,increment_independence hu hd,fun i j =>
    (hu i).same_law (hu j) ((hb i).2.2.trans (hb j).2.2.symm),hx.sum_law hu hd ?_⟩
  simp only [(fun i => (hb i).2.2),Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

end BJ2026
