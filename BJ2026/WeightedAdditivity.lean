module

public import BJ2026.SumL2

/-!
# Countable additivity in mean square for signed predictable weights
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

variable {ι : Type*} [Countable ι] {U : ι → NoiseSet d} {W : ColoredFamily d Ω}

namespace NoiseSet

omit [MeasurableSpace Ω] in
theorem weight_integrand (D : NoiseSet d) (κ : Space d → ℝ) (Z : LevyIntegration.Field d Ω)
    (t : ℝ≥0) (q : ST d × Ω) :
    liftIntegrand κ (upTo t (D.weight Z)) q =
      D.region.indicator (liftIntegrand κ (upTo t Z) q) := by
  ext y
  simp only [liftIntegrand,upTo,D.weight_apply,indicator,mem_ofPred_eq]
  split_ifs <;> simp

omit [MeasurableSpace Ω] in
theorem weight_mass (D : NoiseSet d) (κ : Space d → ℝ) (Z : LevyIntegration.Field d Ω)
    (t : ℝ≥0) (q : ST d × Ω) :
    liftMass (spaceVolume d) κ (upTo t (D.weight Z)) q =
      ∫⁻ y in D.region, ‖liftIntegrand κ (upTo t Z) q y‖ₑ := by
  change (∫⁻ y, ‖liftIntegrand κ (upTo t (D.weight Z)) q y‖ₑ) = _
  rw [D.weight_integrand,← lintegral_indicator D.meas]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ D.region <;> simp [hy]

def weightVector (D : NoiseSet d) (b : CellDomain ξ κ Z) (t : ℝ≥0) : b.completion :=
  b.block D t (s := 0) MeasurableSet.univ

theorem weightVector_eq (D : NoiseSet d) (b : CellDomain ξ κ Z) (t : ℝ≥0) :
    (D.weightVector b t).val = (D.weight_plus b t).vec := by
  apply Lp.ext
  have a := b _ (D.pastBlock_mem t (s := 0) MeasurableSet.univ)
  refine a.memLp.coeFn_toLp.trans (EventuallyEq.trans ?_ (D.weight_plus b t).memLp.coeFn_toLp.symm)
  rw [D.weight_upTo]

theorem weightVector_ae (D : NoiseSet d) (b : CellDomain ξ κ Z) (t : ℝ≥0) :
    ∀ᵐ q ∂(base d).prod P, (D.weightVector b t).val q =
      ∫ y in D.region, liftIntegrand κ (upTo t Z) q y := by
  rw [D.weightVector_eq]
  filter_upwards [(D.weight_plus b t).memLp.coeFn_toLp] with q hq
  rw [Plus.vec,hq,lift,D.weight_integrand]
  exact integral_indicator D.meas

theorem weight_int (D : NoiseSet d) (b : CellDomain ξ κ Z) (hz : ξ.Predictable Z) (t : ℝ≥0) :
    ∀ᵐ q ∂(base d).prod P, IntegrableOn (liftIntegrand κ (upTo t Z) q) D.region := by
  filter_upwards [((D.weight_plus b t).dom ((D.pred_weight hz).upTo t)).absolute] with q hq
  rw [D.weight_integrand] at hq
  exact (integrable_indicator_iff D.meas).mp hq

theorem sum_weightVector (b : CellDomain ξ κ Z) (hz : ξ.Predictable Z)
    (t : ℝ≥0) (hd : Pairwise (fun i j => Disjoint (U i).region (U j).region))
    (he : (⋃ i, (U i).region) = D.region) :
    HasSum (fun i => (U i).weightVector b t) (D.weightVector b t) := by
  change Tendsto (fun S : Finset ι => ∑ i ∈ S, (U i).weightVector b t) atTop (𝓝 _)
  rw [tendsto_subtype_rng]
  simp_rw [Submodule.coe_sum]
  suffices h : HasSum (fun i => ((U i).weightVector b t).val) (D.weightVector b t).val from h
  refine l2_partition_sum (D.weight_plus b t).finite ?_
  filter_upwards [D.weight_int b hz t,D.weightVector_ae b t,ae_all_iff.mpr (fun i =>
    (U i).weightVector_ae b t)] with q hq hQ hU
  simp_rw [hU,hQ,D.weight_mass]
  refine ⟨?_,sum_partition_bound hd he hq⟩
  rw [← he] at hq ⊢
  exact hasSum_integral_iUnion (fun i => (U i).meas) hd hq

end NoiseSet

namespace IsWeighted

def vector (hW : IsWeighted ξ κ Z W) (D : NoiseSet d) (t : ℝ≥0) :=
  ((hW D).at_time t).memLp.toLp _

theorem integral_weightVector (hW : IsWeighted ξ κ Z W) (b : CellDomain ξ κ Z)
    (hw : ξ.White) (hz : ξ.Predictable Z) (D : NoiseSet d) (t : ℝ≥0) :
    b.integral hw hz (D.weightVector b t) = hW.vector D t := by
  have hi : ξ.ColoredIntegral κ (upTo t (D.weight Z)) (b.integral hw hz (D.weightVector b t)) := by
    rw [D.weight_upTo]
    exact b.integral_generator hw hz ⟨_,D.pastBlock_mem t (s := 0) MeasurableSet.univ⟩
  exact Lp.ext ((hi.unique ((hW D).at_time t)).trans ((hW D).at_time t).memLp.coeFn_toLp.symm)

theorem countably_additive (hW : IsWeighted ξ κ Z W) (b : CellDomain ξ κ Z)
    (hw : ξ.White) (hz : ξ.Predictable Z) (t : ℝ≥0)
    (hd : Pairwise (fun i j => Disjoint (U i).region (U j).region))
    (he : (⋃ i, (U i).region) = D.region) :
    HasSum (fun i => hW.vector (U i) t) (hW.vector D t) := by
  simp_rw [← hW.integral_weightVector b hw hz]
  exact (b.integral hw hz).hasSum (NoiseSet.sum_weightVector b hz t hd he)

end IsWeighted

end BJ2026
