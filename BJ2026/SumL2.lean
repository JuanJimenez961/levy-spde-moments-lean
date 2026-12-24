module

public import BJ2026.WeightedBlocks

/-!
# Convergence in the transformed space for a spatial partition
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

variable {ι : Type*} [Countable ι]

theorem l2_partition_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : ι → Lp ℝ 2 μ} {v : Lp ℝ 2 μ} {M : α → ℝ≥0∞}
    (hf : (∫⁻ a, M a ^ (2:ℝ) ∂μ) ≠ ∞)
    (hs : ∀ᵐ a ∂μ, HasSum (fun i => u i a) (v a) ∧
      ∀ S : Finset ι, ‖(∑ i ∈ S, u i a) - v a‖ₑ ≤ M a) : HasSum u v := by
  let F (S : Finset ι) (a : α) := ‖(∑ i ∈ S, u i) a - v a‖ₑ ^ (2:ℝ)
  have hm (S : Finset ι) : Measurable (F S) :=
    ((Lp.stronglyMeasurable _).measurable.sub (Lp.stronglyMeasurable _).measurable).eNorm.pow_const _
  have he : ∀ᵐ a ∂μ, ∀ S : Finset ι, (∑ i ∈ S, u i) a = ∑ i ∈ S, u i a := by
    apply ae_all_iff.mpr
    intro S
    filter_upwards [Lp.coeFn_finsetSum S u] with a ha
    rw [ha,Finset.sum_apply]
  have hb (S : Finset ι) : ∀ᵐ a ∂μ, F S a ≤ M a ^ (2:ℝ) := by
    filter_upwards [hs,he] with a ha he
    unfold F
    rw [he]
    exact ENNReal.rpow_le_rpow (ha.2 S) zero_lt_two.le
  have hl : ∀ᵐ a ∂μ, Tendsto (fun S => F S a) atTop (𝓝 0) := by
    filter_upwards [hs,he] with a ha he
    have ht : Tendsto (fun S : Finset ι => ∑ i ∈ S, u i a) atTop (𝓝 (v a)) := ha.1
    have hu := (ENNReal.continuous_rpow_const (y := 2)).continuousAt.tendsto.comp
      (ht.sub_const (v a)).eNorm
    simp only [F,he]
    simpa only [Function.comp_def,sub_self,eNorm_zero,ENNReal.zero_rpow_of_pos zero_lt_two] using! hu
  have hlim := tendsto_lintegral_filter_of_dominated_convergence (μ := μ)
    (F := F) (f := fun _ => 0) (fun a => M a ^ (2:ℝ)) (Eventually.of_forall hm)
    (Eventually.of_forall hb) hf hl
  rw [lintegral_zero] at hlim
  change Tendsto (fun S : Finset ι => ∑ i ∈ S, u i) atTop (𝓝 v)
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hnorm (S : Finset ι) :
      eLpNorm (⇑(∑ i ∈ S, u i) - ⇑v) 2 μ = (∫⁻ a, F S a ∂μ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      ((Lp.stronglyMeasurable _).sub (Lp.stronglyMeasurable _)).aestronglyMeasurable,
      ENNReal.toReal_ofNat]
    rfl
  simp_rw [hnorm]
  simpa only [Function.comp_def,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1 / 2)] using!
    (ENNReal.continuous_rpow_const (y := 1 / 2)).continuousAt.tendsto.comp hlim

theorem sum_partition_bound {F : Space d → ℝ} {U : ι → NoiseSet d}
    (hd : Pairwise (fun i j => Disjoint (U i).region (U j).region))
    (he : (⋃ i, (U i).region) = D.region) (hi : IntegrableOn F D.region)
    (S : Finset ι) :
    ‖(∑ i ∈ S, ∫ y in (U i).region, F y) - ∫ y in D.region, F y‖ₑ ≤
      ∫⁻ y in D.region, ‖F y‖ₑ := by
  have hs : (⋃ i ∈ S, (U i).region) ⊆ D.region :=
    iUnion₂_subset fun i _ => he ▸ subset_iUnion (fun i => (U i).region) i
  have hm : MeasurableSet (⋃ i ∈ S, (U i).region) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => (U i).meas
  have hi' (i : ι) (_ : i ∈ S) : IntegrableOn F (U i).region :=
    hi.mono_set (by rw [← he]; exact subset_iUnion (fun j => (U j).region) i)
  rw [← integral_biUnion_finset S (fun i _ => (U i).meas) (hd.set_pairwise _) hi',
    ← neg_sub,eNorm_neg,← setIntegral_sdiff hm hi hs]
  exact (eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_mono_set sdiff_subset)

end BJ2026
