module

public import BJ2026.FieldNorm

/-!
# Predictable modification of an adapted mean-square continuous field
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {Z Y U : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)}
    {p q t T β η : ℝ} {C : ℝ≥0∞} {a : ST d}


open TopologicalSpace

theorem spatial_indices (d n : ℕ) :
    ∃ i : ST d → ℕ, Measurable i ∧ ∀ a, dist a.2 (denseSeq (Space d) (i a)) <
      1 / ((n:ℝ)+1) := by
  classical
  have h (a : ST d) : ∃ j, dist a.2 (denseSeq (Space d) j) < 1 / ((n:ℝ)+1) :=
    (denseRange_denseSeq _).exists_dist_lt a.2 (by positivity)
  exact ⟨_,measurable_find h (fun _ => measurableSet_lt
    (measurable_snd.dist measurable_const) measurable_const),fun a => Nat.find_spec (h a)⟩

theorem predictable_constant (ξ : Noise d P) (η : ℝ) :
    ξ.Predictable (fun _ => η) := ⟨measurable_const,measurable_const⟩

theorem predictable_comp (hz : ξ.Predictable Z) {b : ℝ → ℝ} (hb : Measurable b) :
    ξ.Predictable (b ∘ Z) := by
  refine ⟨hb.comp hz.measurable,?_⟩
  have h := hz.predictable
  rw [← BorelSpace.measurable_eq] at h ⊢
  exact hb.comp h

theorem predictable_modification (hc : MeanContinuous P Z)
    (ha : ∀ a : ST d, Measurable[ξ.F a.1.toNNReal] (pt Z a))
    (hη : ∀ a : ST d, a.1 ≤ 0 → pt Z a =ᵐ[P] (fun _ => η)) :
    ∃ U : LevyIntegration.Field d Ω, ξ.Predictable U ∧ ∀ a, pt U a =ᵐ[P] pt Z a := by
  let _ := ξ.isProbability
  choose i hi ht using WavePLC.lag_indices d
  choose j hj hx using spatial_indices d
  let q := denseSeq ℝ≥0
  let x := denseSeq (Space d)
  let H (k m : ℕ) : LevyIntegration.Field d Ω := fun z =>
    (if (q k:ℝ) < z.1.1 then Z (((q k:ℝ),x m),z.2) - η else 0) + η
  have hh (k m : ℕ) : ξ.Predictable (H k m) := by
    have hm : Measurable[ξ.F (q k)] (pt Z ((q k:ℝ),x m)) := by
      have hh := ha ((q k:ℝ),x m)
      change Measurable[ξ.F (q k:ℝ).toNNReal] (pt Z ((q k:ℝ),x m)) at hh
      rwa [Real.toNNReal_coe] at hh
    exact (WavePLC.predictable_after (hm.sub measurable_const)).add (predictable_constant ξ η)
  let X (n : ℕ) : LevyIntegration.Field d Ω := fun z => H (i n z.1) (j n z.1) z
  have hp (n : ℕ) : ξ.Predictable (X n) :=
    WavePLC.predictable_select (fun k => WavePLC.predictable_select (hh k) (hj n)) (hi n)
  refine WavePLC.predictable_of_tendstoInMeasure hp (Y := pt Z) ?_
  intro a
  by_cases h : 0 < a.1
  · let u (n : ℕ) : ST d := (q (i n a),x (j n a))
    have he (n : ℕ) : WavePLC.atPoint (X n) a = pt Z (u n) := by
      have hq : (q (i n a):ℝ) < a.1 := (ht n a h).1
      funext ω
      simp [WavePLC.atPoint,X,H,hq,pt,u]
    have hd := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hq : Tendsto (fun n => (q (i n a):ℝ)) atTop (𝓝 a.1) := by
      have hb := (tendsto_const_nhds (x := a.1)).sub hd
      rw [sub_zero] at hb
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hb tendsto_const_nhds
        (fun n => (ht n a h).2.le) (fun n => (ht n a h).1.le)
    have hu : Tendsto u atTop (𝓝 a) := by
      apply hq.prodMk_nhds
      refine tendsto_iff_dist_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
          (fun n => dist_nonneg) (fun n => ?_))
      rw [dist_comm]
      exact (hx n a).le
    simp_rw [he]
    exact tendstoInMeasure_of_tendsto_eLpNorm
      (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num : (0:ℝ) < 2)) ((hc a).comp hu)
  · refine tendstoInMeasure_of_tendsto_ae (fun n =>
      (pt_meas (hp n).measurable a).aestronglyMeasurable) ?_
    filter_upwards [hη a (le_of_not_gt h)] with ω hω
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    have hy : ¬(q (i n a):ℝ) < a.1 :=
      not_lt.mpr ((le_of_not_gt h).trans (q _).coe_nonneg)
    simpa [WavePLC.atPoint,X,H,hy] using hω

end BJ2026
