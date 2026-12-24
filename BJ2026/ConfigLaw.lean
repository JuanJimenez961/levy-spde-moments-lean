module

public import BJ2026.Translation

/-!
# Translation invariance of the law of the full point measure
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {Z Y U : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)}
    {e : Equation} {a : ST d} {v : Space d} {I J : Ω → ℝ}


open MeasurableSpace

def holes (ξ : Noise d P) :=
  {B : Set (Config d) | ∃ D : MarkCell ξ, B = {N | N D.region = 0}}

abbrev holeSigma (ξ : Noise d P) := generateFrom (holes ξ)

theorem holeSigma_le (ξ : Noise d P) : holeSigma ξ ≤ (inferInstance : MeasurableSpace (Config d)) := by
  apply generateFrom_le
  rintro _ ⟨D,rfl⟩
  exact measurableSet_eq_fun (Measure.measurable_coe D.meas) measurable_const

theorem holes_pi (ξ : Noise d P) : IsPiSystem (holes ξ) := by
  rintro _ ⟨D,rfl⟩ _ ⟨E,rfl⟩ _
  let F : MarkCell ξ := {
    start := 0
    region := D.region ∪ E.region
    meas := D.meas.union E.meas
    finite := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨D.finite,E.finite⟩)
      (measure_union_le _ _)
    future := fun a ha => ha.elim (D.positive a) (E.positive a) }
  refine ⟨F,?_⟩
  ext N
  exact ⟨fun h => measure_union_null h.1 h.2,fun h =>
    ⟨measure_mono_null subset_union_left h,measure_mono_null subset_union_right h⟩⟩

theorem hole_law (ξ : Noise d P) (v : Space d) (B : Set (Config d))
    (hm : MeasurableSet[holeSigma ξ] B) :
    P.map ξ.N B = P.map (translated ξ v).N B := by
  let _ := ξ.isProbability
  let ζ := translated ξ v
  have hf : IsProbabilityMeasure (P.map ξ.N) := ⟨by rw [Measure.map_apply ξ.measurable MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hg : IsProbabilityMeasure (P.map ζ.N) := ⟨by rw [Measure.map_apply ζ.measurable MeasurableSet.univ,preimage_univ,measure_univ]⟩
  refine induction_on_inter (m := holeSigma ξ)
    (C := fun A _ => P.map ξ.N A = P.map ζ.N A) rfl (holes_pi ξ)
    (by simp) ?_ ?_ ?_ B hm
  · rintro _ ⟨D,rfl⟩
    have he := measurableSet_eq_fun (Measure.measurable_coe D.meas) (measurable_const (a := 0))
    rw [Measure.map_apply ξ.measurable he,Measure.map_apply ζ.measurable he]
    let D' : MarkCell ζ := ⟨D.start,D.region,D.meas,D.finite,D.future⟩
    exact (ENNReal.toReal_eq_toReal_iff' D.empty_finite D'.empty_finite).mp
      (D.empty_probability.trans D'.empty_probability.symm)
  · intro A hA he
    have ha := holeSigma_le ξ A hA
    rw [measure_compl ha (measure_ne_top _ _),measure_compl ha (measure_ne_top _ _),
      measure_univ,measure_univ,he]
  · intro f hd hm he
    have ha := fun n => holeSigma_le ξ _ (hm n)
    rw [measure_iUnion hd ha,measure_iUnion hd ha]
    exact tsum_congr he

/-- The dyadic recovery formula uses the same windows before and after
translation. It recovers the counts as functions of the void events. -/
def readCount (ξ : Noise d P) (A : Set (Mark d)) (N : Config d) :=
  ⨆ k, ⨆ n, ∑ j ∈ Finset.range ((exhaust ξ k).size n),
    (if N (A ∩ (exhaust ξ k).bin n j) = 0 then (0:ℝ≥0∞) else 1)

theorem readCount_meas (ξ : Noise d P) {A : Set (Mark d)} (ha : MeasurableSet A) :
    Measurable[holeSigma ξ] (readCount ξ A) := by
  refine Measurable.iSup fun k => Measurable.iSup fun n => Finset.measurable_sum _ fun j _ => ?_
  let B := exhaust ξ k
  let D : MarkCell ξ := {
    start := time n j
    region := A ∩ B.bin n j
    meas := ha.inter (B.measurable _ _)
    finite := ne_top_of_le_ne_top (B.finite _ _) (measure_mono inter_subset_right)
    future := fun _ h => h.2.1.1.1 }
  have he : MeasurableSet[holeSigma ξ] {N : Config d | N D.region = 0} :=
    measurableSet_generateFrom ⟨D,rfl⟩
  exact Measurable.ite he measurable_const measurable_const

theorem readCount_ae (ξ : Noise d P) {A : Set (Mark d)} (ha : MeasurableSet A) :
    ∀ᵐ N ∂P.map ξ.N, N A = readCount ξ A N := by
  rw [ae_map_iff ξ.measurable.aemeasurable (measurableSet_eq_fun (Measure.measurable_coe ha)
    ((readCount_meas ξ ha).mono (holeSigma_le ξ) le_rfl))]
  have hmono : Monotone (fun j => A ∩ (exhaust ξ j).all) :=
    fun _ _ h => inter_subset_inter_right A (exhaust_mono ξ h)
  filter_upwards [ξ.positiveTimes,ae_all_iff.mpr (fun j => (exhaust ξ j).count_eq_occupied A)]
    with ω hω he
  refine Eq.trans ?_ (iSup_congr he)
  change ξ.N ω A = ⨆ j, ξ.N ω (A ∩ (exhaust ξ j).all)
  rw [← hmono.measure_iUnion,← inter_iUnion,exhaust_union]
  have h := measure_inter_add_sdiff (μ := ξ.N ω) A
    (measurableSet_lt measurable_const stamp_meas : MeasurableSet {a : Mark d | 0 < stamp a})
  have e : ξ.N ω (A \ {a | 0 < stamp a}) = 0 :=
    measure_mono_null (fun a hx => show a.1.1 ≤ (0:ℝ) from le_of_not_gt hx.2) hω
  rw [e,add_zero] at h
  exact h.symm

theorem config_recovery (ξ : Noise d P) (v : Space d) :
    (inferInstance : MeasurableSpace (Config d)) ≤
      eventuallyMeasurableSpace (holeSigma ξ) (ae (P.map ξ.N + P.map (translated ξ v).N)) := by
  suffices Measurable[eventuallyMeasurableSpace (holeSigma ξ)
      (ae (P.map ξ.N + P.map (translated ξ v).N))] (id : Config d → Config d) from
    this.comap_le.trans' (by rw [MeasurableSpace.comap_id])
  apply Measure.measurable_of_measurable_coe
  intro A ha
  apply (readCount_meas ξ ha).eventuallyMeasurable_of_eventuallyEq
  exact ae_add_measure_iff.mpr ⟨readCount_ae ξ ha,readCount_ae (translated ξ v) ha⟩

theorem poissonTranslationLaw (ξ : Noise d P) (v : Space d) :
    P.map ξ.N = P.map (translated ξ v).N := by
  ext B hb
  obtain ⟨C,hc,h⟩ := config_recovery ξ v B hb
  obtain ⟨h1,h2⟩ := ae_add_measure_iff.mp h
  exact (measure_congr h1).trans ((hole_law ξ v C hc).trans (measure_congr h2).symm)

end BJ2026
