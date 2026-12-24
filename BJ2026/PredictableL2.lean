module

public import BJ2026.WeightedCompletion

/-!
# Predictable representatives on the completed colored space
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

open MeasurableSpace

theorem cells_predictable (hm : Measurable[generateFrom (cells ξ)] H) : ξ.Predictable H := by
  refine ⟨hm.mono (cells_meas ξ) le_rfl,?_⟩
  rw [cells_gen] at hm
  let back (q : (ℝ≥0 × Ω) × Space d) : ST d × Ω := (((q.1.1:ℝ),q.2),q.1.2)
  have hb : @Measurable _ _ (ξ.F.predictable.prod (borel (Space d)))
      ((ξ.F.predictable.prod (borel (Space d))).comap predPoint) back := by
    rintro _ ⟨A,hA,rfl⟩
    have he : predPoint ∘ back = id := by ext q <;> simp [predPoint,back]
    rw [← preimage_comp,he,preimage_id]
    exact hA
  exact hm.comp hb

theorem predictableL2_eq (ξ : Noise d P) :
    ξ.predictableL2 = lpMeas ℝ ℝ (generateFrom (cells ξ)) 2 ((base d).prod P) := by
  let _ := ξ.isProbability
  apply le_antisymm
  · rintro Y ⟨G,hg,he⟩
    obtain ⟨F,hf,hfg⟩ := cells_rep hg
    apply hf.stronglyMeasurable.aestronglyMeasurable.congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (base_positive d),he] with z hz he'
    exact (hfg z hz).trans he'
  · intro Y hY
    change AEStronglyMeasurable[generateFrom (cells ξ)] Y ((base d).prod P) at hY
    exact ⟨_,cells_predictable hY.stronglyMeasurable_mk.measurable,hY.ae_eq_mk.symm⟩

theorem predictableL2_closed (ξ : Noise d P) : IsClosed (ξ.predictableL2 : Set (WhiteL2 d P)) := by
  rw [predictableL2_eq]
  exact isClosed_aestronglyMeasurable (cells_meas ξ)

theorem colorSpace_predictable (ξ : Noise d P) (κ : Space d → ℝ) :
    ξ.colorSpace κ ≤ ξ.predictableL2 :=
  Submodule.topologicalClosure_minimal _ (ξ.colorSpan_le κ) (predictableL2_closed ξ)

def colorEmbedding (ξ : Noise d P) (κ : Space d → ℝ) : ξ.colorSpace κ →L[ℝ] ξ.predictableL2 :=
  (ξ.colorSpace κ).subtypeL.codRestrict _ (fun v => colorSpace_predictable ξ κ v.property)

theorem coloredL2_white (hw : ξ.White) (v : ξ.colorSpace κ) :
    hw.coloredL2 κ v = hw.integralL2 (colorEmbedding ξ κ v) := by
  let S := ξ.colorSpan κ
  have hd : DenseRange (fun y : S => (⟨y.val,S.le_topologicalClosure y.property⟩ :
      S.topologicalClosure)) :=
    (denseRange_inclusion_iff (subset_closure (s := (S : Set (WhiteL2 d P))))).2 Set.Subset.rfl
  refine hd.induction_on v (isClosed_eq (hw.coloredL2 κ).continuous
    (hw.integralL2.continuous.comp (colorEmbedding ξ κ).continuous)) ?_
  intro y
  exact extendIntegral_apply (hw.onColorSpan κ) y

theorem coloredL2_rep (hw : ξ.White) (v : ξ.colorSpace κ) (hp : ξ.Predictable H)
    (he : H =ᵐ[(base d).prod P] v.val) : ξ.IsIntegral H (hw.coloredL2 κ v) := by
  rw [coloredL2_white hw]
  exact hw.integralL2_eq _ hp he

end BJ2026
