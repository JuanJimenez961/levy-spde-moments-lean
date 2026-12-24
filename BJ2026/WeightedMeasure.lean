module

public import BJ2026.WeightedIntegral
public import BJ2026.JumpWindow

/-!
# The martingale measure obtained by a predictable weight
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

namespace NoiseSet

def pastBlock (D : NoiseSet d) (s t : ℝ≥0) (A : Set Ω) :=
  predPoint ⁻¹' ((Ioc s t ×ˢ A) ×ˢ D.region)

theorem pastBlock_mem (D : NoiseSet d) (t : ℝ≥0) (ha : MeasurableSet[ξ.F s] A) :
    D.pastBlock s t A ∈ cells ξ :=
  ⟨_,⟨_,Or.inr ⟨s,t,A,ha,rfl⟩,_,⟨D.meas,D.bound⟩,rfl⟩,rfl⟩

omit [MeasurableSpace Ω] in
theorem mem_pastBlock (D : NoiseSet d) (s t : ℝ≥0) (A : Set Ω) (q : ST d × Ω) :
    q ∈ D.pastBlock s t A ↔
      (((s:ℝ) < q.1.1 ∧ q.1.1 ≤ t) ∧ q.2 ∈ A) ∧ q.1.2 ∈ D.region := by
  simp only [pastBlock,mem_preimage,mem_prod,predPoint,mem_Ioc,
    Real.toNNReal_le_iff_le_coe,← not_le (a := q.1.1.toNNReal) (b := s)]
  simp

def weight (D : NoiseSet d) (Z : LevyIntegration.Field d Ω) := testField D.unitTest * Z

omit [MeasurableSpace Ω] in
theorem weight_apply (D : NoiseSet d) (Z : LevyIntegration.Field d Ω) (q : ST d × Ω) :
    D.weight Z q = D.region.indicator (fun _ => Z q) q.1.2 := by
  by_cases he : q.1.2 ∈ D.region <;> simp [weight,testField,unitTest,he]

theorem pred_weight (D : NoiseSet d) (hz : ξ.Predictable Z) : ξ.Predictable (D.weight Z) :=
  predictable_product (ξ.testField_predictable D.unit_meas) hz

omit [MeasurableSpace Ω] in
theorem weight_upTo (D : NoiseSet d) (Z : LevyIntegration.Field d Ω) (t : ℝ≥0) :
    upTo t (D.weight Z) = (D.pastBlock 0 t univ).indicator Z := by
  ext q
  have he := D.mem_pastBlock 0 t (univ : Set Ω) q
  simp only [NNReal.coe_zero,mem_univ,and_true] at he
  simp only [upTo,indicator,mem_ofPred_eq,weight_apply]
  split_ifs <;> grind

theorem weight_plus (D : NoiseSet d) (b : CellDomain ξ κ Z) (t : ℝ≥0) :
    Plus P (spaceVolume d) κ (upTo t (D.weight Z)) := by
  rw [D.weight_upTo]
  exact b _ (D.pastBlock_mem _ MeasurableSet.univ)

theorem weight_domain (D : NoiseSet d) (b : CellDomain ξ κ Z) (hz : ξ.Predictable Z) :
    ξ.LocalColorDomain κ (D.weight Z) := by
  let _ := ξ.isProbability
  have hp := D.pred_weight hz
  have hd (t : ℝ≥0) := (D.weight_plus b t).colorDomain (hp.upTo t)
  refine ⟨(hd 0).kernel,hp,?_,fun t => ?_⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (base_positive d),
      ae_all_iff.mpr (fun n : ℕ => (hd n).convolution)] with z hz' hi
    obtain ⟨n,hn⟩ := exists_nat_ge z.1.1
    have ht : z.1.1 ≤ ((n:ℝ≥0):ℝ) := by simpa using hn
    simpa only [upTo,indicator,mem_ofPred_eq,hz',ht,and_self,↓reduceIte] using hi n
  rw [← color_upTo]
  exact (hd t).energy

omit [MeasurableSpace Ω] in
theorem color_weight (D : NoiseSet d) (κ : Space d → ℝ) (Z : LevyIntegration.Field d Ω)
    (a : ℝ) (w : Space d) (ω : Ω) :
    color κ (D.weight Z) ((a,w),ω) =
      spConv κ (volume.restrict D.region) (fun y => Z ((a,y),ω)) w := by
  rw [spConv,← integral_indicator D.meas,color,spatial]
  apply integral_congr_ae
  filter_upwards with y
  rw [D.weight_apply]
  by_cases h : y ∈ D.region <;> simp [h]

end NoiseSet

def IsWeighted (ξ : Noise d P) (κ : Space d → ℝ) (Z : LevyIntegration.Field d Ω)
    (W : ColoredFamily d Ω) := ∀ D, ξ.ColoredProcess κ (D.weight Z) (W D)

theorem weighted_exists (hw : ξ.White) (b : CellDomain ξ κ Z) (hz : ξ.Predictable Z) :
    ∃ W, IsWeighted ξ κ Z W ∧ ∀ D, Martingale (W D) ξ.F P ∧
      (∀ t, MemLp (W D t) 2 P) ∧ ∀ ω, IsCadlag fun t => W D t ω := by
  choose W hW using fun D : NoiseSet d => hw.colored_cadlag (D.weight_domain b hz)
  exact ⟨W,fun D => (hW D).1,fun D =>
    ⟨(hW D).2.1,(hW D).2.2.1,(hW D).2.2.2.1⟩⟩

end BJ2026
