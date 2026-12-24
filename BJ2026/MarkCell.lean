module

public import BJ2026.TensorProduct

/-!
# Simple predictable factors for multiple Poisson integrals

A cell can be any finite-intensity Borel subset of the future. Its
coefficient may be any past-measurable L² random variable.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {Y : Ω → ℝ} {t : ℝ≥0}

theorem predictable_after (hy : Measurable[ξ.F t] Y) :
    Measurable[ξ.F.predictable] (fun z : ℝ≥0 × Ω => if t < z.1 then Y z.2 else 0) := by
  intro B hB
  have h := measurableSet_predictable_Ioi_prod (𝓕 := ξ.F) (hy hB)
  have ht : MeasurableSet[ξ.F.predictable] {z : ℝ≥0 × Ω | t < z.1} :=
    measurableSet_lt (measurable_const (a := t)) ξ.predictable_time
  by_cases h0 : (0 : ℝ) ∈ B
  · convert h.union ht.compl using 1
    ext z
    simp only [mem_preimage,mem_union,mem_prod,mem_Ioi,mem_compl_iff,mem_ofPred_eq]
    split <;> simp_all only [true_and,false_and,not_true,not_false_eq_true,or_false,or_true]
  · convert h using 1
    ext z
    simp only [mem_preimage,mem_prod,mem_Ioi]
    split <;> simp_all only [true_and,false_and]

structure MarkCell (ξ : Noise d P) where
  start : ℝ≥0
  region : Set (Mark d)
  meas : MeasurableSet region
  finite : ξ.intensity region ≠ ∞
  future : ∀ a ∈ region, (start:ℝ) < a.1.1

namespace MarkCell

variable (A : MarkCell ξ)

def test (Y : Ω → ℝ) : MarkField d Ω :=
  fun ω a => Y ω * A.region.indicator (fun _ => (1:ℝ)) a

def vector := indicatorConstLp 2 A.meas A.finite (1:ℝ)

def count := ξ.centeredCount A.region

theorem positive : ∀ a ∈ A.region, 0 < a.1.1 :=
  fun a ha => A.start.prop.trans_lt (A.future a ha)

theorem count_meas : Measurable A.count := ξ.measurable_centeredCount A.meas

theorem count_adapted (ht : ∀ a ∈ A.region, a.1.1 ≤ (t:ℝ)) :
    Measurable[ξ.F t] A.count := ξ.adapted_centeredCount t A.meas ht

theorem test_predictable (hy : Measurable[ξ.F A.start] Y) :
    ξ.RealPredictable (A.test Y) := by
  let R : MarkField d Ω := fun ω a => if (A.start:ℝ) < a.1.1 then Y ω else 0
  have hp : ξ.RealPredictable R := by
    constructor
    · exact Measurable.ite (measurableSet_lt measurable_const measurable_snd.fst.fst)
        ((hy.mono (ξ.F.le _) le_rfl).comp measurable_fst) measurable_const
    · exact (predictable_after hy).comp measurable_fst.fst
  have e : A.test Y = (fun ω => A.region.indicator (R ω)) := by
    funext ω a
    by_cases h : a ∈ A.region
    · simp [test,h,R,A.future a h]
    · simp [test,h]
  rw [e]
  exact pred_restrict hp A.meas

theorem test_domain (hy : Measurable[ξ.F A.start] Y) (hi : MemLp Y 2 P) :
    MarkTest ξ (A.test Y) := by
  let _ := ξ.isProbability
  refine ⟨⟨A.test_predictable hy,product_memLp hi
    (memLp_indicator_const 2 A.meas.nullMeasurableSet 1 (.inr A.finite))⟩,?_⟩
  exact (hi.integrable (by norm_num)).mul_prod
    ((integrable_indicator_iff A.meas).mpr (integrableOn_const A.finite))

theorem centered (Y : Ω → ℝ) :
    ξ.centered (A.test Y) = fun ω => Y ω * A.count ω := by
  funext ω
  simp only [Noise.centered,test,integral_const_mul,integral_indicator A.meas,
    setIntegral_const, smul_eq_mul,mul_one,count,centeredCount,measureReal_def,mul_sub]

theorem product_mem (hy : Measurable[ξ.F A.start] Y) (hi : MemLp Y 2 P) :
    MemLp (fun ω => Y ω * A.count ω) 2 P := by
  rw [← A.centered Y]
  exact (A.test_domain hy hi).compensated.memLp_two

theorem product_mean (hy : Measurable[ξ.F A.start] Y) (hi : MemLp Y 2 P) :
    (∫ ω, Y ω * A.count ω ∂P) = 0 := by
  have h := A.test_domain hy hi
  rw [← show ξ.centered (A.test Y) = _ from A.centered Y]
  exact h.compensated.mean_zero h.pred h.power

theorem test_vec (hy : Measurable[ξ.F A.start] Y) (hi : MemLp Y 2 P) :
    (A.test_domain hy hi).vec = tensorPair (hi.toLp Y) A.vector := by
  unfold vector
  exact (tensorPair_toLp hi
    (memLp_indicator_const 2 A.meas.nullMeasurableSet 1 (.inr A.finite))).symm

theorem product_inner {R : MarkField d Ω} {I : Ω → ℝ} (h : MarkSpace ξ R)
    (hI : ξ.CompensatedL2 R I) (hy : Measurable[ξ.F A.start] Y) (hi : MemLp Y 2 P) :
    ⟪(A.product_mem hy hi).toLp _,hI.memLp_two.toLp _⟫ =
      ⟪tensorPair (hi.toLp Y) A.vector,h.vec⟫ := by
  have hA := A.test_domain hy hi
  rw [← test_vec A hy hi,← h.inner hI hA]
  exact congrArg (fun v => ⟪v,hI.memLp_two.toLp _⟫)
    (MemLp.toLp_congr _ _ (EventuallyEq.of_eq (A.centered Y).symm))

theorem product_covariance (B : MarkCell ξ) {X : Ω → ℝ}
    (hy : Measurable[ξ.F A.start] Y) (hi : MemLp Y 2 P)
    (hx : Measurable[ξ.F B.start] X) (hj : MemLp X 2 P) :
    (∫ ω, (Y ω * A.count ω) * (X ω * B.count ω) ∂P) =
      (∫ ω, Y ω * X ω ∂P) * (ξ.intensity (A.region ∩ B.region)).toReal := by
  let _ := ξ.isProbability
  have hB := B.test_domain hx hj
  have e := A.product_inner hB.toMarkSpace hB.compensated hy hi
  rw [inner_toLp,B.centered X,B.test_vec hx hj,inner_tensorPair,inner_toLp,vector,vector,
    inner_indicator_pair] at e
  exact e

end MarkCell

end BJ2026
