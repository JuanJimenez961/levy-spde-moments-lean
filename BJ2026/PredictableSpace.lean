module

public import BJ2026.Young
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import WavePLC.Selection

/-!
# The complete space of predictable families modulo modification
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

variable {ν : Measure ℝ} {μ μ' : Measure ℝ} {α : ℝ}


variable [Fact (1 ≤ ENNReal.ofReal p)]

abbrev NonnegPoint (d : ℕ) := {a : ST d // 0 ≤ a.1}

abbrev UniformLp (d : ℕ) (P : Measure Ω) (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :=
  ↥(lp (fun _ : NonnegPoint d => Lp ℝ (ENNReal.ofReal p) P) ∞)

def IsVersion (F : UniformLp d P p) (Z : LevyIntegration.Field d Ω) :=
  ∀ a : NonnegPoint d, ⇑(F a) =ᵐ[P] pt Z a.val

/-- The range consists precisely of bounded families admitting a single predictable
representative, with a possibly different null set for each deterministic point. -/
def predictableSpace (ξ : Noise d P) (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    Submodule ℝ (UniformLp d P p) where
  carrier := {F | ∃ Z, ξ.Predictable Z ∧ IsVersion F Z}
  zero_mem' := ⟨fun _ => 0,predictable_constant _ _,fun _ => Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro F H ⟨Z,hz,he⟩ ⟨Y,hy,hf⟩
    exact ⟨Z+Y,hz.add hy,fun a => (Lp.coeFn_add (F a) (H a)).trans ((he a).add (hf a))⟩
  smul_mem' := by
    rintro c F ⟨Z,hz,he⟩
    refine ⟨c • Z,hz.smul c,fun a => (Lp.coeFn_smul c (F a)).trans ?_⟩
    filter_upwards [he a] with ω hω using congrArg (c • ·) hω

def clampTime (a : ST d) : NonnegPoint d := ⟨(max 0 a.1,a.2),le_max_left _ _⟩

def extendTime (Z : LevyIntegration.Field d Ω) : LevyIntegration.Field d Ω :=
  fun z => Z ((clampTime z.1).val,z.2)

omit [Fact (1 ≤ ENNReal.ofReal p)] in
theorem extendTime_predictable (hz : ξ.Predictable Z) : ξ.Predictable (extendTime Z) := by
  refine ⟨hz.measurable.comp (((measurable_const.max measurable_fst.fst).prodMk
    measurable_fst.snd).prodMk measurable_snd),?_⟩
  simpa only [extendTime,clampTime,max_eq_right (NNReal.coe_nonneg _)] using hz.predictable

theorem predictableSpace_closed (ξ : Noise d P) (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    IsClosed (predictableSpace ξ p : Set (UniformLp d P p)) := by
  apply isSeqClosed_iff_isClosed.mp
  intro F H hF hH
  change ∀ n, ∃ Z, ξ.Predictable Z ∧ IsVersion (F n) Z at hF
  choose X hX he using hF
  have ht (a : ST d) : TendstoInMeasure P
      (fun n => pt (extendTime (X n)) a) atTop (H (clampTime a)) := by
    have hc : Tendsto (fun n => (F n) (clampTime a)) atTop (𝓝 (H (clampTime a))) :=
      ((lp.lipschitzWith_one_eval ∞ (clampTime a)).continuous.tendsto _).comp hH
    exact (tendstoInMeasure_of_tendsto_Lp hc).congr
      (fun n => he n (clampTime a)) EventuallyEq.rfl
  obtain ⟨Z,hz,h⟩ := WavePLC.predictable_of_tendstoInMeasure
    (fun n => extendTime_predictable (hX n)) ht
  refine ⟨Z,hz,fun a => ?_⟩
  have hc : clampTime a.val = a := by
    apply Subtype.ext
    simp only [clampTime,max_eq_right a.property]
  have ha := h a.val
  rw [hc] at ha
  exact ha.symm

instance predictableSpace_complete (ξ : Noise d P) (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    CompleteSpace (predictableSpace ξ p) :=
  (predictableSpace_closed ξ p).completeSpace_coe

end BJ2026
