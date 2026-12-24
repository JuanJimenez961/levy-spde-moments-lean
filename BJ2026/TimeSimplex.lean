module

public import BJ2026.FrequencyProduct

/-!
# The ordered simplex with its last time separated
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ} {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
    {μ τ : Measure (Space d)} {x y r ζ : Space d}

variable {ρ : Kernel ℝ (Space d)} {t s : ℝ}

variable {β : ℝ} {F : Space d → ℝ≥0∞} {c C : ℝ≥0∞}

variable {A : ℝ → Space d → ℝ≥0∞}

variable {n : ℕ} {E : Type*} [MeasurableSpace E] {m : Measure E}

def timeSimplex (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) :=
  {s | StrictMono s ∧ ∀ i, s i ∈ Ioo 0 t}

theorem timeSimplex_zero (t : ℝ) : timeSimplex 0 t = univ :=
  eq_univ_of_forall fun _ => ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem timeSimplex_succ (v : Fin (n+1) → ℝ) (t : ℝ) :
    v ∈ timeSimplex (n+1) t ↔ v (Fin.last n) ∈ Ioo 0 t ∧
      v ∘ Fin.castSucc ∈ timeSimplex n (v (Fin.last n)) := by
  constructor
  · rintro ⟨h,hv⟩
    exact ⟨hv _,h.comp Fin.strictMono_castSucc,fun i =>
      ⟨(hv _).1,h (Fin.castSucc_lt_last i)⟩⟩
  rintro ⟨ht,h,hv⟩
  constructor
  · intro i j hij
    cases i using Fin.lastCases with
    | last => exact ((Fin.le_last _).not_gt hij).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last => exact (hv i).2
      | cast j => exact h (Fin.castSucc_lt_castSucc_iff.mp hij)
  · intro i
    cases i using Fin.lastCases with
    | last => exact ht
    | cast i => exact ⟨(hv i).1,(hv i).2.trans ht.2⟩

theorem timeSimplex_preimage {v : E → Fin n → ℝ} {a : E → ℝ} (hv : Measurable v)
    (ha : Measurable a) : MeasurableSet {x | v x ∈ timeSimplex n (a x)} := by
  change MeasurableSet {x | (∀ i j, i < j → v x i < v x j) ∧
    ∀ i, v x i ∈ Ioo 0 (a x)}
  simp only [ofPred_and,ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt ((measurable_pi_apply i).comp hv)
      ((measurable_pi_apply j).comp hv)) (MeasurableSet.iInter fun i => ?_)
  exact (measurableSet_lt measurable_const ((measurable_pi_apply i).comp hv)).inter
    (measurableSet_lt ((measurable_pi_apply i).comp hv) ha)

theorem timeSimplex_meas (n : ℕ) (t : ℝ) : MeasurableSet (timeSimplex n t) :=
  timeSimplex_preimage measurable_id measurable_const

theorem timeSimplex_last {W : (Fin n → ℝ) × ℝ → ℝ≥0∞} (hw : Measurable W) (t : ℝ) :
    (∫⁻ z in timeSimplex (n+1) t, W (z ∘ Fin.castSucc,z (Fin.last n)) ∂tensorMeasure volume (n+1)) =
      ∫⁻ s, ∫⁻ v in timeSimplex n s, W (v,s) ∂tensorMeasure volume n ∂during t := by
  let B := {p : (Fin n → ℝ) × ℝ | p.2 ∈ Ioo 0 t ∧ p.1 ∈ timeSimplex n p.2}
  have hb : MeasurableSet B := (measurableSet_Ioo.preimage measurable_snd).inter
    (timeSimplex_preimage measurable_fst measurable_snd)
  rw [← lintegral_indicator (timeSimplex_meas _ _),during,← lintegral_indicator measurableSet_Ioo]
  refine Eq.trans ?_ ((tensor_last_outer (m := volume) (hw.indicator hb)).trans ?_)
  · refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ timeSimplex (n+1) t
    · exact (indicator_of_mem hz _).trans (indicator_of_mem ((timeSimplex_succ z t).mp hz : (z ∘ Fin.castSucc,z (Fin.last n)) ∈ B) W).symm
    · have hh : (z ∘ Fin.castSucc,z (Fin.last n)) ∉ B := mt (timeSimplex_succ z t).mpr hz
      rw [indicator_of_notMem hz,indicator_of_notMem hh]
  · refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Ioo 0 t
    · rw [indicator_of_mem hs,← lintegral_indicator (timeSimplex_meas _ _)]
      refine lintegral_congr fun v => ?_
      by_cases hv : v ∈ timeSimplex n s
      · rw [indicator_of_mem (show (v,s) ∈ B from ⟨hs,hv⟩),indicator_of_mem hv]
      · rw [indicator_of_notMem (show (v,s) ∉ B from fun h => hv h.2),indicator_of_notMem hv]
    · simp [indicator,B,hs]

def nextTime (s : Fin n → ℝ) (t : ℝ) (i : Fin n) :=
  Fin.snoc (α := fun _ => ℝ) s t i.succ

theorem nextTime_last (s : Fin (n+1) → ℝ) (t : ℝ) :
    nextTime s t (Fin.last n) = t := by rw [nextTime,Fin.succ_last,Fin.snoc_last]

theorem nextTime_castSucc (s : Fin (n+1) → ℝ) (t : ℝ) (i : Fin n) :
    nextTime s t i.castSucc = nextTime (s ∘ Fin.castSucc) (s (Fin.last n)) i := by
  rw [nextTime,← Fin.castSucc_succ,Fin.snoc_castSucc,nextTime]
  change s i.succ = Fin.snoc (Fin.init s) _ _
  rw [Fin.snoc_init_self]

theorem nextTime_meas {a : E → ℝ} {v : E → Fin n → ℝ}
    (hv : Measurable v) (ha : Measurable a) (i : Fin n) :
    Measurable (fun x => nextTime (v x) (a x) i) := by
  unfold nextTime
  generalize i.succ = j
  cases j using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact ha
  | cast j => simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply _).comp hv

end BJ2026
