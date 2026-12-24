module

public import BJ2026.IncrementCriterion
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import LevyIntegration.Variance.Process

/-!
# Independent increments of the white noise paired with a spatial test
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {f g : Space d → ℝ} {X Y : ℝ≥0 → Ω → ℝ} {s t u v : ℝ≥0} {r : ℝ}

def intervalTest (s t : ℝ≥0) (f : Space d → ℝ) (z : ST d) :=
  (Ioc (s:ℝ) (t:ℝ)).indicator (fun _ => f z.2) z.1

theorem intervalTest_meas (hf : Measurable f) (s t : ℝ≥0) :
    Measurable (intervalTest s t f) := by
  change Measurable ((Prod.fst ⁻¹' Ioc (s:ℝ) (t:ℝ) : Set (ST d)).indicator (f ∘ Prod.snd))
  exact (hf.comp measurable_snd).indicator (measurable_fst measurableSet_Ioc)

theorem intervalTest_mem (hf : Measurable f) (hl : MemLp f 2 volume) (s t : ℝ≥0) :
    MemLp (intervalTest s t f) 2 (base d) := by
  have hi : Integrable ((Ioc (s:ℝ) (t:ℝ)).indicator (fun _ => (1:ℝ)))
      (volume.restrict (Ioi 0)) :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const measure_Ioc_lt_top.ne)).restrict
  apply (memLp_two_iff_integrable_sq (intervalTest_meas hf s t).aestronglyMeasurable).mpr
  refine (hi.mul_prod hl.integrable_sq).congr (ae_of_all _ fun z => ?_)
  by_cases hz : z.1 ∈ Ioc (s:ℝ) (t:ℝ) <;> simp [intervalTest,hz,indicator]

theorem TestIntegral.atTimeTest (hx : TestIntegral ξ f X) (t : ℝ≥0) :
    WhiteTest ξ (intervalTest 0 t f) (X t) :=
  ⟨intervalTest_meas hx.meas _ _,intervalTest_mem hx.meas hx.mem _ _,hx.proc t⟩

theorem TestIntegral.increment (hx : TestIntegral ξ f X) (hst : s ≤ t) :
    WhiteTest ξ (intervalTest s t f) (fun ω => X t ω - X s ω) := by
  have e : (fun z => intervalTest 0 t f z + (-1) * intervalTest 0 s f z) =
      intervalTest s t f := by
    funext z
    have hs := s.coe_nonneg
    have ht : (s:ℝ) ≤ (t:ℝ) := hst
    simp only [intervalTest,indicator,mem_Ioc,NNReal.coe_zero,neg_one_mul]
    split_ifs <;> simp
    all_goals grind
  have hi := (hx.atTimeTest t).add ((hx.atTimeTest s).smul (-1))
  rw [e] at hi
  simpa only [neg_one_mul,sub_eq_add_neg] using! hi

theorem TestIntegral.independent (hx : TestIntegral ξ f X) : HasIndepIncrements X P := by
  intro n w hw
  let G (i : Fin n) := intervalTest (w i.castSucc) (w i.succ) f
  have hi (i : Fin n) := hx.increment (hw (Fin.castSucc_lt_succ (i := i)).le)
  have hd {i j : Fin n} (h : i < j) (z : ST d) : G i z = 0 ∨ G j z = 0 := by
    by_cases hz : z.1 ≤ (w i.succ:ℝ)
    · right
      unfold G intervalTest
      apply indicator_of_notMem
      intro hj
      exact hj.1.not_ge (hz.trans
        (show (w i.succ:ℝ) ≤ (w j.castSucc:ℝ) from hw (Fin.succ_le_castSucc_iff.mpr h)))
    left
    unfold G intervalTest
    apply indicator_of_notMem
    exact fun hi => hz hi.2
  apply LevyIntegration.Noise.IsIntegral.iIndepFun (ξ := ξ) (f := G)
    (fun i => (hi i).eval) (fun i => (hi i).meas)
  intro i j hij z
  rcases lt_or_gt_of_ne hij with h|h
  · exact hd h z
  exact (hd h z).symm

end BJ2026
