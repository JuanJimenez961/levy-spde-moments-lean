module

public import BJ2026.Weights

/-!
# Bounds for a Picard step and for the difference of two steps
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

variable {e : Equation} {V : LevyIntegration.Field d Ω} {L : ℝ≥0} {f : ℝ → ℝ} {D : ℝ≥0∞}


variable [IsSFiniteKernel G]

theorem WeightedOn.stochastic (h : WeightedOn P p β T Z C) (hw : ξ.White)
    (b : LinearData G κ) (hz : ξ.Predictable Z) (hp : 2 ≤ p) (hβ : 0 ≤ β)
    (hC : C ≠ ∞) (hμ : during T ≤ μ) (hu : Stochastic ξ G κ Z U) :
    WeightedOn P p β T U (youngFactor ξ.ν G κ p μ β * C) := by
  intro a ha
  rw [mul_assoc]
  exact (hu.young hw b hz hp hβ hC ((during_mono ha).trans hμ) (h.window ha)).trans
    (mul_le_mul_right (mul_le_mul_right (expo_mono hβ (le_max_left _ _)) _) _)

theorem WeightedOn.ordinary [IsProbabilityMeasure P] (h : WeightedOn P p β T Z C)
    (hz : Measurable Z) (hp : 1 ≤ p) (hβ : 0 ≤ β) (hμ : during T ≤ μ) :
    WeightedOn P p β T (drift G Z) (laplace μ β (mass G) * C) := by
  intro a ha
  rw [mul_assoc]
  exact (drift_young hz hp ((during_mono ha).trans hμ) (h.window ha)).trans
    (mul_le_mul_right (mul_le_mul_right (expo_mono hβ (le_max_left _ _)) _) _)

omit [IsSFiniteKernel G] in
theorem linear_growth_fin (L : ℝ≥0) (x : ℝ) (h : C ≠ ∞) :
    ‖x‖ₑ + L*C ≠ ∞ :=
  ENNReal.add_ne_top.mpr ⟨eNorm_ne_top,ENNReal.mul_ne_top ENNReal.coe_ne_top h⟩

theorem Step.affine (s : Step ξ G κ e Z Y) (hw : ξ.White) (b : LinearData G κ)
    (hz : ξ.Predictable Z) (hp : 2 ≤ p) (hβ : 0 ≤ β) (hμ : during T ≤ μ)
    (hC : C ≠ ∞) (h : WeightedOn P p β T Z C) :
    WeightedOn P p β T Y
      (intercept ξ.ν G κ e p μ β + contraction ξ.ν G κ e p μ β * C) := by
  let _ := ξ.isProbability
  obtain ⟨U,hu,he⟩ := s
  have hp' : 1 ≤ p := by linarith
  have hn := (h.comp hp' hβ hz.measurable e.noiseLip).stochastic hw b
    (predictable_comp hz e.noiseLip.continuous.measurable) hp hβ
    (linear_growth_fin _ _ hC) hμ hu
  have hd := (h.comp hp' hβ hz.measurable e.driftLip).ordinary (G := G)
    (e.driftLip.continuous.measurable.comp hz.measurable) hp' hβ hμ
  intro a ha
  rw [pnorm_congr p (he a)]
  refine (pnorm_add hp' _ _).trans ((add_le_add
    ((pnorm_add hp' _ _).trans (add_le_add (b := ‖e.η‖ₑ * expo β (max a.1 0)) ?_ (hn a ha))) (hd a ha)).trans_eq ?_)
  · exact (pnorm_const (P := P) (by linarith : 0 < p) e.η).le.trans
      (le_mul_of_one_le_right zero_le (one_le_expo hβ (le_max_right a.1 0)))
  · unfold intercept contraction
    ring

theorem Step.difference (s : Step ξ G κ e Z U) (s' : Step ξ G κ e Y V)
    (hw : ξ.White) (b : KernelData G κ) (hz : ξ.Predictable Z) (hy : ξ.Predictable Y)
    (hz' : BoundedP P 2 Z) (hy' : BoundedP P 2 Y) :
    ∃ W, Stochastic ξ G κ (e.σ ∘ Z - e.σ ∘ Y) W ∧ ∀ a : ST d,
      pt (U-V) a =ᵐ[P] pt W a + pt (drift G (e.b ∘ Z - e.b ∘ Y)) a := by
  let _ := ξ.isProbability
  obtain ⟨A,ha,hA⟩ := s
  obtain ⟨B,hb,hB⟩ := s'
  have σm := e.noiseLip.continuous.measurable
  have bm := e.driftLip.continuous.measurable
  have hp : (1:ℝ) ≤ 2 := by norm_num
  refine ⟨A-B,lag_sub hw b.toLinearData (predictable_comp hz σm)
    (hz'.comp hz.measurable hp e.noiseLip) (predictable_comp hy σm)
    (hy'.comp hy.measurable hp e.noiseLip) ha hb,fun a => ?_⟩
  have hd := drift_sub b (bm.comp hz.measurable) (hz'.comp hz.measurable hp e.driftLip)
    (bm.comp hy.measurable) (hy'.comp hy.measurable hp e.driftLip) a
  change (pt U a - pt V a) =ᵐ[P] (pt A a - pt B a) + _
  filter_upwards [hA a,hB a,hd] with ω h1 h2 h3
  simp only [Pi.sub_apply,Pi.add_apply,h1,h2,h3]
  ring

theorem Step.lip (s : Step ξ G κ e Z U) (s' : Step ξ G κ e Y V)
    (hw : ξ.White) (b : KernelData G κ) (hz : ξ.Predictable Z) (hy : ξ.Predictable Y)
    (hz' : BoundedP P 2 Z) (hy' : BoundedP P 2 Y) (hp : 2 ≤ p)
    (hβ : 0 ≤ β) (hμ : during T ≤ μ) (hC : C ≠ ∞) (h : WeightedOn P p β T (Z-Y) C) :
    WeightedOn P p β T (U-V) (contraction ξ.ν G κ e p μ β * C) := by
  let _ := ξ.isProbability
  obtain ⟨W,hW,he⟩ := s.difference s' hw b hz hy hz' hy'
  have hp' : 1 ≤ p := by linarith
  have σm := e.noiseLip.continuous.measurable
  have bm := e.driftLip.continuous.measurable
  have hn := (h.lip hz.measurable hy.measurable e.noiseLip).stochastic hw b.toLinearData
    ((predictable_comp hz σm).sub (predictable_comp hy σm)) hp hβ
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hC) hμ hW
  have hd := (h.lip hz.measurable hy.measurable e.driftLip).ordinary (G := G)
    ((bm.comp hz.measurable).sub (bm.comp hy.measurable)) hp' hβ hμ
  intro a ha
  rw [pnorm_congr p (he a)]
  refine (pnorm_add hp' _ _).trans ((add_le_add (hn a ha) (hd a ha)).trans_eq ?_)
  unfold contraction
  ring

end BJ2026
