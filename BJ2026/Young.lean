module

public import BJ2026.YoungCost

/-!
# Proposition 5.5. Stochastic Young inequality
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


def weightedNorm (P : Measure Ω) (p β : ℝ) (Z : LevyIntegration.Field d Ω) :=
  ⨆ a : ST d, ⨆ _ : 0 ≤ a.1, expo (-β) a.1 * pnorm P p (pt Z a)

theorem weightedNorm_le :
    weightedNorm P p β Z ≤ C ↔ ∀ a : ST d, 0 ≤ a.1 →
      pnorm P p (pt Z a) ≤ C * expo β a.1 := by
  simp only [weightedNorm,iSup_le_iff,expo_le_iff]

theorem weightedNorm_bound (P : Measure Ω) (p β : ℝ) (Z : LevyIntegration.Field d Ω)
    (a : ST d) (ha : 0 ≤ a.1) :
    pnorm P p (pt Z a) ≤ weightedNorm P p β Z * expo β a.1 :=
  weightedNorm_le.mp le_rfl a ha

variable [IsSFiniteKernel G]

theorem Stochastic.young (hu : Stochastic ξ G κ Z U) (hw : ξ.White)
    (b : LinearData G κ) (hz : ξ.Predictable Z) (hp : 2 ≤ p)
    (hβ : 0 ≤ β) (hC : C ≠ ∞) (hμ : during a.1 ≤ μ)
    (h : ∀ u : ST d, u.1 ∈ Ioo 0 a.1 → pnorm P p (pt Z u) ≤ C * expo β u.1) :
    pnorm P p (pt U a) ≤ youngFactor ξ.ν G κ p μ β * (C * expo β a.1) := by
  have hp' : 0 < p := by linarith
  have he : weighted (lag G a) κ (fun s => C * expo β s) 2 ≠ ∞ := by
    rw [lag_exponential b (by norm_num)]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top hC (expo_fin _ _)))
      (laplace_finite (during_le _) (by positivity) (b.linear.finite _))
  refine le_trans ?_ (mul_le_mul_left (youngFactor_mono _ _ _ hp'.le _ hμ) _)
  rw [pnorm_le hp' (hu.meas hz b.meas a).aemeasurable,← lag_cost b hp']
  exact hu.moment hw b hz hp a (measurable_const.mul (expo_meas β)) h he

/-- The estimate applies also to a nonstationary input. Only its
measurable exponential envelope is used. -/
theorem stochasticYoung (hu : Stochastic ξ G κ Z U) (hw : ξ.White)
    (b : LinearData G κ) (hz : ξ.Predictable Z) (hp : 2 ≤ p)
    (hβ : 0 < β) (hn : weightedNorm P p β Z ≠ ∞) :
    weightedNorm P p β U ^ p ≤
      rosConstant ξ.ν p * youngCost G κ p dt β * weightedNorm P p β Z ^ p := by
  have h0 : 0 < p := by linarith
  rw [← youngFactor_pow h0,← ENNReal.mul_rpow_of_nonneg _ _ h0.le,
    ENNReal.rpow_le_rpow_iff h0,weightedNorm_le]
  intro a _
  rw [mul_assoc]
  exact hu.young hw b hz hp hβ.le hn (during_le a.1)
    (fun u h => weightedNorm_bound P p β Z u h.1.le)

theorem stochasticYoung_finite (hu : Stochastic ξ G κ Z U) (hw : ξ.White)
    (b : LinearData G κ) (hz : ξ.Predictable Z) (hp : 2 ≤ p)
    (hm : markMoment ξ.ν p ≠ ∞) (hβ : 0 < β) (ha : youngCost G κ p dt β ≠ ∞)
    (hn : weightedNorm P p β Z ≠ ∞) : weightedNorm P p β U ≠ ∞ := by
  have h0 : 0 < p := by linarith
  have hf := ENNReal.mul_ne_top (ENNReal.mul_ne_top (rosConstant_finite hw hp hm) ha)
    (ENNReal.rpow_ne_top_of_nonneg h0.le hn)
  have hh := ne_top_of_le_ne_top hf (stochasticYoung hu hw b hz hp hβ hn)
  exact fun e => hh (by rw [e,ENNReal.top_rpow_of_pos h0])

theorem drift_young [IsProbabilityMeasure P] (hz : Measurable Z) (hp : 1 ≤ p)
    (hμ : during a.1 ≤ μ) (h : ∀ u : ST d, u.1 ∈ Ioo 0 a.1 →
      pnorm P p (pt Z u) ≤ C * expo β u.1) :
    pnorm P p (pt (drift G Z) a) ≤ laplace μ β (mass G) * (C * expo β a.1) := by
  have hh := drift_bound (G := G) hp hz a (M := fun s => C * expo β s)
    (measurable_const.mul (expo_meas _)) h
  rw [drift_exponential,mul_comm] at hh
  exact hh.trans (mul_le_mul_left (laplace_mono hμ _ _) _)

end BJ2026
