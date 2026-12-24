module

public import BJ2026.Laplace

/-!
# The two terms in the weighted moment estimate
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


/-- For μ = dt this is A_{β,p}. We use the same expression on finite windows. -/
def youngCost (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) (p : ℝ) (μ : Measure ℝ)
    (β : ℝ) :=
  laplace μ (2*β) (kPower G κ 2) ^ (p/2) + laplace μ (p*β) (kPower G κ p)

def youngFactor (ν : Measure ℝ) (G : Kernel ℝ (Space d)) (κ : Space d → ℝ)
    (p : ℝ) (μ : Measure ℝ) (β : ℝ) :=
  (rosConstant ν p * youngCost G κ p μ β) ^ p⁻¹

theorem youngCost_mono (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) (hp : 0 ≤ p)
    (β : ℝ) (h : μ ≤ μ') :
    youngCost G κ p μ β ≤ youngCost G κ p μ' β :=
  add_le_add (ENNReal.rpow_le_rpow (laplace_mono h _ _) (by positivity)) (laplace_mono h _ _)

theorem youngCost_finite (b : LinearData G κ) (hp : 0 < p) (hg : LocMoment G κ p)
    (hβ : 0 ≤ β) (T : ℝ) : youngCost G κ p (during T) β ≠ ∞ :=
  ENNReal.add_ne_top.mpr
    ⟨ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (laplace_finite (during_le T) (by positivity) (b.linear.finite T)),
      laplace_finite (during_le T) (by positivity) (hg.finite T)⟩

theorem youngCost_components (hp : 0 < p) (h : youngCost G κ p μ α ≠ ∞) :
    laplace μ (2*α) (kPower G κ 2) ≠ ∞ ∧ laplace μ (p*α) (kPower G κ p) ≠ ∞ := by
  obtain ⟨h1,h2⟩ := ENNReal.add_ne_top.mp h
  exact ⟨fun he => h1 (by rw [he,ENNReal.top_rpow_of_pos (by positivity : 0 < p/2)]),h2⟩

theorem youngCost_decay [IsSFiniteKernel G] (hk : Measurable κ) (hp : 0 < p)
    (hm : μ ≤ dt) (h : youngCost G κ p μ α ≠ ∞) :
    Tendsto (youngCost G κ p μ) atTop (𝓝 0) := by
  obtain ⟨h1,h2⟩ := youngCost_components hp h
  have he (q : ℝ) (hq : 0 < q) : Tendsto (fun β : ℝ => q*β) atTop atTop :=
    Tendsto.const_mul_atTop hq tendsto_id
  have ha := (laplace_tendsto hm (kPower_meas G hk _) h1).comp (he 2 (by norm_num))
  have hb := (laplace_tendsto hm (kPower_meas G hk _) h2).comp (he p hp)
  have ht := (ha.ennrpow_const (p/2)).add hb
  rw [ENNReal.zero_rpow_of_pos (by positivity : 0 < p/2),add_zero] at ht
  exact ht

theorem youngFactor_finite (hw : ξ.White) (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞)
    (h : youngCost G κ p μ β ≠ ∞) : youngFactor ξ.ν G κ p μ β ≠ ∞ :=
  ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr (by linarith))
    (ENNReal.mul_ne_top (rosConstant_finite hw hp hm) h)

theorem youngFactor_decay [IsSFiniteKernel G] (hw : ξ.White) (hk : Measurable κ)
    (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞) (hμ : μ ≤ dt)
    (h : youngCost G κ p μ α ≠ ∞) :
    Tendsto (youngFactor ξ.ν G κ p μ) atTop (𝓝 0) := by
  have h0 : 0 < p := by linarith
  have ht := (en_mul_zero (rosConstant_finite hw hp hm)
    (youngCost_decay hk h0 hμ h)).ennrpow_const p⁻¹
  rw [ENNReal.zero_rpow_of_pos (by positivity : 0 < p⁻¹)] at ht
  exact ht

theorem youngFactor_pow (hp : 0 < p) (ν : Measure ℝ) (G : Kernel ℝ (Space d))
    (κ : Space d → ℝ) (μ : Measure ℝ) (β : ℝ) :
    youngFactor ν G κ p μ β ^ p = rosConstant ν p * youngCost G κ p μ β :=
  ENNReal.rpow_inv_rpow hp.ne' _

theorem youngFactor_mono (ν : Measure ℝ) (G : Kernel ℝ (Space d)) (κ : Space d → ℝ)
    (hp : 0 ≤ p) (β : ℝ) (h : μ ≤ μ') :
    youngFactor ν G κ p μ β ≤ youngFactor ν G κ p μ' β :=
  ENNReal.rpow_le_rpow (mul_le_mul_right (youngCost_mono G κ hp β h) _) (by positivity)

theorem lag_cost [IsSFiniteKernel G] (b : LinearData G κ) (hp : 0 < p)
    (ν : Measure ℝ) (a : ST d) (C : ℝ≥0∞) (β : ℝ) :
    rosConstant ν p * (weighted (lag G a) κ (fun s => C * expo β s) 2 ^ (p/2) +
      weighted (lag G a) κ (fun s => C * expo β s) p) =
      (youngFactor ν G κ p (during a.1) β * (C * expo β a.1)) ^ p := by
  rw [lag_exponential b (by norm_num),lag_exponential b hp,
    ENNReal.mul_rpow_of_nonneg (youngFactor ν G κ p (during a.1) β) _ hp.le,youngFactor_pow hp,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ p/2),
    ← ENNReal.rpow_mul,show (2:ℝ)*(p/2)=p by ring,← mul_add,youngCost]
  ac_rfl

end BJ2026
