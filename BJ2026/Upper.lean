module

public import BJ2026.Exponent

/-!
# Theorem 5.6. Exponential growth without drift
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


def Equation.noDrift (e : Equation) : Equation :=
  ⟨e.η,e.σ,fun _ => 0,e.Lσ,0,e.noiseLip,LipschitzWith.const _⟩

theorem Mild.noDrift (h : Mild ξ G κ e Z) (hb : e.b = 0) : Mild ξ G κ e.noDrift Z := by
  have h0 : e.noDrift.b = e.b := hb.symm
  refine ⟨h.pred,h.noise,?_,?_⟩
  · rw [h0]; exact h.ordinary
  · unfold Step
    rw [h0]
    exact h.equation

def admissibleRates (ν : Measure ℝ) (G : Kernel ℝ (Space d)) (κ : Space d → ℝ)
    (L : ℝ≥0) (p : ℝ) : Set ℝ :=
  {β | 0 < β ∧ youngCost G κ p dt β ≠ ∞ ∧
      (L:ℝ≥0∞)^p * rosConstant ν p * youngCost G κ p dt β < 1}

theorem contraction_iff (e : Equation) (hp : 0 < p) :
    contraction ν G κ e.noDrift p dt β < 1 ↔
      (e.Lσ:ℝ≥0∞)^p * rosConstant ν p * youngCost G κ p dt β < 1 := by
  change youngFactor ν G κ p dt β * e.Lσ + laplace dt β (mass G) * (↑(0:ℝ≥0) : ℝ≥0∞) < 1 ↔ _
  rw [ENNReal.coe_zero,mul_zero,add_zero,← ENNReal.rpow_lt_rpow_iff hp,
    ENNReal.one_rpow,ENNReal.mul_rpow_of_nonneg _ _ hp.le,youngFactor_pow hp,
    mul_comm _ ((e.Lσ:ℝ≥0∞)^p),mul_assoc]

theorem rates_eventually [IsSFiniteKernel G] (hw : ξ.White) (hk : Measurable κ)
    (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞) (L : ℝ≥0)
    (h : youngCost G κ p dt α ≠ ∞) :
    ∀ᶠ β in atTop, β ∈ admissibleRates ξ.ν G κ L p := by
  have h0 : 0 < p := by linarith
  have ht := youngCost_decay hk h0 le_rfl h
  have hh := en_mul_zero (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg h0.le (ENNReal.coe_ne_top (r := L)))
    (rosConstant_finite hw hp hm)) ht
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds ENNReal.zero_lt_top),
    hh.eventually (gt_mem_nhds zero_lt_one)] with β hb ha hc
  exact ⟨hb,ha.ne,hc⟩

theorem growth_inf {S : Set ℝ} (hs : S.Nonempty) (hp : 0 < p) {r : EReal}
    (h : ∀ β ∈ S, r ≤ ((p*β : ℝ) : EReal)) : r ≤ ((p*sInf S : ℝ) : EReal) := by
  by_contra! hh
  obtain ⟨a,ha,ha'⟩ := EReal.exists_between_coe_real hh
  have he : a/p ≤ sInf S := le_csInf hs fun β hβ => (div_le_iff₀' hp).mpr
    (EReal.coe_le_coe_iff.mp (ha'.le.trans (h β hβ)))
  exact (EReal.coe_lt_coe_iff.mp ha).not_ge ((div_le_iff₀' hp).mp he)

variable [IsSFiniteKernel G]

theorem Mild.weighted (h : Mild ξ G κ e Z) (hw : ξ.White) (b : KernelData G κ)
    (hz : UniformMoment P 2 Z) (hb : e.b = 0) (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞)
    (hβ : β ∈ admissibleRates ξ.ν G κ e.Lσ p) : weightedNorm P p β Z ≠ ∞ := by
  obtain ⟨hβ,ha,hc⟩ := hβ
  have h0 : 0 < p := by linarith
  obtain ⟨X,hx⟩ := picard_exists hw b e.noDrift
  have hi : intercept ξ.ν G κ e.noDrift p dt β ≠ ∞ := by
    simp only [intercept,Equation.noDrift,eNorm_zero,mul_zero,add_zero]
    exact ENNReal.add_ne_top.mpr ⟨eNorm_ne_top,ENNReal.mul_ne_top
      (youngFactor_finite hw hp hm ha) eNorm_ne_top⟩
  obtain ⟨C,hC,hu⟩ := hx.uniform hw b.toLinearData hp hβ.le hi ((contraction_iff e h0).mpr hc)
  refine ne_top_of_le_ne_top hC (weightedNorm_le.mpr (fun a ha => ?_))
  rw [pnorm_congr p ((h.noDrift hb).eq_limit hz hw b hx a)]
  simpa only [max_eq_left ha] using
    hx.pass_bound hw b h0 (hu a.1 (during_le _)) a le_rfl

/-- Equivalent to γ̄(p)/p ≤ inf B_p since p is strictly positive. -/
theorem upperExponent (hw : ξ.White) (b : KernelData G κ)
    (h : Mild ξ G κ e Z) (hz : UniformMoment P 2 Z) (hb : e.b = 0)
    (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞)
    (hs : (admissibleRates ξ.ν G κ e.Lσ p).Nonempty) (x : Space d) :
    lyapunov P p Z x ≤ ((p * sInf (admissibleRates ξ.ν G κ e.Lσ p) : ℝ) : EReal) :=
  growth_inf hs (by linarith) (fun _ hβ =>
    weighted_growth (by linarith) h.pred.measurable (h.weighted hw b hz hb hp hm hβ) x)

end BJ2026
