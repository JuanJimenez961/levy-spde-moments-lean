module

public import BJ2026.Mild
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-!
# Upper Lyapunov exponents, including moments equal to zero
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


variable {F H : ℝ → ℝ≥0∞}

/-- We keep minus and plus infinity. In particular log 0 = ⊥. -/
def scaledLog (F : ℝ → ℝ≥0∞) (t : ℝ) : EReal := (t⁻¹ : ℝ) * (F t).log

def growthRate (F : ℝ → ℝ≥0∞) := limsup (scaledLog F) atTop

def lyapunov (P : Measure Ω) (p : ℝ) (Z : LevyIntegration.Field d Ω) (x : Space d) :=
  growthRate (fun t => moment P p (pt Z (t,x)))

def WeaklyIntermittent (P : Measure Ω) (Z : LevyIntegration.Field d Ω) :=
  ∀ x, 0 < lyapunov P 2 Z x ∧ ∀ p, 2 ≤ p → lyapunov P p Z x < ⊤

theorem scaledLog_eq (F : ℝ → ℝ≥0∞) (t : ℝ) : scaledLog F t = (F t ^ t⁻¹).log :=
  ENNReal.log_rpow.symm

theorem scaledLog_exp (α : ℝ) (ht : 0 < t) : scaledLog (expo α) t = (α:EReal) := by
  rw [scaledLog_eq,expo_pow (inv_nonneg.mpr ht.le),expo,ENNReal.log_ofReal,
    ite_eq_right (Real.exp_pos _).not_ge,Real.log_exp]
  congr 1
  field_simp

theorem scaledLog_le (ht : 0 < t) :
    scaledLog F t ≤ (α:EReal) ↔ F t ≤ expo α t := by
  conv_lhs => rhs; rw [← scaledLog_exp α ht]
  rw [scaledLog_eq,scaledLog_eq,ENNReal.log_strictMono.le_iff_le,
    ENNReal.rpow_le_rpow_iff (inv_pos.mpr ht)]

theorem scaledLog_lt (ht : 0 < t) :
    scaledLog F t < (α:EReal) ↔ F t < expo α t := by
  conv_lhs => rhs; rw [← scaledLog_exp α ht]
  rw [scaledLog_eq,scaledLog_eq,ENNReal.log_strictMono.lt_iff_lt,
    ENNReal.rpow_lt_rpow_iff (inv_pos.mpr ht)]

theorem growth_zero (h : ∀ᶠ t in atTop, F t = 0) : growthRate F = ⊥ := by
  refine bot_unique (limsup_le_of_le (h := ?_))
  filter_upwards [h,eventually_gt_atTop 0] with t ht ht'
  rw [scaledLog_eq,ht,ENNReal.zero_rpow_of_pos (inv_pos.mpr ht'),ENNReal.log_zero]

theorem growth_mono (h : ∀ᶠ t in atTop, F t ≤ H t) : growthRate F ≤ growthRate H := by
  refine limsup_le_limsup ?_
  filter_upwards [h,eventually_gt_atTop 0] with t ht ht'
  rw [scaledLog_eq,scaledLog_eq]
  exact ENNReal.log_monotone (ENNReal.rpow_le_rpow ht (inv_pos.mpr ht').le)

theorem growth_eventually (h : growthRate F < (α:EReal)) :
    ∀ᶠ t in atTop, F t < expo α t := by
  filter_upwards [eventually_lt_of_limsup_lt h,eventually_gt_atTop 0] with t ht ht'
  exact (scaledLog_lt ht').mp ht

theorem growth_le (hC : C ≠ ∞) (h : ∀ᶠ t in atTop, F t ≤ C * expo α t) :
    growthRate F ≤ (α:EReal) := by
  by_contra! hh
  obtain ⟨r,hr,hr'⟩ := EReal.exists_between_coe_real hh
  have hd := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr)
  have hlim : Tendsto (expo (r-α)) atTop (𝓝 ∞) :=
    ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop hd tendsto_id))
  apply hr'.not_ge
  refine limsup_le_of_le (h := ?_)
  filter_upwards [h,hlim.eventually (lt_mem_nhds (lt_top_iff_ne_top.mpr hC)),
    eventually_gt_atTop 0] with t ht hc ht'
  rw [scaledLog_le ht']
  exact ht.trans ((mul_le_mul_left hc.le _).trans_eq (by rw [← expo_add,sub_add_cancel]))

theorem weighted_growth (hp : 0 < p) (hz : Measurable Z)
    (hn : weightedNorm P p β Z ≠ ∞) (x : Space d) :
    lyapunov P p Z x ≤ ((p*β : ℝ) : EReal) := by
  refine growth_le (ENNReal.rpow_ne_top_of_nonneg hp.le hn) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have h := (pnorm_le hp (pt_meas hz _).aemeasurable).mp
    (weightedNorm_bound P p β Z (t,x) ht)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hp.le,expo_pow hp.le] at h

theorem weighted_growth_zero (hp : 0 < p) (hz : Measurable Z)
    (hn : weightedNorm P p β Z = 0) (x : Space d) : lyapunov P p Z x = ⊥ := by
  apply growth_zero
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have h := (pnorm_le hp (pt_meas hz _).aemeasurable).mp
    (weightedNorm_bound P p β Z (t,x) ht)
  rw [hn,zero_mul,ENNReal.zero_rpow_of_pos hp] at h
  exact le_zero_iff.mp h

end BJ2026
