module

public import BJ2026.Stochastic

/-!
# Positive exponential weights and Laplace integrals on a time window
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


variable {α : ℝ} {μ : Measure ℝ} {f : ℝ → ℝ≥0∞}

def expo (β t : ℝ) := ENNReal.ofReal (Real.exp (β*t))

theorem expo_meas (β : ℝ) : Measurable (expo β) :=
  (measurable_const.mul measurable_id).exp.ennreal_ofReal

theorem expo_pos (β t : ℝ) : 0 < expo β t :=
  ENNReal.ofReal_pos.mpr (Real.exp_pos _)

theorem expo_fin (β t : ℝ) : expo β t ≠ ∞ := ENNReal.ofReal_ne_top

theorem expo_zero (t : ℝ) : expo 0 t = 1 := by simp [expo]

theorem expo_add (α β t : ℝ) : expo (α+β) t = expo α t * expo β t := by
  rw [expo,expo,expo,add_mul,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem expo_sub (β t s : ℝ) : expo β (t-s) = expo β t * expo (-β) s := by
  rw [expo,expo,expo,mul_sub,sub_eq_add_neg,neg_mul,Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem expo_pow (hp : 0 ≤ p) (β t : ℝ) : expo β t ^ p = expo (p*β) t := by
  rw [expo,expo,ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hp,← Real.exp_mul,
    mul_comm _ p,mul_assoc]

theorem expo_mono (hβ : 0 ≤ β) : Monotone (expo β) :=
  fun _ _ h => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hβ))

theorem expo_mono_left (ht : 0 ≤ t) (h : α ≤ β) : expo α t ≤ expo β t :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h ht))

theorem one_le_expo (hβ : 0 ≤ β) (ht : 0 ≤ t) : 1 ≤ expo β t :=
  (expo_zero t).symm.le.trans (expo_mono_left ht hβ)

theorem expo_cancel (β t : ℝ) : expo (-β) t * expo β t = 1 := by
  rw [← expo_add,neg_add_cancel,expo_zero]

theorem expo_le_iff (x C : ℝ≥0∞) (β t : ℝ) :
    expo (-β) t * x ≤ C ↔ x ≤ C * expo β t := by
  rw [← ENNReal.mul_le_mul_iff_right (b := x) (expo_pos (-β) t).ne' (expo_fin (-β) t),
    mul_left_comm (expo (-β) t) C,expo_cancel,mul_one]

def laplace (μ : Measure ℝ) (β : ℝ) (f : ℝ → ℝ≥0∞) :=
  ∫⁻ r, expo (-β) r * f r ∂μ

theorem laplace_mono {ν : Measure ℝ} (h : μ ≤ ν) (β : ℝ) (f : ℝ → ℝ≥0∞) :
    laplace μ β f ≤ laplace ν β f := lintegral_mono' h le_rfl

theorem laplace_zero (μ : Measure ℝ) (f : ℝ → ℝ≥0∞) :
    laplace μ 0 f = ∫⁻ t, f t ∂μ := by simp [laplace,expo_zero]

theorem laplace_anti (hm : μ ≤ dt) (h : α ≤ β) (f : ℝ → ℝ≥0∞) :
    laplace μ β f ≤ laplace μ α f := by
  refine lintegral_mono_ae ?_
  filter_upwards [ae_mono hm (ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ))))] with t ht
  exact mul_le_mul_left (expo_mono_left (le_of_lt ht) (neg_le_neg h)) _

theorem laplace_finite (hm : μ ≤ dt) (hβ : 0 ≤ β) (hf : (∫⁻ t, f t ∂μ) ≠ ∞) :
    laplace μ β f ≠ ∞ :=
  ne_top_of_le_ne_top hf ((laplace_anti hm hβ f).trans_eq (laplace_zero μ f))

theorem expo_tendsto (ht : 0 < t) : Tendsto (fun β => expo (-β) t) atTop (𝓝 0) := by
  have h : Tendsto (fun β : ℝ => β*t) atTop atTop :=
    Tendsto.atTop_mul_const ht tendsto_id
  have hu := ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h))
  simpa only [Function.comp_def,expo,neg_mul,ENNReal.ofReal_zero] using hu

theorem laplace_tendsto (hm : μ ≤ dt) (hf : Measurable f) (h : laplace μ α f ≠ ∞) :
    Tendsto (fun β => laplace μ β f) atTop (𝓝 0) := by
  have pos : ∀ᵐ r ∂μ, 0 < r := ae_mono hm (ae_restrict_mem measurableSet_Ioi)
  have hfin : ∀ᵐ r ∂μ, f r ≠ ∞ := by
    filter_upwards [ae_lt_top ((expo_meas (-α)).mul hf) h] with r hr
    exact fun e => hr.ne (by simp [e,ENNReal.mul_top (expo_pos _ _).ne'])
  refine en_dominated_zero (f := fun β t => expo (-β) t * f t)
    (Eventually.of_forall fun _ => (expo_meas _).mul hf) h ?_ ?_
  · filter_upwards [eventually_ge_atTop α] with β hβ
    filter_upwards [pos] with t ht
    exact mul_le_mul_left (expo_mono_left ht.le (neg_le_neg hβ)) _
  · filter_upwards [pos,hfin] with t ht hft
    simpa only [mul_comm (f t)] using en_mul_zero hft (expo_tendsto ht)

theorem laplace_local (hm : μ ≤ dt) (hf : Measurable f) (h : (∫⁻ t, f t ∂μ) ≠ ∞) :
    Tendsto (fun β => laplace μ β f) atTop (𝓝 0) :=
  laplace_tendsto hm hf (α := 0) (by rwa [laplace_zero])

theorem lag_exponential [IsSFiniteKernel G] (b : LinearData G κ) (hp : 0 < p)
    (a : ST d) (C : ℝ≥0∞) (β : ℝ) :
    weighted (lag G a) κ (fun s => C * expo β s) p =
      (C * expo β a.1)^p * laplace (during a.1) (p*β) (kPower G κ p) := by
  rw [lag_weighted G b.meas b.even hp,laplace,
    ← lintegral_const_mul _ (show Measurable
      (fun t => expo (-(p*β)) t * kPower G κ p t) from (expo_meas _).mul (kPower_meas G b.meas _))]
  refine lintegral_congr fun r => ?_
  rw [expo_sub,← mul_assoc C,ENNReal.mul_rpow_of_nonneg _ _ hp.le,expo_pow hp.le,mul_neg,mul_assoc]

theorem drift_exponential (G : Kernel ℝ (Space d)) (t : ℝ) (C : ℝ≥0∞) (β : ℝ) :
    (∫⁻ r, (C * expo β (t-r)) * mass G r ∂during t) =
      (C * expo β t) * laplace (during t) β (mass G) := by
  rw [laplace,← lintegral_const_mul _ (show Measurable
    (fun r => expo (-β) r * mass G r) from (expo_meas _).mul (mass_meas G))]
  refine lintegral_congr fun r => ?_
  rw [expo_sub,← mul_assoc C,mul_assoc]

end BJ2026
