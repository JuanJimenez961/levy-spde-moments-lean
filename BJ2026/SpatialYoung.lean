module

public import BJ2026.Lag
public import BJ2026.Energy

/-!
# Theorem 4.1(c). The L¹ convolution bound
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {f g k : Space d → ℝ≥0∞} {p q z a t : ℝ} {A B C : ℝ≥0∞}

/-- Positive majorant, also used for signed or complex input by taking norms. -/
def posConv (f k : Space d → ℝ≥0∞) (x : Space d) :=
  ∫⁻ y, f y * k (x-y)

theorem posConv_meas (hf : Measurable f) (hk : Measurable k) :
    Measurable (posConv f k) :=
  ((hf.comp measurable_snd).mul
    (hk.comp (measurable_fst.sub measurable_snd))).lintegral_prod_right'

theorem posConv_comm (f k : Space d → ℝ≥0∞) : posConv f k = posConv k f := by
  funext x
  rw [posConv,posConv,← lintegral_sub_left_eq_self _ x]
  simp only [sub_sub_cancel]
  exact lintegral_congr fun _ => mul_comm _ _

theorem posConv_mass (hf : Measurable f) (hk : Measurable k) :
    (∫⁻ x, posConv f k x) = (∫⁻ y, f y) * ∫⁻ w, k w := by
  have hm : Measurable (Function.uncurry fun x y => f y * k (x-y)) :=
    (hf.comp measurable_snd).mul (hk.comp (measurable_fst.sub measurable_snd))
  unfold posConv
  rw [lintegral_lintegral_swap hm.aemeasurable,← lintegral_mul_const _ hf]
  refine lintegral_congr fun y => ?_
  have hm' : Measurable (fun x => k (x-y)) := hk.comp (measurable_id.sub measurable_const)
  rw [lintegral_const_mul _ hm',lintegral_sub_right_eq_self]

def spatialNorm (p : ℝ) (f : Space d → ℝ≥0∞) := (∫⁻ x, f x ^ p) ^ p⁻¹

theorem spatialNorm_pow (hp : 0 < p) (f : Space d → ℝ≥0∞) :
    spatialNorm p f ^ p = ∫⁻ x, f x ^ p := ENNReal.rpow_inv_rpow hp.ne' _

theorem spatialNorm_mono (hp : 0 < p) (hfg : ∀ x, f x ≤ g x) :
    spatialNorm p f ≤ spatialNorm p g :=
  ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (hfg x) hp.le)
    (by positivity)

theorem spatialNorm_mul (hp : 0 < p) (hf : Measurable f) (A : ℝ≥0∞) :
    spatialNorm p (fun y => A * f y) = A * spatialNorm p f := by
  simp only [spatialNorm,ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul _ (hf.pow_const _),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),ENNReal.rpow_rpow_inv hp.ne']

theorem spatialYoung (hf : Measurable f) (hk : Measurable k) (hp : 1 ≤ p) :
    spatialNorm p (posConv f k) ≤ spatialNorm p f * ∫⁻ w, k w := by
  let F (b : Space d × Space d) := k b.2 * f (b.1-b.2)
  have hm : Measurable F :=
    (hk.comp measurable_snd).mul (hf.comp (measurable_fst.sub measurable_snd))
  have h0 := zero_lt_one.trans_le hp
  have H := ENNReal.rpow_le_rpow
    (minkowski_power (P := volume) (μ := volume) hp hm) (inv_pos.mpr h0).le
  rw [ENNReal.rpow_rpow_inv h0.ne'] at H
  rw [posConv_comm]
  refine H.trans_eq ?_
  rw [mul_comm,← lintegral_mul_const _ hk]
  apply lintegral_congr
  intro y
  change spatialNorm p (fun x => k y * f (x-y)) = _
  rw [spatialNorm_mul h0 (show Measurable (fun x => f (x-y)) from
    hf.comp (measurable_id.sub measurable_const))]
  unfold spatialNorm
  rw [lintegral_sub_right_eq_self (fun x => f x ^ p) y]

theorem young_L1 {κ u : Space d → ℝ} (hu : Measurable u) (hk : Measurable κ)
    (hp : 1 ≤ p) :
    spatialNorm p (fun x => ‖spConv κ volume u x‖ₑ) ≤
      spatialNorm p (fun x => ‖u x‖ₑ) * ∫⁻ w, ‖κ w‖ₑ := by
  refine le_trans (spatialNorm_mono (zero_lt_one.trans_le hp) ?_)
    (spatialYoung hu.eNorm hk.eNorm hp)
  intro x
  simpa only [spConv,posConv,eNorm_mul] using
    eNorm_integral_le_lintegral_eNorm (fun y => u y * κ (x-y))

variable {κ : Space d → ℝ} {G : Kernel ℝ (Space d)}

/-- Convolution with a finite spatial measure. -/
theorem kPower_mass (G : Kernel ℝ (Space d)) [IsSFiniteKernel G]
    (hk : Measurable κ) (hp : 1 ≤ p) (t : ℝ) :
    kPower G κ p t ≤ mass G t ^ p * moment volume p κ := by
  have hm : Measurable (fun b : Space d × Space d => ‖κ (b.1-b.2)‖ₑ) :=
    (hk.comp (measurable_fst.sub measurable_snd)).eNorm
  refine le_trans (minkowski_power (P := volume) (μ := G t) hp hm) ?_
  have he (y : Space d) : (∫⁻ w, ‖κ (w-y)‖ₑ ^ p) = moment volume p κ :=
    lintegral_sub_right_eq_self (fun w => ‖κ w‖ₑ ^ p) y
  have h0 := zero_lt_one.trans_le hp
  simp_rw [he]
  rw [lintegral_const,ENNReal.mul_rpow_of_nonneg _ _ h0.le,ENNReal.rpow_inv_rpow h0.ne',mul_comm]
  exact le_rfl

def spatialLaw (f : Space d → ℝ≥0∞) := volume.withDensity f

theorem kPower_density (hf : Measurable f) (hk : Measurable κ) (hg : G t = spatialLaw f) (p : ℝ) :
    kPower G κ p t = ∫⁻ x, posConv f (fun y => ‖κ y‖ₑ) x ^ p := by
  unfold kPower profile posConv
  simp only [hg,spatialLaw]
  refine lintegral_congr fun x => congrArg (· ^ p) ?_
  exact lintegral_withDensity_eq_lintegral_mul₀
    (f := f) hf.aemeasurable (hk.comp (measurable_const.sub measurable_id)).eNorm.aemeasurable

end BJ2026
