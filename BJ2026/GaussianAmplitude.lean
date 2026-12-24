module

public import BJ2026.GaussianScaling
public import BJ2026.ScaledColor
public import BJ2026.GaussianFamily
public import BJ2026.Exponent

/-!
# Theorem 7.7. Covariance of the rescaled noise and the initial factor in the logarithm
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace Topology
variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {w : GaussianWhite d P} {Z Y : LevyIntegration.Field d Ω}
    {G : Kernel ℝ (Space d)} {κ k : Space d → ℝ} {h : Space d → ℂ}
    {a : ST d} {θ η : ℝ} {f g : ST d → ℝ}

open scoped ContDiff ComplexConjugate

theorem realSection_scale (κ : Space d → ℝ) (c : ℝ) (f : ST d → ℝ) :
    realSection (c • κ) f = c • realSection κ f := by
  funext z
  simp only [realSection,spConv,Pi.smul_apply,smul_eq_mul,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)

theorem GaussianWhite.coloredEval_scale (w : GaussianWhite d P) (A : A1 κ h k)
    (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) (θ : ℝ) :
    w.coloredEval (θ • κ) f = θ • w.coloredEval κ f := by
  let _ := w.probability
  rw [coloredEval,whiteEval,realSection_scale,coloredEval,whiteEval]
  exact w.walsh_smul ((realSection_square A hf cf).comp_measurePreserving measurePreserving_fst) θ

theorem GaussianWhite.scaled_pair (w : GaussianWhite d P) (A : A1 κ h k)
    (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (cg : HasCompactSupport g) (θ : ℝ) :
    (↑(∫ o, (θ • w.coloredEval κ f : Lp ℝ 2 P) o * (θ • w.coloredEval κ g : Lp ℝ 2 P) o ∂P) : ℂ) =
      ∫ t, ∫ x, spaceFT (realToComplex f) (t,x) * conj (spaceFT (realToComplex g) (t,x))
        ∂(ENNReal.ofReal (θ^2) • spectralLaw h) ∂dt := by
  rw [← w.coloredEval_scale A hf cf,← w.coloredEval_scale A hg cg,
    ← spectralLaw_amplitude]
  exact w.coloredEval_pair (A.amplitude θ) hf cf hg cg

variable [IsSFiniteKernel G]

theorem GaussianSolution.initial_moment (s : GaussianSolution w G κ η θ Z)
    (u : GaussianSolution w G κ 1 θ Y) (b : KernelData G κ) (a : ST d) :
    moment P 2 (pt Z a) = ENNReal.ofReal (η^2) * moment P 2 (pt Y a) := by
  rw [moment,moment,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [s.unit_data u b a] with z he
  rw [he,Pi.smul_apply,eNorm_smul,ENNReal.rpow_two,mul_pow,ENNReal.rpow_two,ofReal_sq]

theorem GaussianSolution.initial_log (s : GaussianSolution w G κ η θ Z)
    (u : GaussianSolution w G κ 1 θ Y) (b : KernelData G κ) (hη : η ≠ 0)
    {t : ℝ} (ht : 0 < t) (x : Space d) :
    scaledLog (fun r => moment P 2 (pt Z (r,x))) t =
      (↑(Real.log (η^2) / t) : EReal) + scaledLog (fun r => moment P 2 (pt Y (r,x))) t := by
  have h : 0 < η^2 := sq_pos_of_ne_zero hη
  rw [scaledLog_eq,s.initial_moment u b,ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.log_mul_add,scaledLog_eq,ENNReal.log_rpow,
    ENNReal.log_pos_real (ENNReal.ofReal_pos.mpr h).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal h.le,div_eq_inv_mul,EReal.coe_mul]

theorem initial_log_vanishes (η : ℝ) :
    Tendsto (fun t : ℝ => (↑(Real.log (η^2) / t) : EReal)) atTop (𝓝 0) := by
  simp_rw [div_eq_inv_mul]
  rw [← EReal.coe_zero]
  apply EReal.tendsto_coe.mpr
  simpa only [zero_mul] using
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const (Real.log (η^2))

end BJ2026
