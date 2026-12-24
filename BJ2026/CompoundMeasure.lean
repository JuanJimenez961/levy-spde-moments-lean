module

public import BJ2026.Splitting
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Finite compound Poisson laws, including a zero intensity measure
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {μ ν : Measure ℝ} {g : ℝ → ℝ≥0∞} {p c : ℝ} {r : ℝ≥0∞}

/-- The n-fold convolution of a finite jump measure. No normalization by its mass. -/
def jumpPower (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n+1 => jumpPower μ n ∗ μ

instance jumpPower_finite [IsFiniteMeasure μ] (n : ℕ) : IsFiniteMeasure (jumpPower μ n) := by
  induction n with
  | zero => rw [jumpPower]; infer_instance
  | succ n ih => rw [jumpPower]; infer_instance

def poissonCoeff (n : ℕ) := ENNReal.ofReal (1 / (n.factorial:ℝ))

def jumpSeries (μ : Measure ℝ) :=
  Measure.sum fun n => poissonCoeff n • jumpPower μ n

def compoundLaw (μ : Measure ℝ) :=
  ENNReal.ofReal (Real.exp (-μ.real univ)) • jumpSeries μ

theorem poissonCoeff_sum (hr : r ≠ ∞) :
    (∑' n, poissonCoeff n * r^n) = ENNReal.ofReal (Real.exp r.toReal) := by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div,ENNReal.ofReal_tsum_of_nonneg
    (fun n => by positivity) (NormedSpace.expSeries_div_summable _)]
  apply tsum_congr
  intro n
  rw [poissonCoeff,div_eq_mul_inv,one_mul,ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hr,
    ENNReal.ofReal_inv_of_pos (by positivity),div_eq_mul_inv,mul_comm]

theorem jumpSeries_lintegral (μ : Measure ℝ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ x, g x ∂jumpSeries μ) =
      ∑' n, poissonCoeff n * ∫⁻ x, g x ∂jumpPower μ n := by
  simp only [jumpSeries,lintegral_sum_measure,lintegral_smul_measure,smul_eq_mul]

variable [IsFiniteMeasure μ]

theorem jumpPower_product (hm : Measurable g) (h₀ : g 0 = 1)
    (hg : ∀ x y, g (x+y) = g x * g y) (n : ℕ) :
    (∫⁻ x, g x ∂jumpPower μ n) = (∫⁻ x, g x ∂μ)^n := by
  induction n with
  | zero => rw [jumpPower,lintegral_dirac,h₀,pow_zero]
  | succ n ih =>
    rw [jumpPower,Measure.lintegral_conv hm]
    simp_rw [hg,lintegral_const_mul _ hm]
    rw [lintegral_mul_const _ hm,ih,pow_succ]

theorem jumpSeries_product (hm : Measurable g) (h₀ : g 0 = 1)
    (hg : ∀ x y, g (x+y) = g x * g y) (hi : (∫⁻ x, g x ∂μ) ≠ ∞) :
    (∫⁻ x, g x ∂jumpSeries μ) = ENNReal.ofReal (Real.exp (∫⁻ x, g x ∂μ).toReal) := by
  rw [jumpSeries_lintegral,← poissonCoeff_sum hi]
  exact tsum_congr fun n => congrArg _ (jumpPower_product hm h₀ hg n)

theorem jumpSeries_mass (μ : Measure ℝ) [IsFiniteMeasure μ] :
    jumpSeries μ univ = ENNReal.ofReal (Real.exp (μ.real univ)) := by
  simpa only [lintegral_const,one_mul,measureReal_def] using jumpSeries_product (μ := μ)
    (measurable_const (a := (1:ℝ≥0∞))) rfl (by simp) (by simp)

instance jumpSeries_finite : IsFiniteMeasure (jumpSeries μ) :=
  ⟨by rw [jumpSeries_mass]; exact ENNReal.ofReal_lt_top⟩

instance compoundLaw_probability : IsProbabilityMeasure (compoundLaw μ) := by
  constructor
  rw [compoundLaw,smul_apply,smul_eq_mul,jumpSeries_mass,← ENNReal.ofReal_mul
    (Real.exp_pos _).le,← Real.exp_add,neg_add_cancel,Real.exp_zero,ENNReal.ofReal_one]

theorem compoundLaw_product (hm : Measurable g) (h₀ : g 0 = 1)
    (hg : ∀ x y, g (x+y) = g x * g y) (hi : (∫⁻ x, g x ∂μ) ≠ ∞) :
    (∫⁻ x, g x ∂compoundLaw μ) =
      ENNReal.ofReal (Real.exp ((∫⁻ x, g x ∂μ).toReal - μ.real univ)) := by
  rw [compoundLaw,lintegral_smul_measure,smul_eq_mul,jumpSeries_product hm h₀ hg hi,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,neg_add_eq_sub]

end BJ2026
