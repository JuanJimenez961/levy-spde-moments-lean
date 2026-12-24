module

public import BJ2026.FractionalEnergy
public import BJ2026.SpatialRepresentative

/-!
# The covariance of fractional Brownian increments
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap Metric
open scoped ComplexConjugate RealInnerProductSpace Topology Real
variable {a b c d s t r H : ℝ} {x : Space 1}

theorem intervalFT_hermitian (a b : ℝ) (x : Space 1) :
    intervalFT a b (-x) = conj (intervalFT a b x) := by
  have h (s : ℝ) : phase (linePoint s) (-x) = conj (phase (linePoint s) x) := by
    rw [phase_symm,phase_neg,phase_symm]
  simp only [intervalFT,intervalIntegral,h,integral_conj,map_sub]

theorem fractionalIncrement_hermitian (H a b : ℝ) (x : Space 1) :
    fractionalIncrement H a b (-x) = conj (fractionalIncrement H a b x) := by
  rw [fractionalIncrement,fractionalIncrement,intervalFT_hermitian,fractional_hermitian,map_mul]

theorem fractionalIncrement_append (H a b c : ℝ) (x : Space 1) :
    fractionalIncrement H a b x + fractionalIncrement H b c x = fractionalIncrement H a c x := by
  simp only [fractionalIncrement,← add_mul,intervalFT_append]

theorem increment_polarization (H a b c d : ℝ) (x : Space 1) :
    fractionalIncrement H a b x * conj (fractionalIncrement H c d x) +
      fractionalIncrement H c d x * conj (fractionalIncrement H a b x) =
      ↑(‖fractionalIncrement H b c x‖^2 + ‖fractionalIncrement H a d x‖^2 -
        ‖fractionalIncrement H a c x‖^2 - ‖fractionalIncrement H b d x‖^2 : ℝ) := by
  rw [← fractionalIncrement_append H a c d,← fractionalIncrement_append H a b c,
    ← fractionalIncrement_append H b c d]
  simp only [Complex.ofReal_sub,Complex.ofReal_add,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
    map_add]
  ring

def incrementCross (H a b c d : ℝ) (x : Space 1) :=
  fractionalIncrement H a b x * conj (fractionalIncrement H c d x)

theorem incrementCross_integrable (hp : 0 < H) (hh : H < 1) (a b c d : ℝ) :
    Integrable (incrementCross H a b c d) :=
  (fractionalIncrement_memLp hp hh a b).integrable_mul (fractionalIncrement_memLp hp hh c d).star

theorem incrementCross_symm (H a b c d : ℝ) :
    (∫ x, incrementCross H a b c d x) = ∫ x, incrementCross H c d a b x := by
  rw [← integral_neg_eq_self]
  simp only [incrementCross,fractionalIncrement_hermitian,starRingEnd_self_apply,mul_comm]

theorem fractional_energy_pair (hp : 0 < H) (hh : H < 1) (a b c d : ℝ) :
    2 * (∫ x, incrementCross H a b c d x) =
      ↑(incrementVariance H b c + incrementVariance H a d -
        incrementVariance H a c - incrementVariance H b d) := by
  rw [two_mul]
  conv_lhs => rhs; rw [incrementCross_symm]
  have hi := fractionalIncrement_integrable hp hh
  rw [← integral_add (incrementCross_integrable hp hh _ _ _ _)
    (incrementCross_integrable hp hh _ _ _ _)]
  simp only [incrementCross,increment_polarization,integral_complex_ofReal,incrementVariance]
  rw [integral_sub (by exact ((hi b c).add (hi a d)).sub (hi a c)) (hi b d),
    integral_sub (by exact (hi b c).add (hi a d)) (hi a c),integral_add (hi b c) (hi a d)]

def fractionalCovariance (H a b c d : ℝ) :=
  (|c-b|^(2*H) + |d-a|^(2*H) - |c-a|^(2*H) - |d-b|^(2*H)) / 2

theorem fractional_covariance (hp : 0 < H) (hh : H < 1) (a b c d : ℝ) :
    (∫ x, incrementCross H a b c d x) =
      ↑(incrementVariance H 0 1 * fractionalCovariance H a b c d : ℝ) := by
  have h := fractional_energy_pair hp hh a b c d
  rw [incrementVariance_formula hp b c,incrementVariance_formula hp a d,
    incrementVariance_formula hp a c,incrementVariance_formula hp b d] at h
  rw [← mul_right_inj' (two_ne_zero : (2:ℂ) ≠ 0),h,fractionalCovariance]
  push_cast
  ring

theorem fractional_spectral_covariance (hp : 0 < H) (hh : H < 1) (a b c d : ℝ) :
    (∫ x, intervalFT a b x * conj (intervalFT c d x) ∂spectralLaw (fractionalH H)) =
      ↑(incrementVariance H 0 1 * fractionalCovariance H a b c d : ℝ) := by
  rw [spectralLaw_integral (fractional_tempered hh).1,← fractional_covariance hp hh]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [incrementCross,fractionalIncrement,fractionalIncrement,map_mul,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  ring

end BJ2026
