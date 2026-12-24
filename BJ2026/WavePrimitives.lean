module

public import BJ2026.SphereSymbol
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Differentiating the polynomial cross sections of a ball
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap Metric
open scoped RealInnerProductSpace ComplexConjugate Topology Real
variable {d n : ℕ} {t s a b r : ℝ} {f g : ℝ → ℂ} {φ : 𝓢(Space d,ℂ)}
  {x : Space d} {u : Space d → ℂ} {k : Space d → ℝ}

def chordMoment (n : ℕ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s in -t..t, (t^2-s^2)^n • f s

def mulSquare (f : ℝ → ℂ) (s : ℝ) := s^2 • f s

theorem mulSquare_continuous (hf : Continuous f) : Continuous (mulSquare f) :=
  (continuous_id.pow 2).smul hf

theorem chordMoment_zero (f : ℝ → ℂ) (t : ℝ) :
    chordMoment 0 f t = ∫ s in -t..t, f s := by simp [chordMoment]

theorem chordMoment_succ (hf : Continuous f) (n : ℕ) (t : ℝ) :
    chordMoment (n+1) f t = t^2 • chordMoment n f t - chordMoment n (mulSquare f) t := by
  have h₁ : Continuous (fun s => t^2 • ((t^2-s^2)^n • f s)) := by fun_prop
  have h₂ : Continuous (fun s => (t^2-s^2)^n • mulSquare f s) :=
    (show Continuous (fun s : ℝ => (t^2 - s^2)^n) by fun_prop).smul (mulSquare_continuous hf)
  rw [chordMoment,chordMoment,chordMoment,← intervalIntegral.integral_smul,
    ← intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
  congr 1
  funext s
  simp only [mulSquare,smul_smul,← sub_smul,pow_succ]
  congr 1
  ring

theorem chordMoment_deriv (hf : Continuous f) (t : ℝ) (n : ℕ) :
    HasDerivAt (chordMoment (n+1) f)
      ((2*((n:ℝ)+1)*t) • chordMoment n f t) t := by
  induction n generalizing f with
  | zero =>
    have h (g : ℝ → ℂ) (hg : Continuous g) :
        HasDerivAt (chordMoment 0 g) (g t+g (-t)) t := by
      rw [funext (chordMoment_zero g)]
      exact symmetric_derivative hg t
    have e := (((hasDerivAt_id' t).pow 2).smul (h f hf)).sub
      (h _ (mulSquare_continuous hf))
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,Pi.pow_apply,
      mulSquare,neg_sq,smul_add,add_sub_cancel_left] at e
    rw [funext (chordMoment_succ hf 0)]
    simpa only [Nat.cast_zero,zero_add,mul_one] using! e
  | succ n ih =>
    have e := (((hasDerivAt_id' t).pow 2).smul (ih hf)).sub (ih (mulSquare_continuous hf))
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,Pi.pow_apply] at e
    rw [funext (chordMoment_succ hf (n+1))]
    convert e using 1
    rw [chordMoment_succ hf n]
    push_cast
    module

end BJ2026
