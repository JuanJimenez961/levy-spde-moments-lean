module

public import BJ2026.WavePrimitives

/-!
# Iteration of the radial derivative and the odd double factorial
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

def radialDeriv (f : ℝ → ℂ) (t : ℝ) := t⁻¹ • deriv f t

def waveNormalizer (n : ℕ) : ℝ := Nat.doubleFactorial (2*n+1)

theorem waveNormalizer_pos (n : ℕ) : 0 < waveNormalizer n :=
  Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)

theorem radialDeriv_chord (hf : Continuous f) (n : ℕ) (c : ℝ)
    (he : ∀ t, 0 < t → g t = c • chordMoment n f t) (ht : 0 < t) :
    radialDeriv^[n] g t = (c * (Nat.doubleFactorial (2*n) : ℝ)) • chordMoment 0 f t := by
  induction n generalizing c g with
  | zero => simpa only [Function.iterate_zero_apply,show Nat.doubleFactorial (2*0) = 1 from rfl,
      Nat.cast_one,mul_one] using he _ ht
  | succ n ih =>
    have h (s) (hs : 0 < s) : radialDeriv g s =
        (c * (2*((n:ℝ)+1))) • chordMoment n f s := by
      have hd := (chordMoment_deriv hf s n).const_smul c
      have e : g =ᶠ[𝓝 s] c • chordMoment (n+1) f :=
        (lt_mem_nhds hs).mono fun r hr => he r hr
      rw [radialDeriv,e.deriv_eq,hd.deriv,smul_smul,smul_smul]
      congr 1
      field_simp
    rw [Function.iterate_succ_apply,ih _ h,show 2*(n+1) = 2*n+2 by omega,
      Nat.doubleFactorial_add_two]
    push_cast
    congr 1
    ring

theorem radialDeriv_monomial (n : ℕ) (c : ℝ) (z : ℂ)
    (he : ∀ t, 0 < t → g t = (c * t^(2*n+1)) • z) (ht : 0 < t) :
    radialDeriv^[n] g t = (c * waveNormalizer n * t) • z := by
  induction n generalizing c g with
  | zero =>
    rw [Function.iterate_zero_apply,he t ht,show waveNormalizer 0 = 1 by
      rw [waveNormalizer,show Nat.doubleFactorial (2*0+1) = 1 from rfl,Nat.cast_one]]
    simp
  | succ n ih =>
    have h (s) (hs : 0 < s) : radialDeriv g s =
        (c * ((2*(n+1)+1 : ℕ):ℝ) * s^(2*n+1)) • z := by
      have hd := (((hasDerivAt_id' s).pow (2*(n+1)+1)).const_mul c).smul_const z
      have e : g =ᶠ[𝓝 s] (fun r => (c * r^(2*(n+1)+1)) • z) :=
        (lt_mem_nhds hs).mono fun r hr => he r hr
      simp only [Pi.pow_apply,mul_one] at hd
      rw [radialDeriv,e.deriv_eq,hd.deriv,smul_smul]
      simp only [show 2*(n+1)+1-1 = (2*n+1)+1 by omega,pow_succ]
      congr 1
      field_simp
    rw [Function.iterate_succ_apply,ih _ h,waveNormalizer,waveNormalizer,
      show 2*(n+1)+1 = 2*n+1+2 by omega,Nat.doubleFactorial_add_two,Nat.cast_mul,mul_assoc c]

theorem chordNormalizer (n : ℕ) (c : ℝ)
    (he : ∀ t : ℝ, 0 < t → t^(2*n+1) • (1:ℂ) = c • chordMoment n (fun _ => 1) t) :
    c * (Nat.doubleFactorial (2*n):ℝ) * 2 = waveNormalizer n := by
  let F (t : ℝ) := t^(2*n+1) • (1:ℂ)
  have hp := radialDeriv_monomial (g := F) n 1 1 (fun _ _ => by simp [F]) zero_lt_one
  have hh := radialDeriv_chord continuous_const n c he zero_lt_one
  have eq := hh.symm.trans hp
  rw [chordMoment_zero,intervalIntegral.integral_const] at eq
  norm_num [Complex.real_smul] at eq
  apply Complex.ofReal_injective
  push_cast
  exact eq

theorem radialDeriv_normalized (hf : Continuous f) (n : ℕ) (c : ℝ)
    (he : ∀ t, 0 < t → g t = c • chordMoment n f t)
    (h₁ : ∀ t : ℝ, 0 < t → t^(2*n+1) • (1:ℂ) = c • chordMoment n (fun _ => 1) t)
    (ht : 0 < t) :
    (waveNormalizer n)⁻¹ • radialDeriv^[n] g t =
      (2:ℝ)⁻¹ • (∫ s in -t..t, f s) := by
  rw [radialDeriv_chord hf n c he ht,chordMoment_zero,smul_smul]
  congr 1
  have hp := waveNormalizer_pos n
  rw [inv_mul_eq_div,div_eq_iff hp.ne',mul_comm _ (waveNormalizer n),← chordNormalizer n c h₁]
  ring

end BJ2026
