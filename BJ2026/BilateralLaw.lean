module

public import BJ2026.BilateralExponent
public import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Example 2. The difference of independent Gamma increments
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology Real ComplexConjugate
open Complex
variable {a b c u t v θ σ w p : ℝ} {z : ℂ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}
  {d : ℕ} {ξ : Noise d P} {D : Set (ST d)}

theorem gammaValue_memLp (ha : 0 < a) (hb : 0 < b) (hw : 0 ≤ w) (hp : 0 < p)
    (hx : HasLaw X (gammaValue a b w) P) : MemLp X (ENNReal.ofReal p) P := by
  apply hx.memLp
  rcases hw.eq_or_lt with h | h
  · rw [gammaValue,ite_eq_left h.symm]
    exact memLp_dirac (by simp)
  rw [gammaValue,ite_eq_right h.ne',← moment_finite_iff hp measurable_id.aemeasurable,
    gammaAbsoluteMoment (mul_pos ha h) hb hp]
  exact ENNReal.ofReal_ne_top

variable [IsProbabilityMeasure P]

theorem bilateral_centered_moment (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hw : 0 ≤ w)
    (hx : HasLaw X (gammaValue a b w) P) (hy : HasLaw Y (gammaValue a c w) P)
    (t : ℝ) (hp : 0 < p) : moment P p (fun ω => X ω - Y ω - t) ≠ ∞ := by
  have h := ((gammaValue_memLp ha hb hw hp hx).sub
    (gammaValue_memLp ha hc hw hp hy)).sub (memLp_const t)
  exact (moment_finite_iff hp h.aemeasurable).mpr h

omit [IsProbabilityMeasure P] in
theorem charFun_map_negative (hy : AEMeasurable Y P) (u : ℝ) :
    charFun (P.map (-Y)) u = charFun (P.map Y) (-u) := by
  have h : Measurable (fun x : ℝ => -1 * x) := by fun_prop
  have he := h.aemeasurable.map_map_of_aemeasurable hy
  have e : P.map (-Y) = (P.map Y).map (fun x => -1*x) := by
    rw [he]
    simp [Function.comp_def]
    rfl
  rw [e,charFun_map_mul,neg_one_mul]

theorem bilateral_charFun (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hw : 0 ≤ w)
    (hx : HasLaw X (gammaValue a b w) P) (hy : HasLaw Y (gammaValue a c w) P)
    (hi : IndepFun X Y P) (u : ℝ) :
    charFun (P.map (fun ω => X ω - Y ω)) u =
      exp (w * rawExponent (bilateralMarks a b c) u) := by
  change charFun (P.map (X-Y)) u = _
  rw [sub_eq_add_neg,hi.neg_right.charFun_map_add_eq_mul hx.aemeasurable hy.aemeasurable.neg,
    Pi.mul_apply,charFun_map_negative hy.aemeasurable,hx.map_eq,hy.map_eq,
    gammaValue_exponent ha hb hw,gammaValue_exponent ha hc hw,
    bilateral_exponent ha hb hc,mul_add,exp_add]

theorem varianceGamma_exp (θ : ℝ) (hs : 0 < σ) (hv : 0 < v) (w u : ℝ) :
    exp (w * rawExponent (varianceGammaMarks θ σ v) u) =
      (1 - I*u*θ*v + (u:ℂ)^2 * (σ:ℂ)^2 * v/2)^(-(↑(w/v) : ℂ)) := by
  have hp : 0 < (1 - I*u*θ*v + (u:ℂ)^2 * (σ:ℂ)^2 * v/2).re := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_mul,
      ← ofReal_ofNat (n := 2),← Complex.ofReal_div]
    simp only [add_re,sub_re,one_re,mul_re,I_re,I_im,ofReal_im,ofReal_re]
    simp only [mul_zero,zero_mul,sub_zero]
    positivity
  rw [varianceGamma_exponent θ hs hv,cpow_def_of_ne_zero
    (slitPlane_ne_zero (mem_slitPlane_iff.mpr (.inl hp)))]
  push_cast
  congr 1
  ring

theorem varianceGamma_charFun (hs : 0 < σ) (hv : 0 < v) (hw : 0 ≤ w)
    (hx : HasLaw X (gammaValue (1/v) (1/(v*cPlus θ σ v)) w) P)
    (hy : HasLaw Y (gammaValue (1/v) (1/(v*cMinus θ σ v)) w) P)
    (hi : IndepFun X Y P) (u : ℝ) :
    charFun (P.map (fun ω => X ω - Y ω)) u =
      (1 - I*u*θ*v + (u:ℂ)^2 * (σ:ℂ)^2 * v/2)^(-(↑(w/v) : ℂ)) := by
  obtain ⟨hp,hn⟩ := rates_positive θ hs hv
  rw [← varianceGamma_exp θ hs hv,varianceGammaMarks]
  exact bilateral_charFun (by positivity) (by positivity) (by positivity) hw hx hy hi u

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {Z : Ω' → ℝ} {ζ : Noise d Q}

theorem varianceGamma_centered_law (hs : 0 < σ) (hv : 0 < v)
    (hw : ζ.White) (hν : ζ.ν = varianceGammaMarks θ σ v)
    (hz : ζ.BasisValue (Prod.fst ⁻¹' D) Z) (hm : MeasurableSet D) (hf : base d D ≠ ∞)
    (hx : HasLaw X (gammaValue (1/v) (1/(v*cPlus θ σ v)) ((base d).real D)) P)
    (hy : HasLaw Y (gammaValue (1/v) (1/(v*cMinus θ σ v)) ((base d).real D)) P)
    (hi : IndepFun X Y P) :
    Q.map Z = P.map (fun ω => X ω - Y ω - θ * (base d).real D) := by
  have hj : Integrable id ζ.ν := by
    rw [hν]
    exact first_integrable (varianceGammaMoments θ hs hv one_pos)
  have h₀ : 0 ≤ (base d).real D := measureReal_nonneg
  have hxy : AEMeasurable (fun ω => X ω - Y ω) P := hx.aemeasurable.sub hy.aemeasurable
  have : IsProbabilityMeasure (P.map (fun ω => X ω - Y ω)) :=
    (Measure.isProbabilityMeasure_map_iff hxy).mpr inferInstance
  have h := basis_centered_law (μ := P.map (fun ω => X ω - Y ω)) hw hj hz hm hf
    (fun u => by rw [hν,varianceGamma_charFun hs hv h₀ hx hy hi,varianceGamma_exp θ hs hv])
  rw [hν,varianceGamma_first θ hs hv,mul_comm _ θ,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) hxy] at h
  exact h

end BJ2026
