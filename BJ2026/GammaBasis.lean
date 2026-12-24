module

public import BJ2026.GammaExponent

/-!
# Example 1. Gamma increments and the centered Lévy basis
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

/-- The Gamma law of an increment, including the null set. -/
def gammaValue (a b w : ℝ) : Measure ℝ :=
  if w = 0 then Measure.dirac 0 else gammaMeasure (a*w) b

theorem gammaValue_probability (ha : 0 < a) (hb : 0 < b) (hw : 0 ≤ w) :
    IsProbabilityMeasure (gammaValue a b w) := by
  rcases hw.eq_or_lt with h | h
  · rw [gammaValue,ite_eq_left h.symm]
    infer_instance
  rw [gammaValue,ite_eq_right h.ne']
  exact isProbabilityMeasure_gammaMeasure (mul_pos ha h) hb

theorem gammaValue_charFun (ha : 0 < a) (hb : 0 < b) (hw : 0 ≤ w) (u : ℝ) :
    charFun (gammaValue a b w) u = (1-I*u/b)^(-(↑(a*w) : ℂ)) := by
  rcases hw.eq_or_lt with h | h
  · simp [gammaValue,← h,charFun_dirac]
  rw [gammaValue,ite_eq_right h.ne',gamma_charFun (mul_pos ha h) hb]

theorem gammaValue_exponent (ha : 0 < a) (hb : 0 < b) (hw : 0 ≤ w) (u : ℝ) :
    charFun (gammaValue a b w) u = exp (w * rawExponent (gammaMarks a b) u) := by
  have hne := slitPlane_ne_zero (mem_slitPlane_iff.mpr (.inl (gamma_right_half b u)))
  rw [gammaValue_charFun ha hb hw,cpow_def_of_ne_zero hne,gamma_raw_exponent ha hb,ofReal_mul]
  congr 1
  ring

theorem gammaValue_integral (ha : 0 < a) (hb : 0 < b) (hw : 0 ≤ w) (u : ℝ) :
    charFun (gammaValue a b w) u =
      exp (↑(a*w) * ∫ x in Ioi (0:ℝ), (LevyIntegration.phase u x - 1) *
        ↑(Real.exp (-(b*x))) / x) := by
  rw [gammaValue_exponent ha hb hw,rawExponent,gamma_mark_integral ha]
  congr 1
  rw [← integral_const_mul,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  push_cast
  ring

variable [IsProbabilityMeasure P]

/-- The law with the uncompensated exponent, translated by the compensator,
gives exactly the basis value with the library's truncation convention. -/
theorem basis_centered_law {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hw : ξ.White) (hi : Integrable id ξ.ν)
    (hy : ξ.BasisValue (Prod.fst ⁻¹' D) Y) (hm : MeasurableSet D) (hf : base d D ≠ ∞)
    (hμ : ∀ u, charFun μ u = exp ((base d).real D * rawExponent ξ.ν u)) :
    P.map Y = μ.map (fun x => x - (base d).real D * ∫ z, z ∂ξ.ν) := by
  apply Measure.ext_of_charFun
  funext u
  simp only [sub_eq_add_neg]
  rw [hy.charFun hm hf,charFun_map_add_const,hμ,centered_exponent hw hi,real_smul,
    Real.inner_apply,← exp_add]
  push_cast
  congr 1
  ring

theorem gamma_centered_law (ha : 0 < a) (hb : 0 < b) (hw : ξ.White)
    (hν : ξ.ν = gammaMarks a b) (hy : ξ.BasisValue (Prod.fst ⁻¹' D) Y)
    (hm : MeasurableSet D) (hf : base d D ≠ ∞) :
    P.map Y = (gammaValue a b ((base d).real D)).map
      (fun x => x - a * (base d).real D / b) := by
  have h₀ : 0 ≤ (base d).real D := measureReal_nonneg
  have := gammaValue_probability ha hb h₀
  have hi : Integrable id ξ.ν := hν.symm ▸ gamma_mark_integrable ha hb
  have h := basis_centered_law (μ := gammaValue a b ((base d).real D))
    hw hi hy hm hf (fun u => by rw [hν,gammaValue_exponent ha hb h₀])
  rw [hν,gamma_mark_first ha hb,← mul_div_assoc,mul_comm _ a] at h
  exact h

end BJ2026
