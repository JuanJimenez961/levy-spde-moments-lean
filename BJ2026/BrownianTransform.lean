module

public import BJ2026.IndependentClock
public import BJ2026.Splitting

/-!
# The Gamma time change with drift θ and diffusion coefficient σ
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

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
  {B : ℝ≥0 → Ω → ℝ} {W : ℝ≥0 → Ω' → ℝ}

def brownianExponent (θ σ u : ℝ) : ℂ := I*u*θ - (u:ℂ)^2 * (σ:ℂ)^2 / 2

theorem brownianExponent_nonpos (θ σ u : ℝ) : (brownianExponent θ σ u).re ≤ 0 := by
  rw [brownianExponent,← ofReal_pow,← ofReal_pow,← ofReal_mul,← ofReal_ofNat (n := 2),
    ← ofReal_div]
  simp only [sub_re,mul_re,I_re,I_im,ofReal_re,ofReal_im,zero_mul,mul_zero,sub_zero]
  exact sub_nonpos.mpr (by positivity)

theorem gammaValue_mgf (ha : 0 < a) (hb : 0 < b) (hw : 0 ≤ w) (hz : z.re < b) :
    complexMGF id (gammaValue a b w) z = (1-z/b)^(-(↑(a*w):ℂ)) := by
  rcases hw.eq_or_lt with h | h
  · simp [gammaValue,← h,complexMGF]
  rw [gammaValue,ite_eq_right h.ne',gamma_complexMGF (mul_pos ha h) hb hz]

theorem gammaValue_nonnegative (a b w : ℝ) : ∀ᵐ x ∂gammaValue a b w, 0 ≤ x := by
  by_cases hw : w = 0
  · simp [gammaValue,hw]
  rw [gammaValue,ite_eq_right hw]
  exact gamma_nonnegative _ _

theorem gammaValue_positive (a b : ℝ) (hw : 0 < w) : ∀ᵐ x ∂gammaValue a b w, 0 < x := by
  rw [gammaValue,ite_eq_right hw.ne']
  have h : ∀ᵐ x ∂gammaMeasure (a*w) b, x ≠ 0 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_iff.mpr (by simp))
  filter_upwards [gamma_nonnegative (a*w) b,h] with x hx hn
  exact lt_of_le_of_ne hx (Ne.symm hn)

theorem timeChange_phase (hw : IsPreBrownianReal W Q) (θ σ u : ℝ) (ht : 0 ≤ t) :
    (∫ q, LevyIntegration.phase u (timeChange W θ σ t q) ∂Q) =
      exp (brownianExponent θ σ u * t) := by
  have e (x : ℝ) : LevyIntegration.phase u (σ*x) = LevyIntegration.phase (σ*u) x := by
    unfold LevyIntegration.phase
    rw [mul_comm σ x,mul_assoc]
  simp only [timeChange,LevyIntegration.phase_add,e]
  rw [integral_const_mul,← charFun_phase (hw.aemeasurable _),
    (hw.hasLaw_eval _).map_eq,charFun_gaussianReal,Real.coe_toNNReal _ ht,
    LevyIntegration.phase,← exp_add,brownianExponent]
  push_cast
  congr 1
  ring

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem productChange_transform (hB : IsBrownianReal W Q)
    (hx : HasLaw X (gammaValue a b w) P) (θ σ u : ℝ) :
    charFun ((P.prod Q).map (productChange W θ σ X)) u =
      complexMGF id (gammaValue a b w) (brownianExponent θ σ u) := by
  have hm := productChange_meas hB hx.aemeasurable θ σ
  have hi : Integrable (fun q => LevyIntegration.phase u (productChange W θ σ X q))
      (P.prod Q) := by
    apply (integrable_const (1:ℝ)).mono'
      (((LevyIntegration.phase_continuous u).measurable.comp_aemeasurable hm).aestronglyMeasurable)
    simp
  have hp : ∀ᵐ ω ∂P, 0 ≤ X ω :=
    (hx.ae_iff (p := fun x => 0 ≤ x) (by fun_prop)).mpr (gammaValue_nonnegative _ _ _)
  rw [charFun_phase hm,integral_prod _ hi,complexMGF,← hx.map_eq,
    integral_map hx.aemeasurable (by fun_prop)]
  apply integral_congr_ae
  filter_upwards [hp] with ω hω
  exact timeChange_phase hB.toIsPreBrownianReal θ σ u hω

theorem gamma_clock_charFun (hB : IsBrownianReal W Q) (hv : 0 < v) (hw : 0 ≤ w)
    (hx : HasLaw X (gammaValue (1/v) (1/v) w) P) (θ σ u : ℝ) :
    charFun ((P.prod Q).map (productChange W θ σ X)) u =
      (1 - I*u*θ*v + (u:ℂ)^2 * (σ:ℂ)^2 * v/2)^(-(↑(w/v) : ℂ)) := by
  have hp : 0 < 1/v := by positivity
  rw [productChange_transform hB hx,gammaValue_mgf hp hp hw
    (lt_of_le_of_lt (brownianExponent_nonpos _ _ _) hp),brownianExponent]
  push_cast
  simp only [one_div,div_inv_eq_mul]
  congr 1 <;> ring

/-- Equality in law for a single set. The clocks in this comparison may
be defined on a different space from the two independent Gamma values. -/
theorem varianceGamma_time_change {U V : Ω' → ℝ} (hB : IsBrownianReal B P)
    (hs : 0 < σ) (hv : 0 < v) (hw : 0 ≤ w)
    (hx : HasLaw X (gammaValue (1/v) (1/v) w) P)
    (hXB : IndepFun X (fun ω t => B t ω) P)
    (hu : HasLaw U (gammaValue (1/v) (1/(v*cPlus θ σ v)) w) Q)
    (hv' : HasLaw V (gammaValue (1/v) (1/(v*cMinus θ σ v)) w) Q)
    (hi : IndepFun U V Q) :
    P.map (changed B θ σ X) = Q.map (fun q => U q - V q) := by
  rw [changed_law hB hx.aemeasurable hXB]
  apply Measure.ext_of_charFun
  funext u
  rw [gamma_clock_charFun hB hv hw hx,varianceGamma_charFun hs hv hw hu hv' hi]

end BJ2026
