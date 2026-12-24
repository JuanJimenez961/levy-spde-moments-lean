module

public import BJ2026.AngularLaw

/-!
# Cumulative frequencies and products in the angular convention
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Real Topology
variable {d n : ℕ} {κ c : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
  {u v : Space d} {β s t q : ℝ} {D : PositiveBox d} {J : Dynamics}

open scoped RealInnerProductSpace

def angularMeasureFT (m : Measure (Space d)) (ξ : Space d) :=
  ∫ x, Complex.exp ((-⟪x,ξ⟫ : ℝ) * Complex.I) ∂m

theorem angularMeasureFT_apply (m : Measure (Space d)) (u : Space d) :
    angularMeasureFT m ((2*π:ℝ) • u) = measureFT m u := by
  simp only [angularMeasureFT,measureFT,massFT,phase_angular,mul_one]

theorem angularMeasureFT_eq (m : Measure (Space d)) :
    angularMeasureFT m = angularSymbol (measureFT m) := by
  funext ξ
  rw [angularSymbol,← angularMeasureFT_apply,smul_inv_smul₀ (by positivity : (2*π:ℝ) ≠ 0)]

def angularResolvent (G : Kernel ℝ (Space d)) (β : ℝ) (ξ : Space d) :=
  laplace dt β (fun t => ‖angularMeasureFT (G t) ξ‖ₑ ^ (2:ℝ))

theorem angularResolvent_apply (G : Kernel ℝ (Space d)) (β : ℝ) (u : Space d) :
    angularResolvent G β ((2*π:ℝ) • u) = resolvent G β u := by
  simp only [angularResolvent,angularMeasureFT_apply,resolvent]

theorem angularResolvent_eq (G : Kernel ℝ (Space d)) (β : ℝ) (ξ : Space d) :
    angularResolvent G β ξ = resolvent G β ((2*π:ℝ)⁻¹ • ξ) := by
  rw [← angularResolvent_apply,smul_inv_smul₀ (by positivity : (2*π:ℝ) ≠ 0)]

theorem angular_inv (ξ : Space d) : angular ((2*π:ℝ)⁻¹ • ξ) = ‖ξ‖ := by
  rw [← norm_angular,smul_inv_smul₀ (by positivity : (2*π:ℝ) ≠ 0)]

theorem HeatSymbol.angular_laplace (b : HeatSymbol G) (hb : 0 < β) (ξ : Space d) :
    angularResolvent G β ξ = (ENNReal.ofReal (β + ‖ξ‖^2))⁻¹ := by
  rw [angularResolvent_eq,b.laplace hb,greenWeight,angular_inv]

theorem WaveSymbol.angular_laplace (b : WaveSymbol G) (hb : 0 < β) (ξ : Space d) :
    angularResolvent G β ξ =
      (ENNReal.ofReal (2*β))⁻¹ * (ENNReal.ofReal (β^2/4 + ‖ξ‖^2))⁻¹ := by
  rw [angularResolvent_eq,b.laplace hb,greenWeight,angular_inv]

def angularQ (G : Kernel ℝ (Space d)) (h : Space d → ℂ) (β : ℝ) (n : ℕ) :=
  ∫⁻ z, ∏ i, angularResolvent G β (prefixFreq z i) ∂tensorMeasure (angularLaw h) n

def angularJ (G : Kernel ℝ (Space d)) (h : Space d → ℂ) (n : ℕ) (t : ℝ) :=
  ∫⁻ s in timeSimplex n t,
    ∫⁻ z, ∏ i, ‖angularMeasureFT (G (nextTime s t i - s i)) (prefixFreq z i)‖ₑ ^ (2:ℝ)
      ∂tensorMeasure (angularLaw h) n ∂tensorMeasure volume n

variable [IsSFiniteKernel G]

theorem angularResolvent_meas (G : Kernel ℝ (Space d)) [IsSFiniteKernel G] (β : ℝ) :
    Measurable (angularResolvent G β) := by
  rw [funext (angularResolvent_eq G β)]
  exact (resolvent_meas G β).comp (show Measurable (fun u : Space d => (2*π:ℝ)⁻¹ • u) by fun_prop)

theorem angularQ_eq (hm : Measurable h) (β : ℝ) (n : ℕ) :
    angularQ G h β n = Qterm G h β n := by
  let F (z : Fin n → Space d) := ∏ i, angularResolvent G β (prefixFreq z i)
  have hF : Measurable F := Finset.measurable_fun_prod _ fun i _ =>
    (angularResolvent_meas G β).comp (prefixFreq_meas i)
  rw [angularQ,Qterm_product hm,← (angularLaw_pi hm n).lintegral_comp hF]
  simp only [F,prefixFreq_angular,angularResolvent_apply]

theorem angularJ_eq (hm : Measurable h) (n : ℕ) (t : ℝ) :
    angularJ G h n t = Jterm G h n t := by
  rw [angularJ,Jterm_simplex hm]
  apply lintegral_congr
  intro s
  let F (z : Fin n → Space d) := ∏ i,
    ‖angularMeasureFT (G (nextTime s t i - s i)) (prefixFreq z i)‖ₑ ^ (2:ℝ)
  have hF : Measurable F := by
    apply Finset.measurable_fun_prod
    intro i _
    rw [angularMeasureFT_eq]
    exact ((angularSymbol_meas measureFT_meas).comp (prefixFreq_meas i)).eNorm.pow_const _
  rw [← (angularLaw_pi hm n).lintegral_comp hF]
  simp only [F,prefixFreq_angular,angularMeasureFT_apply]

end BJ2026
