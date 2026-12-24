module

public import BJ2026.AngularSeries
public import BJ2026.Intermittency

/-!
# Dalang’s condition and the lower bound in angular coordinates
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Real Topology
variable {d n : ℕ} {κ c : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
  {u v : Space d} {β s t q : ℝ} {D : PositiveBox d} {J : Dynamics}

/-- No finiteness assumption is needed for this change of variable. -/
theorem angularLaw_integral (hm : Measurable h) {F : Space d → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ ξ, F ξ ∂angularLaw h) = ∫⁻ u, F ((2*π:ℝ) • u) * symbolDensity h u := by
  rw [← (angularLaw_mp hm).lintegral_comp hf,spectralLaw,
    lintegral_withDensity_eq_lintegral_mul _ (symbolDensity_meas hm)
      (show Measurable (fun u => F ((2*π:ℝ) • u)) from hf.comp
        (angularLaw_mp hm).measurable)]
  apply lintegral_congr
  intro u
  rw [Pi.mul_apply,mul_comm]

theorem dalang_angular (hm : Measurable h) :
    Dalang h ↔ (∫⁻ ξ, (ENNReal.ofReal (1 + ‖ξ‖^2))⁻¹ ∂angularLaw h) ≠ ∞ := by
  rw [angularLaw_integral hm
    (show Measurable (fun ξ : Space d => (ENNReal.ofReal (1 + ‖ξ‖^2))⁻¹) by fun_prop)]
  simp only [norm_angular]
  exact ⟨fun D => D.finite,fun h => ⟨hm,h⟩⟩

theorem Dalang.angular_finite [IsSFiniteKernel G] (hd : Dalang h)
    (hg : HeatSymbol G ∨ WaveSymbol G) (hβ : 0 < β) :
    (∫⁻ ξ, angularResolvent G β ξ ∂angularLaw h) ≠ ∞ := by
  rw [angularLaw_integral hd.meas (angularResolvent_meas _ _)]
  simp_rw [angularResolvent_apply]
  rw [← spectralPower_laplace G hd.meas]
  exact hd.resolvent_finite hg hβ

/-- The multiplier in the heat threshold is m₂ times the square of the
coefficient. Wave requires only positive mass in the weighted box. -/
def Dynamics.boxCondition (h : Space d → ℂ) (C : ℝ≥0∞) : Dynamics → Prop
  | .heat => ∃ D : PositiveBox d, 1 < C * angularUpsilon h D 0
  | .wave => ∃ D : PositiveBox d, 0 < angularUpsilon h D 0

theorem FundamentalModel.lowerCondition (B : FundamentalModel G J)
    (hm : Measurable h) {C : ℝ≥0∞} (H : J.boxCondition h C) : LowerCondition G h C := by
  cases J with
  | heat =>
    obtain ⟨D,hD⟩ := H
    exact ⟨D.unitary,Or.inl ⟨B.symbol,by rwa [← angularUpsilon_eq hm]⟩⟩
  | wave =>
    obtain ⟨D,hD⟩ := H
    exact ⟨D.unitary,Or.inr ⟨B.symbol,by rwa [← angularUpsilon_eq hm]⟩⟩

def angularBoxIntegral (G : Kernel ℝ (Space d)) (h : Space d → ℂ)
    (D : PositiveBox d) (β : ℝ) :=
  ∫⁻ ξ in D.region, angularResolvent G β ξ ∂angularLaw h

theorem angularBoxIntegral_eq [IsSFiniteKernel G] (hm : Measurable h)
    (D : PositiveBox d) (β : ℝ) :
    angularBoxIntegral G h D β = boxIntegral G h D.unitary β := by
  rw [angularBoxIntegral,← ((angularLaw_mp hm).restrict_preimage D.meas).lintegral_comp
    (angularResolvent_meas _ _),D.preimage,spectralLaw,restrict_withDensity D.unitary.meas]
  simp_rw [angularResolvent_apply]
  rw [lintegral_withDensity_eq_lintegral_mul _ (symbolDensity_meas hm) (resolvent_meas _ _)]
  apply lintegral_congr
  intro u
  rw [Pi.mul_apply,mul_comm]

theorem angularQ_box [IsSFiniteKernel G] (hm : Measurable h) (hd : AngularDecreasing h)
    (D : PositiveBox d) (β : ℝ) (n : ℕ) :
    angularBoxIntegral G h D β ^ n ≤ angularQ G h β n := by
  rw [angularBoxIntegral_eq hm,angularQ_eq hm]
  exact Qterm_box hm hd.density D.unitary β n

end BJ2026
