module

public import BJ2026.SpatialJ
public import BJ2026.HeatSpectrum

/-!
# Example 9. The heat spectral comparison with the shifted time
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {D : ST d → ℝ} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)}
    {p q t T β α a b c : ℝ} {C : ℝ≥0∞} {τ : Measure (Space d)}

theorem heatH_energy_eq (d : ℕ) (ht : 0 < t) :
    power2 volume (heatH d t) = heatConstant d 2 * timePower (-(d:ℝ)/2) t := by
  rw [← (heat_spectral d ht).eq.energy]
  simpa only [power2,eNorm_complex_ofReal,moment,timePower,
    show (d:ℝ)*(1-2)/2 = -d/2 by ring] using heat_power d zero_lt_two ht

theorem heatH_enorm_sq (t : ℝ) (x : Space d) :
    ‖heatH d t x‖ₑ ^ (2:ℝ) = ENNReal.ofReal (heatFactor (2*t) (angular x)) := by
  rw [← heatH_sq,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,ENNReal.rpow_two]

theorem heat_spectral_J (d : ℕ) (ha : 0 < a) (hp : 0 < p) (ht : 0 < t) :
    power2 (heatPowerSpectrum d a p) (measureFT (heatG d t)) =
      (heatPowerScale d a p * heatConstant d 2) * timePower (-(d:ℝ)/2) (t+a) := by
  have h : measureFT (heatG d t) = heatH d t := funext (heatG_transform d ht.le)
  rw [h,mul_assoc,← heatH_energy_eq d (add_pos ht ha),power2,power2,
    heatPowerSpectrum,spatialLaw,lintegral_withDensity_eq_lintegral_mul volume
      (heatPowerDensity_meas d a p).ennreal_ofReal
      ((heatH_continuous d t).measurable.eNorm.pow_const _),
    ← lintegral_const_mul' _ _ (heatPowerScale_finite d ha hp)]
  apply lintegral_congr
  intro x
  have hmul : heatFactor (2*(t+a)) (angular x) =
      heatFactor (2*a) (angular x) * heatFactor (2*t) (angular x) := by
    rw [heatFactor,heatFactor,heatFactor,← Real.exp_add]
    congr 1
    ring
  simp only [Pi.mul_apply]
  rw [heatH_enorm_sq,heatH_enorm_sq,hmul,heatPowerDensity,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (heatPowerScale_finite d ha hp),
    ENNReal.ofReal_mul (show 0 ≤ heatFactor (2*a) (angular x) from (Real.exp_pos _).le),mul_assoc]

theorem heat_heat_J (d : ℕ) (ha : 0 < α) (hp : 2 ≤ p) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ t, 0 < t →
      columnJ (detProfile (heatG d) (heat d (α/2))) p t ≤
        C * timePower (-(d:ℝ)/2) (t+α/2) := by
  have ha' : 0 < α/2 := by positivity
  have hp' := zero_lt_two.trans_le hp
  refine ⟨_,ENNReal.mul_ne_top (heatPowerScale_finite d ha' hp')
    (show heatConstant d 2 ≠ ∞ from ENNReal.ofReal_ne_top),fun t ht => ?_⟩
  have : IsFiniteMeasure (heatG d t) :=
    ⟨(heatG_mass d ht).trans_lt ENNReal.one_lt_top⟩
  rw [← heat_spectral_J d ha' hp' ht]
  exact columnJ_spectral (heat_A3 d ha' hp') (heat_continuous _ _).measurable
    (ae_of_all _ fun _ => (heat_continuous _ _).continuousAt) hp

end BJ2026
