module

public import BJ2026.HeatMix

/-!
# Example 5. Bessel kernel, mass, transform and rapid decrease
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ} {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
    {μ τ : Measure (Space d)} {x y r ζ : Space d}
open scoped Real
variable {a b p q t s : ℝ}
variable {c u r₀ β : ℝ} {F : ℝ → ℝ≥0∞} {C : ℝ≥0∞}

/-- The extended value retains possible divergence at x = 0. -/
def besselE (d : ℕ) (a : ℝ) := heatMix d (gammaWeight (a/2) 1)

def bessel (d : ℕ) (a : ℝ) (x : Space d) := (besselE d a x).toReal

def besselFactor (a u : ℝ) := (1+u^2)^(-a/2)

def besselH (d : ℕ) (a : ℝ) (x : Space d) := (besselFactor a (angular x) : ℂ)

theorem besselE_meas (d : ℕ) (a : ℝ) : Measurable (besselE d a) :=
  heatMix_meas d (gammaWeight_meas _ _)

theorem bessel_meas (d : ℕ) (a : ℝ) : Measurable (bessel d a) :=
  (besselE_meas d a).ennreal_toReal

theorem bessel_nonneg (a : ℝ) (x : Space d) : 0 ≤ bessel d a x := ENNReal.toReal_nonneg

theorem bessel_even (d : ℕ) (a : ℝ) : Function.Even (bessel d a) := by
  intro x
  rw [bessel,bessel,besselE,heatMix_even _ _ x]

theorem besselE_mass (d : ℕ) (ha : 0 < a) : (∫⁻ x, besselE d a x) = 1 := by
  rw [besselE,heatMix_mass d (gammaWeight_meas _ _),gammaWeight_integral
    (by positivity) zero_lt_one,timePower,ENNReal.ofReal_one,ENNReal.one_rpow]

theorem besselE_finite (d : ℕ) (ha : 0 < a) : ∀ᵐ x ∂volume, besselE d a x ≠ ∞ :=
  (ae_lt_top (besselE_meas d a) ((besselE_mass d ha).trans_ne ENNReal.one_ne_top)).mono
    fun _ h => h.ne

theorem besselE_ae (d : ℕ) (ha : 0 < a) :
    ∀ᵐ x ∂volume, besselE d a x = ‖bessel d a x‖ₑ := by
  filter_upwards [besselE_finite d ha] with x hx
  rw [Real.eNorm_of_nonneg (bessel_nonneg a x),bessel,ENNReal.ofReal_toReal hx]

theorem bessel_integral (d : ℕ) (ha : 0 < a) : ∫ x, bessel d a x = 1 := by
  unfold bessel
  rw [integral_toReal (besselE_meas d _).aemeasurable
    ((besselE_finite d ha).mono fun _ h => h.lt_top),besselE_mass d ha,ENNReal.toReal_one]

theorem bessel_integrable (d : ℕ) (ha : 0 < a) : Integrable (bessel d a) :=
  Integrable.of_integral_ne_zero ((bessel_integral d ha).trans_ne one_ne_zero)

theorem bessel_mass (d : ℕ) (ha : 0 < a) : (∫⁻ x, ‖bessel d a x‖ₑ) = 1 :=
  (lintegral_congr_ae (besselE_ae d ha)).symm.trans (besselE_mass d ha)

theorem bessel_fourier (d : ℕ) (ha : 0 < a) :
    𝓕 (complexify (bessel d a)) = besselH d a := by
  funext x
  have hf : ∀ᵐ t ∂dt, gammaWeight (a/2) 1 t ≠ ∞ :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ ht =>
      gammaWeight_finite (by positivity) _ ht
  rw [heatMix_fourier (gammaWeight_meas _ _) hf (bessel_integrable d ha)
      (bessel_nonneg _) (besselE_ae d ha),
    laplace_gammaWeight (by positivity) (by positivity),timePower,
    ENNReal.ofReal_rpow_of_pos (by positivity),ENNReal.toReal_ofReal (by positivity),
    besselH,besselFactor,neg_div]

theorem besselFactor_le (ha : 0 < a) (u : ℝ) : ‖besselFactor a u‖ ≤ 1 := by
  rw [besselFactor,Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _)) (by linarith)

theorem bessel_spectral (d : ℕ) (ha : 0 < a) :
    SpectralPair (bessel d a) (besselH d a) :=
  spectral_integrable_pair (g := fun x => besselFactor a (angular x))
    (bessel_meas d a) (bessel_integrable d ha) (by unfold besselFactor angular; fun_prop)
    (fun _ => besselFactor_le ha _) (bessel_fourier d ha)

theorem besselH_sq (a : ℝ) (x : Space d) :
    ‖besselH d (a/2) x‖ ^ 2 = besselFactor a (angular x) := by
  rw [besselH,Complex.norm_real,besselFactor,Real.norm_of_nonneg (by positivity),
    ← Real.rpow_two,← Real.rpow_mul (by positivity),besselFactor]
  congr 1
  ring

theorem bessel_A1 (d : ℕ) (ha : 0 < a) :
    A1 (bessel d (a/2)) (besselH d (a/2)) (bessel d a) := by
  refine ⟨bessel_spectral d (by positivity),?_,?_,bessel_nonneg _⟩
  · simp_rw [besselH_sq]
    exact tempered_bounded (by unfold besselFactor angular; fun_prop)
      (fun x => besselFactor_le ha _)
  · simp_rw [besselH_sq]
    exact bessel_spectral d ha

theorem bessel_rapid (hd : 0 < d) (ha : 0 < a) :
    RapidMeasure (spatialLaw (fun x => ‖bessel d a x‖ₑ)) := by
  apply rapidMeasure_of_pow
  intro n
  rw [spatialLaw,lintegral_withDensity_eq_lintegral_mul volume
    (bessel_meas d a).eNorm (show Measurable (fun x : Space d => ‖x‖ₑ ^ n) from
      measurable_id.eNorm.pow_const n)]
  refine Eq.trans_ne (lintegral_congr_ae ?_) (heatMix_moment hd (gammaWeight_meas (a/2) 1) n
    (gammaWeight_power (by positivity) zero_lt_one (by positivity)))
  filter_upwards [besselE_ae d ha] with x hx
  rw [Pi.mul_apply,← hx,mul_comm]
  rfl

theorem kPower_bessel (ha : 0 < a) (hp : 1 ≤ p) {f : Space d → ℝ≥0∞}
    (hf : Measurable f) (hg : G t = spatialLaw f) :
    kPower G (bessel d a) p t ≤ ∫⁻ x, f x ^ p := by
  have hp' := zero_lt_one.trans_le hp
  rw [kPower_density hf (bessel_meas _ _) hg,← spatialNorm_pow hp',← spatialNorm_pow hp' f]
  have h := spatialYoung hf (bessel_meas d a).eNorm hp
  rw [bessel_mass d ha,mul_one] at h
  exact ENNReal.rpow_le_rpow h hp'.le

end BJ2026
