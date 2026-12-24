module

public import BJ2026.Mixture

/-!
# Distributional Fourier transform of a heat mixture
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

variable {w : ℝ → ℝ≥0∞} {g : Space d → ℝ}

def heatMix (d : ℕ) (w : ℝ → ℝ≥0∞) := mixture w (fun t => heat d (2*t))

theorem heat_double_joint (d : ℕ) :
    Measurable (Function.uncurry (fun t => heat d (2*t))) :=
  (heat_joint d).comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)

theorem heatMix_meas (d : ℕ) (hw : Measurable w) : Measurable (heatMix d w) :=
  mixture_meas hw (heat_double_joint d)

theorem heatMix_even (d : ℕ) (w : ℝ → ℝ≥0∞) : Function.Even (heatMix d w) := by
  intro x
  simp only [heatMix,mixture,heat_even _ _ x]

theorem heatMix_mass (d : ℕ) (hw : Measurable w) :
    (∫⁻ x, heatMix d w x) = ∫⁻ t, w t ∂dt := by
  rw [heatMix,mixture_mass hw (heat_double_joint d)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  rw [heat_eNorm_integral d (by positivity),mul_one]

theorem heatMix_finite (d : ℕ) (hw : Measurable w) (hi : (∫⁻ t, w t ∂dt) ≠ ∞) :
    ∀ᵐ x ∂volume, heatMix d w x ≠ ∞ :=
  (ae_lt_top (heatMix_meas d hw) ((heatMix_mass d hw).trans_ne hi)).mono
    fun _ h => h.ne

theorem heatMix_moment (hd : 0 < d) (hw : Measurable w) (n : ℕ)
    (hi : (∫⁻ t, w t * timePower ((n:ℝ)/2) t ∂dt) ≠ ∞) :
    (∫⁻ x, ‖x‖ₑ ^ n * heatMix d w x) ≠ ∞ := by
  have hm : Measurable (fun x : Space d => ‖x‖ₑ ^ n) := measurable_id.eNorm.pow_const n
  rw [heatMix,mixture_swap hw (heat_double_joint d) hm]
  have hf : (∫⁻ t, (w t * timePower ((n:ℝ)/2) t) * (timePower ((n:ℝ)/2) 2 *
      ∫⁻ x, ‖x‖ₑ ^ n * ‖heat d 1 x‖ₑ) ∂dt) ≠ ∞ := by
    rw [lintegral_mul_const _ (show Measurable (fun t => w t * timePower ((n:ℝ)/2) t) from
      hw.mul (timePower_meas _))]
    exact ENNReal.mul_ne_top hi (ENNReal.mul_ne_top (timePower_finite _ (by norm_num))
      (heat_moment hd zero_lt_one n))
  refine Eq.trans_ne (lintegral_congr_ae ?_) hf
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  rw [heat_moment_scale d (by positivity),← timePower,
    timePower_scale _ (by norm_num) ht]
  ring

theorem heatMix_symbol (hw : Measurable w) (hf : ∀ᵐ t ∂dt, w t ≠ ∞)
    (hk : tempered κ) (hn : ∀ x, 0 ≤ κ x) (he : ∀ᵐ x ∂volume, heatMix d w x = ‖κ x‖ₑ)
    (hg : tempered g) (hp : ∀ x, 0 ≤ g x)
    (hu : ∀ᵐ x ∂volume, laplace dt (angular x ^ 2) w = ‖g x‖ₑ) :
    SpectralPair κ (complexify g) := by
  let H (t : ℝ) (x : Space d) := heatFactor (2*t) (angular x)
  have hm : Measurable (Function.uncurry H) := by
    unfold H heatFactor angular Function.uncurry
    fun_prop
  have hn' (t : ℝ) (_ : 0 < t) (x : Space d) : 0 ≤ H t x := (Real.exp_pos _).le
  have he' : ∀ᵐ x ∂volume, mixture w H x = ‖g x‖ₑ := by
    filter_upwards [hu] with x hx
    rw [← hx]
    apply lintegral_congr
    intro t
    rw [Real.eNorm_of_nonneg (show 0 ≤ H t x from (Real.exp_pos _).le),mul_comm]
    unfold H heatFactor expo
    congr 3
    ring
  refine ⟨hk,hg.ofReal,⟨hk.ofReal.local,hg.ofReal.local,fun φ => ?_⟩⟩
  change (∫ x, 𝓕 φ x * (κ x : ℂ)) = ∫ x, φ x * (g x : ℂ)
  rw [mixture_test hw hf (heat_double_joint d) (fun t ht x =>
    (heat_pos (by positivity) x).le) hn he (𝓕 φ).continuous.measurable (hk.test _),
    mixture_test hw hf hm hn' hp he' φ.continuous.measurable (hg.test _)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  exact congrArg (fun z => ((w t).toReal : ℂ) * z)
    ((heat_spectral d (show 0 < 2*t by positivity)).eq.test φ)

theorem laplace_gammaWeight (ha : 0 < a) (hb : 0 < b+c) :
    laplace dt c (gammaWeight a b) = timePower (-a) (b+c) := by
  unfold laplace
  simp_rw [mul_comm (expo (-c) _),gammaWeight_shift]
  exact gammaWeight_integral ha hb

theorem heatMix_fourier (hw : Measurable w) (hf : ∀ᵐ t ∂dt, w t ≠ ∞)
    (hi : Integrable κ) (hn : ∀ x, 0 ≤ κ x) (he : ∀ᵐ x ∂volume, heatMix d w x = ‖κ x‖ₑ)
    (u : Space d) :
    𝓕 (complexify κ) u = ((laplace dt (angular u ^ 2) w).toReal : ℂ) := by
  have hm : Measurable (fun x => phase x u) :=
    phase_meas₂ measurable_id measurable_const
  have h' : Integrable (fun x => ‖κ x‖ * ‖phase x u‖) := by
    simpa only [phase_norm,mul_one] using hi.norm
  have e (t : ℝ) (ht : 0 < t) : (∫ x, phase x u * (heat d (2*t) x : ℂ)) =
      (heatFactor (2*t) (angular u) : ℂ) := by
    change massFT volume (complexify (heat d (2*t))) u = _
    rw [massFT_volume,heat_fourier d (by positivity)]
    rfl
  have hl : Measurable (fun t => expo (-(angular u ^ 2)) t * w t) :=
    (expo_meas _).mul hw
  rw [← massFT_volume,massFT]
  change (∫ x, phase x u * (κ x : ℂ)) = _
  rw [mixture_test hw hf (heat_double_joint d) (fun t ht x =>
    (heat_pos (by positivity) x).le) hn he hm h',laplace,← integral_toReal hl.aemeasurable
    (hf.mono fun t ht => (ENNReal.mul_ne_top (expo_fin _ _) ht).lt_top),← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [e t ht,ENNReal.toReal_mul,expo,ENNReal.toReal_ofReal (Real.exp_pos _).le,
    Complex.ofReal_mul,mul_comm,heatFactor,show -(2*t)*angular u^2/2 = -(angular u^2)*t by ring]

end BJ2026
