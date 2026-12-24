module

public import BJ2026.GapDensity

/-!
# Equality of the two localizations of the spatial covariance
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open Metric
open scoped Topology
variable {d : ℕ} {m : Measure (Space d)} {W : Space d → Space d → ℝ≥0∞}
  {F H U V : Space d → ℝ≥0∞} {x y : Space d} {c b M ε : ℝ≥0∞} {R S : ℝ}

open FourierTransform SchwartzMap
open scoped ComplexConjugate Real
variable {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
  {α a t s β : ℝ} {μ : Measure (Space d)}

variable {δ u v r q γ T : ℝ} {C : ℝ≥0∞}

open scoped RealInnerProductSpace
variable {f k : Space d → ℝ} {φ ψ g j : Space d → ℂ}

variable {b₀ : Space d → ℝ} {u₀ : 𝓢(Space d,ℂ)} {ζ : Space d}

theorem finite_density_characters (hm : Measurable F) (hi : (∫⁻ x, F x ∂μ) ≠ ∞)
    (ζ : Space d) :
    characters (μ.withDensity F) ζ = ∫ x, phase x ζ * (↑(F x).toReal : ℂ) ∂μ := by
  rw [characters,integral_withDensity_eq_integral_toReal_smul hm (ae_lt_top hm hi)]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only
    rw [Complex.real_smul,phase_symm,mul_comm])

theorem positive_density_unique (hf : Measurable F) (hu : Measurable U)
    (hi : (∫⁻ x, F x ∂μ) ≠ ∞) (hj : (∫⁻ x, U x ∂μ) ≠ ∞)
    (he : ∀ ζ, (∫ x, phase x ζ * (↑(F x).toReal : ℂ) ∂μ) =
      ∫ x, phase x ζ * (↑(U x).toReal : ℂ) ∂μ) :
    F =ᵐ[μ] U := by
  have hi' : IsFiniteMeasure (μ.withDensity F) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]; exact hi.lt_top⟩
  have hj' : IsFiniteMeasure (μ.withDensity U) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]; exact hj.lt_top⟩
  apply (withDensity_eq_iff hf.aemeasurable hu.aemeasurable hi).mp
  apply Measure.ext_of_charFun
  funext z
  rw [charFun_characters,charFun_characters,finite_density_characters hf hi,
    finite_density_characters hu hj,he]

theorem auto_finite_test (A : A1 κ h f) (hp : ∀ x, 0 ≤ κ x)
    (he : ⇑u₀ = complexify k) (hk : Measurable k) (hn : ∀ x, 0 ≤ k x) :
    (∫⁻ x, auto κ x ∂volume.withDensity (auto k)) ≠ ∞ := by
  let _ := (testLaw_rapid he hk).finite
  rw [← gap_density hk,lintegral_map (auto_meas A.a.kernel.1) (gap_meas _)]
  exact gap_auto_finite A.a.kernel.1 (testLaw_finite A hp he hk hn) 0

theorem covariance_finite_test (A : A1 κ h f)
    (he : ⇑u₀ = complexify k) (hk : Measurable k) (hn : ∀ x, 0 ≤ k x) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂volume.withDensity (auto k)) ≠ ∞ := by
  have hi := (A.c.kernel.test (𝓕 (autoTest u₀))).hasFiniteIntegral
  rw [hasFiniteIntegral_def] at hi
  rw [lintegral_withDensity_eq_lintegral_mul _ (auto_meas hk) A.c.kernel.1.ennreal_ofReal]
  refine ne_top_of_le_ne_top hi.ne (le_of_eq (lintegral_congr fun x => ?_))
  simp only [Pi.mul_apply,(autoTest_real he hn x).2,Complex.norm_real,
    Real.norm_of_nonneg ENNReal.toReal_nonneg,Real.norm_of_nonneg (A.pos _)]
  rw [Real.eNorm_of_nonneg (mul_nonneg (A.pos _) ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul (A.pos _),ENNReal.ofReal_toReal (autoTest_real he hn x).1,mul_comm]

theorem auto_spectral_test (A : A1 κ h f) (hp : ∀ x, 0 ≤ κ x)
    (he : ⇑u₀ = complexify k) (hk : Measurable k) (hn : ∀ x, 0 ≤ k x) (ζ : Space d) :
    (∫ x, phase x ζ * (↑(auto κ x).toReal : ℂ) ∂volume.withDensity (auto k)) =
      ∫ ξ, (↑(freqWeight (testLaw k) h ζ ξ).toReal : ℂ) := by
  have hr := testLaw_rapid he hk
  let _ := hr.finite
  rw [← gap_density hk,integral_map (gap_meas 0).aemeasurable
    (show AEStronglyMeasurable (fun x => phase x ζ * (↑(auto κ x).toReal : ℂ)) _ from
      ((phase_meas₂ measurable_id measurable_const).mul (Complex.continuous_ofReal.measurable.comp
        (auto_meas A.a.kernel.1).ennreal_toReal)).aestronglyMeasurable),
    ← spatial_character hr A.a hp (testLaw_finite A hp he hk hn) 0 ζ]
  simp [phase]

theorem covariance_spectral_test (A : A1 κ h f)
    (he : ⇑u₀ = complexify k) (hk : Measurable k) (hn : ∀ x, 0 ≤ k x) (ζ : Space d) :
    (∫ x, phase x ζ * (↑(ENNReal.ofReal (f x)).toReal : ℂ) ∂volume.withDensity (auto k)) =
      ∫ ξ, (↑(freqWeight (testLaw k) h ζ ξ).toReal : ℂ) := by
  have hs := congrArg (conj : ℂ → ℂ) (A.c.eq.test (shiftTest ζ (autoTest u₀)))
  simp only [← integral_conj,autoTest_shift he hn,map_mul,starRingEnd_self_apply,
    Complex.conj_ofReal] at hs
  simp only [shiftTest_apply,autoTest,schwartzSq_apply,Complex.conj_ofReal] at hs
  rw [integral_withDensity_eq_integral_toReal_smul (auto_meas hk)
    (ae_of_all _ fun x => (autoTest_real he hn x).1.lt_top)]
  refine Eq.trans ?_ (hs.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [Complex.real_smul,ENNReal.toReal_ofReal (A.pos x)]
    ring
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [freqWeight,testLaw_ft he hk hn,ENNReal.rpow_two,ENNReal.toReal_pow,
      toReal_eNorm,norm_mul,mul_pow,Complex.ofReal_mul]

theorem auto_local_eq (A : A1 κ h f) (hp : ∀ x, 0 ≤ κ x)
    (he : ⇑u₀ = complexify k) (hk : Measurable k) (hn : ∀ x, 0 ≤ k x) :
    ∀ᵐ x ∂volume, auto k x ≠ 0 → auto κ x = ENNReal.ofReal (f x) := by
  rw [← ae_withDensity_iff (auto_meas hk)]
  exact positive_density_unique (auto_meas A.a.kernel.1) A.c.kernel.1.ennreal_ofReal
    (auto_finite_test A hp he hk hn) (covariance_finite_test A he hk hn)
    (fun ζ => (auto_spectral_test A hp he hk hn ζ).trans (covariance_spectral_test A he hk hn ζ).symm)

theorem cutoff_auto_pos (hR : 0 ≤ R) (hc : ∀ y ∈ ball (0:Space d) (R+1), k y = 1)
    (hx : ‖x‖ ≤ R) : 0 < auto k x := by
  refine lt_of_lt_of_le (show 0 < ∫⁻ w, (ball (0:Space d) 1).indicator
      (fun _ => (1:ℝ≥0∞)) w by
    rw [lintegral_indicator measurableSet_ball,setLIntegral_one]
    exact measure_ball_pos _ _ (by norm_num)) (lintegral_mono fun w => ?_)
  by_cases hw : w ∈ ball (0:Space d) 1
  · have hw' := mem_ball_zero_iff.mp hw
    have h₁ := hc w (mem_ball_zero_iff.mpr (by linarith))
    have h₂ := hc (w+x) (mem_ball_zero_iff.mpr (by linarith [norm_add_le w x]))
    simp [indicator_of_mem hw,h₁,h₂]
  rw [indicator_of_notMem hw]
  exact zero_le

/-- The extended autocorrelation represents f before one restricts to singular measures.
No assertion about the point value at the origin is needed. -/
theorem A1.autocorrelation (A : A1 κ h f) (hp : ∀ x, 0 ≤ κ x) :
    auto κ =ᵐ[volume] fun x => ENNReal.ofReal (f x) := by
  have hl (n : ℕ) : ∀ᵐ x ∂volume, ‖x‖ ≤ n → auto κ x = ENNReal.ofReal (f x) := by
    obtain ⟨k,u,he,hn,hc⟩ := real_cutoff
      (Metric.isBounded_ball (x := (0:Space d)) (r := ((n:ℝ)+1)))
    have hm : Measurable k := by
      have hg := Complex.continuous_re.measurable.comp u.continuous.measurable
      rw [he] at hg
      exact hg
    filter_upwards [auto_local_eq A hp he hm hn] with x hx h
    exact hx (cutoff_auto_pos (Nat.cast_nonneg n) hc h).ne'
  filter_upwards [ae_all_iff.mpr hl] with x hx
  obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
  exact hx n hn.le

end BJ2026
