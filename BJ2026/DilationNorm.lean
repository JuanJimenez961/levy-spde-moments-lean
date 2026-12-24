module

public import BJ2026.DoubleBump

/-!
# The two Lᵖ scaling powers in the signed-input calculation
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap Metric
open scoped Real ComplexConjugate RealInnerProductSpace Topology
variable {d : ℕ} {p q t r : ℝ} {φ ψ : 𝓢(Space d,ℂ)} {F : Space d → ℂ}

def lpSquare (p : ℝ) (F : Space d → ℂ) := eLpNorm F (ENNReal.ofReal p) volume ^ (2:ℝ)

theorem lpSquare_two (hm : Measurable F) : lpSquare 2 F = power2 volume F := by
  simp only [lpSquare,power2_eq hm.aestronglyMeasurable,ENNReal.ofReal_ofNat]

theorem lpSquare_pos (hφ : φ 0 = 1) (hp : 0 < p) : 0 < lpSquare p φ := by
  have hn := ENNReal.ofReal_ne_zero_iff.mpr hp
  apply ENNReal.rpow_pos _ (φ.memLp _ volume).eLpNorm_lt_top.ne
  rw [pos_iff_ne_zero,Ne,eLpNorm_eq_zero_iff hn,φ.continuous.ae_eq_iff_eq volume continuous_zero]
  intro he
  have := congrFun he 0
  simp [hφ] at this

theorem lpSquare_finite (φ : 𝓢(Space d,ℂ)) (p : ℝ) : lpSquare p φ ≠ ∞ :=
  ENNReal.rpow_ne_top_of_nonneg zero_le_two (φ.memLp _ volume).eLpNorm_lt_top.ne

theorem lpSquare_eq (hp : 0 < p) (hm : Measurable F) :
    lpSquare p F = (∫⁻ x, ‖F x‖ₑ ^ p) ^ (2/p) := by
  rw [lpSquare,eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top hm.aestronglyMeasurable,ENNReal.toReal_ofReal hp.le,
    ← ENNReal.rpow_mul,show 1/p*2 = 2/p by ring]

theorem massDilation_moment (φ : 𝓢(Space d,ℂ)) (hp : 0 < p) (n : ℕ) :
    (∫⁻ x, ‖massDilation φ n x‖ₑ^p) =
      timePower (d*(p-1)) (dilationIndex n) * ∫⁻ x, ‖φ x‖ₑ^p := by
  let t := dilationIndex n
  have ht := dilationIndex_pos n
  have h (x : Space d) : ‖massDilation φ n x‖ₑ^p =
      timePower (d*p) t * ‖φ (t • x)‖ₑ^p := by
    rw [massDilation,smul_apply,scaleTest_apply,smul_eq_mul,eNorm_mul,
      ENNReal.mul_rpow_of_nonneg _ _ hp.le,← ofReal_norm (↑(dilationIndex n ^ d : ℝ) : ℂ),
      Complex.norm_real,Real.norm_of_nonneg (by positivity),← Real.rpow_natCast,
      ← ENNReal.ofReal_rpow_of_pos ht,← ENNReal.rpow_mul]
    rfl
  simp_rw [h]
  rw [lintegral_const_mul' _ _ (timePower_finite _ ht),
    spatial_dilate (φ.continuous.measurable.eNorm.pow_const p) ht,← mul_assoc]
  rw [show (ENNReal.ofReal (dilationIndex n))^(d:ℝ) = timePower d t from rfl,timePower_mul _ _ ht,
    show (d:ℝ)*(p-1)+d = d*p by ring]

theorem massDilation_lpSquare (φ : 𝓢(Space d,ℂ)) (hp : 0 < p) (n : ℕ) :
    lpSquare p (massDilation φ n) =
      timePower d (dilationIndex n) * (timePower (d*(1-2/p)) (dilationIndex n) * lpSquare p φ) := by
  rw [lpSquare_eq hp (massDilation φ n).continuous.measurable,massDilation_moment φ hp,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),timePower_pow,← lpSquare_eq hp φ.continuous.measurable,
    ← mul_assoc,timePower_mul _ _ (dilationIndex_pos _)]
  congr 2
  field_simp
  ring

theorem massDilation_power2 (φ : 𝓢(Space d,ℂ)) (n : ℕ) :
    power2 volume (massDilation φ n) = timePower d (dilationIndex n) * power2 volume φ := by
  have h := massDilation_lpSquare φ (by norm_num : (0:ℝ) < 2) n
  rw [lpSquare_two (massDilation φ n).continuous.measurable,lpSquare_two φ.continuous.measurable] at h
  norm_num [timePower] at h ⊢
  exact h

theorem dilationIndex_infty : Tendsto dilationIndex atTop atTop :=
  tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one : (n:ℝ) ≤ (n:ℝ)+1))
    tendsto_natCast_atTop_atTop

theorem massDilation_exceeds (hd : 0 < d) (hp : 2 < p) (hφ : φ 0 = 1)
    {C : ℝ≥0∞} (hc : C ≠ ∞) :
    ∀ᶠ n in atTop, C * power2 volume (massDilation φ n) < lpSquare p (massDilation φ n) := by
  have hp' : 0 < p := by linarith
  have hq : 0 < (d:ℝ)*(1-2/p) := mul_pos (by positivity)
    (sub_pos.mpr ((div_lt_one hp').mpr hp))
  have ht : Tendsto (fun n => timePower (d*(1-2/p)) (dilationIndex n)) atTop (𝓝 ∞) := by
    have h := ENNReal.tendsto_ofReal_atTop.comp ((tendsto_rpow_atTop hq).comp dilationIndex_infty)
    exact h.congr (fun n => (ENNReal.ofReal_rpow_of_pos (dilationIndex_pos n)).symm)
  have h₀ := ENNReal.Tendsto.mul_const (b := lpSquare p φ) ht (Or.inl (by simp))
  rw [ENNReal.top_mul (lpSquare_pos hφ hp').ne'] at h₀
  have h₂ : power2 volume φ ≠ ∞ := by
    rw [← lpSquare_two φ.continuous.measurable]
    exact lpSquare_finite _ _
  filter_upwards [h₀.eventually (lt_mem_nhds (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hc h₂)))]
    with n hn
  rw [massDilation_lpSquare φ hp',massDilation_power2,mul_left_comm C]
  exact ENNReal.mul_lt_mul_right (timePower_pos _ (dilationIndex_pos n)).ne'
    (timePower_finite _ (dilationIndex_pos n)) hn

end BJ2026
