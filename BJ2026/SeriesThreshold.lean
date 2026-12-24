module

public import BJ2026.SeriesScaling

/-!
# The critical Laplace parameter for a homogeneous series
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

/-- The value of the resolvent at γ fixes the frequency normalization. -/
structure NormalizedSeries (G : Kernel ℝ (Space d)) (h : Space d → ℂ) (δ γ : ℝ)
    (b : ℝ≥0∞) : Prop extends Similarity G h δ where
  degree : 0 < δ
  rate : 0 < γ
  finite : b ≠ ∞
  norm : ∀ x, resolvent G γ x = b * greenWeight 1 x

theorem HeatSymbol.normalized (B : HeatSymbol G) (H : HomogeneousSpectrum h a) (ha : a < 2) :
    NormalizedSeries G h (1-a/2) 1 1 :=
  ⟨B.similarity H,by linarith,zero_lt_one,ENNReal.one_ne_top,
    fun x => by rw [B.laplace zero_lt_one,one_mul]⟩

theorem WaveSymbol.normalized (B : WaveSymbol G) (H : HomogeneousSpectrum h a) (ha : a < 2) :
    NormalizedSeries G h (3-a) 2 (ENNReal.ofReal (1/4)) := by
  refine ⟨B.similarity H,by linarith,zero_lt_two,ENNReal.ofReal_ne_top,fun x => ?_⟩
  rw [B.laplace zero_lt_two,← ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

def criticalRate (δ γ : ℝ) (b c R : ℝ≥0∞) : ℝ := γ * (c*b*R).toReal^(1/δ)

def laplaceRatio (δ γ β : ℝ) (b c : ℝ≥0∞) := timePower δ (γ/β) * (c*b)

variable {R₀ : ℝ≥0∞}

theorem ratio_inverse (δ : ℝ) (hg : 0 < γ) (hb : 0 < β) :
    timePower δ (γ/β) * timePower δ (β/γ) = 1 := by
  rw [← timePower_scale _ (div_pos hg hb) (div_pos hb hg),
    show γ/β*(β/γ) = 1 by field_simp,timePower,ENNReal.ofReal_one,ENNReal.one_rpow]

theorem ratio_lt_one (hd : 0 < δ) (hg : 0 < γ) (hb : 0 < β) (hf : c*b*R₀ ≠ ∞) :
    laplaceRatio δ γ β b c * R₀ < 1 ↔ criticalRate δ γ b c R₀ < β := by
  have ht := div_pos hg hb
  have hp := div_pos hb hg
  rw [laplaceRatio,mul_assoc,← ratio_inverse δ hg hb,
    ENNReal.mul_lt_mul_iff_right (timePower_pos _ ht).ne' (timePower_finite _ ht),
    ← ENNReal.toReal_lt_toReal hf (timePower_finite _ hp),timePower,
    ENNReal.ofReal_rpow_of_pos hp,ENNReal.toReal_ofReal (by positivity),
    criticalRate,← lt_div_iff₀' hg,
    ← Real.rpow_lt_rpow_iff (by positivity) hp.le hd,← Real.rpow_mul (by positivity),
    one_div,inv_mul_cancel₀ hd.ne',Real.rpow_one]

theorem one_lt_ratio (hd : 0 < δ) (hg : 0 < γ) (hb : 0 < β) (hf : c*b*R₀ ≠ ∞) :
    1 < laplaceRatio δ γ β b c * R₀ ↔ β < criticalRate δ γ b c R₀ := by
  have ht := div_pos hg hb
  have hp := div_pos hb hg
  rw [laplaceRatio,mul_assoc,← ratio_inverse δ hg hb,
    ENNReal.mul_lt_mul_iff_right (timePower_pos _ ht).ne' (timePower_finite _ ht),
    ← ENNReal.toReal_lt_toReal (timePower_finite _ hp) hf,timePower,
    ENNReal.ofReal_rpow_of_pos hp,ENNReal.toReal_ofReal (by positivity),
    criticalRate,← div_lt_iff₀' hg,
    ← Real.rpow_lt_rpow_iff hp.le (by positivity) hd,← Real.rpow_mul (by positivity),
    one_div,inv_mul_cancel₀ hd.ne',Real.rpow_one]

theorem NormalizedSeries.ratio_finite (S : NormalizedSeries G h δ γ b) (hb : 0 < β)
    (hc : c ≠ ∞) : laplaceRatio δ γ β b c ≠ ∞ :=
  ENNReal.mul_ne_top (timePower_finite _ (div_pos S.rate hb)) (ENNReal.mul_ne_top hc S.finite)

variable [IsSFiniteKernel G]

theorem NormalizedSeries.coefficient (S : NormalizedSeries G h δ γ b) (A : SpectralPair κ h)
    (hb : 0 < β) (c : ℝ≥0∞) (n : ℕ) :
    c^n * Qterm G h β n = laplaceRatio δ γ β b c ^ n * (greenStep h)^[n] 1 0 := by
  rw [S.Q hb S.rate,Qterm_green A S.norm S.finite,laplaceRatio,mul_pow,mul_pow]
  ring

theorem NormalizedSeries.integrable (S : NormalizedSeries G h δ γ b) (hd : 0 < d)
    (A : SpectralPair κ h) (hn : ∀ x, 0 ≤ κ x) (D : Dalang h) (hC : C ≠ ∞) (hc : c ≠ ∞)
    (ht : criticalRate δ γ b c (rho h) < β) :
    laplace dt β (momentSeries G h C c) ≠ ∞ := by
  have hb : 0 < β := lt_of_le_of_lt
    (mul_nonneg S.rate.le (Real.rpow_nonneg ENNReal.toReal_nonneg _)) ht
  have hr : rho h ≠ ∞ := (green_symmetric hd A hn D).rayleigh_finite
  have hu := (ratio_lt_one S.degree S.rate hb
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hc S.finite) hr)).mpr ht
  rw [laplace_series S.meas hb]
  simp_rw [S.coefficient A hb]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hC (ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_pos.mpr hb).ne')) (green_upper hd A hn D (S.ratio_finite hb hc) hu)

theorem NormalizedSeries.even (S : NormalizedSeries G h δ γ b) (hd : 0 < d)
    (A : SpectralPair κ h) (hn : ∀ x, 0 ≤ κ x) (D : Dalang h) (H : HomogeneousSpectrum h a)
    (hc : c ≠ ∞) (hb : 0 < β) (ht : β < criticalRate δ γ b c (rho h)) :
    ∃ K : ℝ≥0∞, 0 < K ∧ ∀ n : ℕ, K ≤ c^(2*n+2) * Qterm G h β (2*n+2) := by
  let L := laplaceRatio δ γ β b c
  have hr : rho h ≠ ∞ := (green_symmetric hd A hn D).rayleigh_finite
  have hu : 1 < L * rho h := (one_lt_ratio S.degree S.rate hb
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hc S.finite) hr)).mpr ht
  have hl : L ≠ 0 := fun he => by simp [he] at hu
  have hi : L ≠ ∞ := S.ratio_finite hb hc
  have h₀ : L⁻¹ < rho h :=
    (ENNReal.mul_lt_mul_iff_right hl hi).mp (by rwa [ENNReal.mul_inv_cancel hl hi])
  obtain ⟨K,hK,_,he⟩ := green_lower hd A hn D H (ENNReal.inv_pos.mpr hi) h₀
  refine ⟨L^2*K,pos_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hl) hK.ne'),fun n => ?_⟩
  rw [S.coefficient A hb]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (he n) (L^(2*n+2)))
  rw [pow_add,show ∀ x y z v : ℝ≥0∞, x*y*(z*v) = y*z*(x*v) by intros; ring,
    ← mul_pow,ENNReal.mul_inv_cancel hl hi,one_pow,mul_one]

end BJ2026
