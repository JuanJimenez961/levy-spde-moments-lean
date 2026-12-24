module

public import BJ2026.GreenScaling

/-!
# Homogeneous heat and wave increments in the frequency recursion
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

/-- The change of scale includes the Jacobian of one time and one frequency variable. -/
structure Similarity (G : Kernel ℝ (Space d)) (h : Space d → ℂ) (δ : ℝ) : Prop where
  meas : Measurable h
  scale : ∀ t, 0 < t → ∃ r : ℝ, 0 < r ∧ ∀ s, 0 < s → ∀ ζ, ∀ᵐ ξ ∂volume,
    ENNReal.ofReal t * timePower d r * freqWeight (G (t*s)) h (r • ζ) (r • ξ) =
    timePower δ t * freqWeight (G s) h ζ ξ

theorem freqWeight_factor (μ : Measure (Space d)) (h : Space d → ℂ) (ζ ξ : Space d) :
    freqWeight μ h ζ ξ = ‖measureFT μ (ξ+ζ)‖ₑ ^ (2:ℝ) * symbolDensity h ξ := by
  rw [freqWeight,eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ zero_lt_two.le]
  rfl

theorem HomogeneousSpectrum.similarity (H : HomogeneousSpectrum h a)
    (b : ∀ t, 0 < t → ∀ s, 0 < s → ∀ x,
      ‖measureFT (G (t*s)) ((t^r) • x)‖ₑ ^ (2:ℝ) =
      timePower q t * ‖measureFT (G s) x‖ₑ ^ (2:ℝ))
    (he : 1+r*a+q = δ) : Similarity G h δ := by
  refine ⟨H.meas,fun t ht => ⟨t^r,by positivity,fun s hs ζ => ?_⟩⟩
  have hp : 0 < t^r := by positivity
  filter_upwards [H.scale _ hp] with ξ hξ
  rw [freqWeight_factor,freqWeight_factor,← smul_add,b t ht s hs,hξ]
  have hc : ENNReal.ofReal t * timePower d (t^r) * (timePower q t * timePower (a-d) (t^r)) =
      timePower δ t := by
    have h₀ : ENNReal.ofReal t = timePower 1 t := by simp [timePower]
    have hd (z : ℝ) : timePower z (t^r) = timePower (r*z) t := by
      rw [← timePower_pow,timePower,timePower,ENNReal.ofReal_rpow_of_pos ht]
    rw [h₀,hd,hd,timePower_mul _ _ ht,timePower_mul _ _ ht,timePower_mul _ _ ht,← he]
    congr 1
    ring
  rw [← hc]
  ring

theorem HeatSymbol.similarity (b : HeatSymbol G) (H : HomogeneousSpectrum h a) :
    Similarity G h (1-a/2) := by
  refine H.similarity (r := -1/2) (q := 0) ?_ (by ring)
  intro t ht s hs x
  have hr : 0 < t^(-1/2:ℝ) := by positivity
  rw [b _ (mul_pos ht hs),b s hs,angular_dilate hr,timePower,ENNReal.rpow_zero,one_mul,
    heatFactor_sq,heatFactor_sq,expo,expo,mul_pow,← Real.rpow_mul_natCast ht.le]
  norm_num
  rw [Real.rpow_neg_one]
  congr 2
  field_simp

theorem WaveSymbol.similarity (b : WaveSymbol G) (H : HomogeneousSpectrum h a) :
    Similarity G h (3-a) := by
  refine H.similarity (r := -1) (q := 2) ?_ (by ring)
  intro t ht s hs x
  rw [b _ (mul_pos ht hs),b s hs,Real.rpow_neg_one,angular_dilate (inv_pos.mpr ht)]
  have he : waveFactor (t*s) (t⁻¹ * angular x) = t * waveFactor s (angular x) := by
    rw [waveFactor_sinc,waveFactor_sinc,mul_assoc,
      show t*s*(t⁻¹*angular x) = s*angular x by field_simp]
  rw [he,Complex.ofReal_mul,eNorm_mul,eNorm_complex_ofReal,Real.eNorm_of_nonneg ht.le,
    ENNReal.mul_rpow_of_nonneg _ _ zero_lt_two.le]
  rfl

end BJ2026
