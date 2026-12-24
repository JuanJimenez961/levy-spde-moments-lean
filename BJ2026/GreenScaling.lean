module

public import BJ2026.GreenOrigin
public import BJ2026.SmallBox

/-!
# Dilation of the symmetric spectral kernel and propagation of positivity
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

structure HomogeneousSpectrum (h : Space d → ℂ) (a : ℝ) : Prop where
  meas : Measurable h
  scale : ∀ t, 0 < t → ∀ᵐ u ∂volume,
    symbolDensity h (t • u) = timePower (a-d) t * symbolDensity h u

theorem HomogeneousSpectrum.even_scale (b : HomogeneousSpectrum h a) (ht : 0 < t) :
    ∀ᵐ u ∂volume, evenDensity h (t • u) = timePower (a-d) t * evenDensity h u := by
  filter_upwards [b.scale t ht,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
    (b.scale t ht)] with u hu hv
  simp only [evenDensity,← smul_neg,hu,hv,mul_max_of_nonneg _ _ zero_le]

theorem green_monotone (u : Space d) (h : s ≤ t) : greenWeight t u ≤ greenWeight s u :=
  ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (by linarith))

theorem green_scale (ht : 0 < t) (x : Space d) :
    greenWeight (t^2) (t • x) = timePower (-2) t * greenWeight 1 x := by
  rw [greenWeight,angular_dilate ht,mul_pow,← mul_one (t^2),mul_assoc,one_mul,
    ← mul_add,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow ht.le,
    ENNReal.mul_inv (by left; positivity) (by left; finiteness),
    timePower,ENNReal.rpow_neg,ENNReal.rpow_two]
  rfl

theorem secondRow_scale (b : HomogeneousSpectrum h a) (ht : 0 < t) (ht' : t ≤ 1)
    (x : Space d) :
    secondRow h (t • x) ≤ timePower (2*a-d-2) t * secondRow h x := by
  have hm (x : Space d) : Measurable (fun y =>
      greenWeight 1 y * (evenDensity h (y-x) * evenDensity h y)) :=
    (greenWeight_meas 1).mul (((evenDensity_meas b.meas).comp (measurable_id.sub_const x)).mul
      (evenDensity_meas b.meas))
  rw [secondRow_eq b.meas,secondRow_eq b.meas,spatial_dilate (hm _) ht,
    ← lintegral_const_mul' _ _ (timePower_finite _ ht),
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg d)
      (ENNReal.ofReal_ne_top (r := t)))]
  apply lintegral_mono_ae
  filter_upwards [b.even_scale ht,
    (measurePreserving_sub_right volume x).quasiMeasurePreserving.ae (b.even_scale ht)]
    with y hy hx
  rw [← smul_sub,hy,hx]
  have hg := (green_monotone (t • y) (show t^2 ≤ 1 by nlinarith)).trans_eq (green_scale ht y)
  refine (mul_le_mul_right (mul_le_mul_left hg _) _).trans_eq ?_
  have he : timePower (2*a-d-2) t = timePower d t *
      (timePower (-2) t * (timePower (a-d) t * timePower (a-d) t)) := by
    simp only [timePower_mul _ _ ht]
    congr 1
    ring
  rw [he]
  unfold timePower
  ring

theorem green_reaches (A : SpectralPair κ h) (b : Dalang h) (H : HomogeneousSpectrum h a)
    (hp : 0 < rho h) : ReachesBalls (greenMeasure d) (greenJump h) := by
  obtain ⟨ε,hε,r,hr,he⟩ := secondRow_origin A b hp
  intro R
  let t := min 1 (r / (|R|+1))
  have ht : 0 < t := lt_min zero_lt_one (by positivity)
  refine ⟨ε / timePower (2*a-d-2) t,ENNReal.div_pos hε.ne' (timePower_finite _ ht),fun x hx => ?_⟩
  have h₀ : ‖t • x‖ < r := by
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    have h₁ : t ≤ r / (|R|+1) := min_le_right _ _
    exact (mul_lt_mul_of_pos_left (by linarith [le_abs_self R] : ‖x‖ < |R|+1) ht).trans_le
      ((le_div_iff₀ (by positivity)).mp h₁)
  exact ENNReal.div_le_of_le_mul' ((he _ h₀).trans (secondRow_scale H ht (min_le_left _ _) x))

theorem green_lower (hd : 0 < d) (A : SpectralPair κ h) (hn : ∀ x, 0 ≤ κ x)
    (b : Dalang h) (H : HomogeneousSpectrum h a) (hc : 0 < c) (hc' : c < rho h) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ∞ ∧ ∀ n : ℕ, C*c^(2*n) ≤
      (greenStep h)^[2*n+2] 1 0 :=
  walk_lower (green_symmetric hd A hn b) (green_reaches A b H (hc.trans hc')) hc hc'

theorem green_upper (hd : 0 < d) (A : SpectralPair κ h) (hn : ∀ x, 0 ≤ κ x)
    (b : Dalang h) (hc : c ≠ ∞) (hr : c * rho h < 1) :
    (∑' n : ℕ, c^n * (greenStep h)^[n] 1 0) ≠ ∞ := by
  obtain ⟨_,hC,hb⟩ := walk_upper (green_vanishing_step hd A hn b) hc hr
  exact ne_top_of_le_ne_top hC (hb 0)

end BJ2026
