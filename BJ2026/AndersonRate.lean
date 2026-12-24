module

public import BJ2026.RieszRayleigh

/-!
# The model kernels and the exponent for the Lévy Anderson solution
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

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {Z Y : LevyIntegration.Field d Ω} {e : Equation} {L : Dynamics} {η l θ : ℝ}

/-- The fundamental solutions in the dimensions of the Anderson models. -/
inductive FundamentalModel : {d : ℕ} → Kernel ℝ (Space d) → Dynamics → Prop
  | heat {d : ℕ} (hd : 0 < d) : FundamentalModel (heatG d) .heat
  | wave1 : FundamentalModel waveG1 .wave
  | wave2 : FundamentalModel waveG2 .wave

theorem FundamentalModel.dim (b : FundamentalModel G L) : 0 < d := by
  cases b with
  | heat hd => exact hd
  | _ => decide

theorem FundamentalModel.symbol (b : FundamentalModel G L) : L.symbol G := by
  cases b with
  | heat => exact heatG_symbol _
  | wave1 => exact waveG1_symbol
  | wave2 => exact waveG2_symbol

theorem FundamentalModel.hypothesis (b : FundamentalModel G L) (D : Dalang h) :
    HypothesisB G h := by
  cases b with
  | heat hd => exact heat_hypothesis hd D
  | wave1 => exact wave1_hypothesis D
  | wave2 => exact wave2_hypothesis D

theorem initial_positive (he : η ≠ 0) : 0 < ‖η‖ₑ^2 :=
  pos_iff_ne_zero.mpr (pow_ne_zero _ (eNorm_pos.mpr he).ne')

theorem amplitude_real (l : ℝ) : (‖l‖ₑ^2).toReal = l^2 := by
  rw [← ofReal_sq,ENNReal.toReal_ofReal (sq_nonneg _)]

variable [IsSFiniteKernel G]

theorem anderson_spectral_limit (B : FundamentalModel G L)
    (hw : ξ.White) (s : Mild ξ G κ e Z) (hu : UniformMoment P 2 Z)
    (A : SpectralPair κ h) (hn : ∀ x, 0 ≤ κ x) (he : Function.Even κ)
    (D : Dalang h) (H : HomogeneousSpectrum h a) (ha : a < 2)
    (hη : e.η ≠ 0) (hb : e.b = 0) (hl : ∀ r, e.σ r = l*r) (x : Space d) :
    Tendsto (scaledLog (fun t => moment P 2 (pt Z (t,x)))) atTop
      (𝓝 (L.spectralRate a (ξ.variance.toReal * l^2) (rho h).toReal : EReal)) := by
  have bg := B.hypothesis D
  have h₀ := anderson_second s hu hw (bg.data A hn he) A bg.rapid hn hb hl
  have ht := series_spectral_limit B.symbol B.dim A hn D H ha (initial_positive hη)
    (ENNReal.pow_ne_top eNorm_ne_top) (ENNReal.mul_ne_top hw.finite
      (ENNReal.pow_ne_top (eNorm_ne_top (x := l)) (n := 2)))
  rw [ENNReal.toReal_mul,amplitude_real] at ht
  simp_rw [h₀]
  exact ht

/-- Corollary 7.10. This is the supremum over real unit vectors in angular frequency. -/
theorem levyRiesz (B : FundamentalModel G L)
    (hw : ξ.White) (s : Mild ξ G (riesz d (α/2)) e Z) (hu : UniformMoment P 2 Z)
    (ha : 0 < α) (hd : α < d) (_ha₂ : α < 2) (hD : (d:ℝ)-α < 2)
    (hη : e.η ≠ 0) (hb : e.b = 0) (_hl : 0 < l) (he : ∀ r, e.σ r = l*r) (x : Space d) :
    Tendsto (scaledLog (fun t => moment P 2 (pt Z (t,x)))) atTop
      (𝓝 (L.spectralRate (d-α) (ξ.variance.toReal * l^2) (rieszRho d α).toReal : EReal)) := by
  rw [(rieszRho_eq ha hd hD).1]
  exact anderson_spectral_limit B hw s hu (riesz_A1 ha hd).a
    (riesz_nonneg (by positivity) (by linarith)) (riesz_even _ _) (riesz_dalang ha hd hD)
    (riesz_homogeneous ha hd) hD hη hb he x

end BJ2026
