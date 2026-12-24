module

public import BJ2026.GaussianMoment

/-!
# Gaussian comparison for second moments and Theorem 7.9
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace Topology
variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {s t : ℝ≥0} {A C : Set Ω} {B D : Set (ST d)} {X : Ω → ℝ}

variable {w : GaussianWhite d P} {Z Y : LevyIntegration.Field d Ω}
  {G : Kernel ℝ (Space d)} {κ : Space d → ℝ} {a : ST d} {T θ η : ℝ}

variable {U V : LevyIntegration.Field d Ω} {C D₀ : ℝ≥0∞} {β : ℝ}
  {Seq : ℕ → LevyIntegration.Field d Ω}

variable {h : Space d → ℂ} {α a₀ : ℝ} {L : Dynamics} [IsSFiniteKernel G]

/-- The two solutions may be defined on different probability spaces. -/
theorem second_moment_comparison {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {ξ : Noise d Q} {V : LevyIntegration.Field d Ω'} {e : Equation} {l : ℝ}
    (hw : ξ.White) (s : Mild ξ G κ e V) (hu : UniformMoment Q 2 V)
    (g : GaussianSolution w G κ e.η θ Z) (b : KernelData G κ)
    (A : SpectralPair κ h) (br : ∀ t, 0 < t → RapidMeasure (G t)) (hn : ∀ x, 0 ≤ κ x)
    (hb : e.b = 0) (hl : ∀ r, e.σ r = l*r) (he : θ^2 = ξ.variance.toReal * l^2)
    (t : ℝ) (x : Space d) :
    moment Q 2 (pt V (t,x)) = moment P 2 (pt Z (t,x)) := by
  have hθ : ‖θ‖ₑ^2 = ξ.variance * ‖l‖ₑ^2 := by
    rw [← ofReal_sq,he,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hw.finite,ofReal_sq]
  rw [anderson_second s hu hw b A br hn hb hl,g.second b A br hn,momentSeries,hθ]

theorem gaussian_spectral_limit (B : FundamentalModel G L) (s : GaussianSolution w G κ η θ Z)
    (A : SpectralPair κ h) (hn : ∀ x, 0 ≤ κ x) (he : Function.Even κ)
    (D : Dalang h) (H : HomogeneousSpectrum h a₀) (ha : a₀ < 2)
    (hη : η ≠ 0) (x : Space d) :
    Tendsto (scaledLog (fun t => moment P 2 (pt Z (t,x)))) atTop
      (𝓝 (L.spectralRate a₀ (θ^2) (rho h).toReal : EReal)) := by
  have bg := B.hypothesis D
  have ht := series_spectral_limit B.symbol B.dim A hn D H ha (initial_positive hη)
    (ENNReal.pow_ne_top eNorm_ne_top) (ENNReal.pow_ne_top (eNorm_ne_top (x := θ)) (n := 2))
  rw [amplitude_real] at ht
  simp_rw [s.second (bg.data A hn he) A bg.rapid hn]
  exact ht

/-- Theorem 7.9. The normalization uses the Riesz potential R_{d,α}. -/
theorem gaussianRiesz (B : FundamentalModel G L) (s : GaussianSolution w G (riesz d (α/2)) η θ Z)
    (ha : 0 < α) (hd : α < d) (hD : (d:ℝ)-α < 2) (hη : η ≠ 0) (_hθ : 0 < θ) (x : Space d) :
    Tendsto (scaledLog (fun t => moment P 2 (pt Z (t,x)))) atTop
      (𝓝 (L.spectralRate (d-α) (θ^2) (rieszRho d α).toReal : EReal)) := by
  rw [(rieszRho_eq ha hd hD).1]
  exact gaussian_spectral_limit B s (riesz_A1 ha hd).a
    (riesz_nonneg (by positivity) (by linarith)) (riesz_even _ _) (riesz_dalang ha hd hD)
    (riesz_homogeneous ha hd) hD hη x

end BJ2026
