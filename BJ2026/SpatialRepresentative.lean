module

public import BJ2026.AutoSpectrum

/-!
# Assumption A2, including the exceptional set of a singular covariance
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

/-- Usual off-origin representatives. For a product they are imposed factor by factor.
The extended value used against a spatial measure is always auto κ. -/
structure A2 (κ : Space d → ℝ) (h : Space d → ℂ) (f : Space d → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ κ x
  even : Function.Even κ
  spectral : ∀ x, onPositiveAxis (h x)
  kernel_cont : ∀ x, x ≠ 0 → ContinuousAt κ x
  cov_cont : ∀ x, x ≠ 0 → ContinuousAt f x
  cov_even : Function.Even f

theorem A2.continuity (B : A2 κ h f) [NeZero d] :
    (∀ᵐ x ∂volume, ContinuousAt κ x) ∧ (∀ᵐ x ∂volume, ContinuousAt f x) := by
  have he : ∀ᵐ x : Space d, x ≠ 0 := ae_iff.mpr (by simp)
  exact ⟨he.mono B.kernel_cont,he.mono B.cov_cont⟩

theorem tempered.testLaw (hk : tempered k) :
    (BJ2026.testLaw k).HasTemperateGrowth := by
  obtain ⟨n,hi⟩ := hk.weight
  refine ⟨n,?_⟩
  rw [BJ2026.testLaw,spatialLaw]
  change Integrable _ (volume.withDensity fun x => (‖k x‖₊ : ℝ≥0∞))
  rw [integrable_withDensity_iff_integrable_coe_smul hk.1.nnNorm]
  have he (x : Space d) := Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖) (n:ℝ)
  simpa only [he,
    Real.rpow_natCast,coe_nnNorm,smul_eq_mul,wt,div_eq_mul_inv] using hi

def spectralLaw (h : Space d → ℂ) := volume.withDensity (symbolDensity h)

theorem spectralLaw_tempered (A : A1 κ h f) : (spectralLaw h).HasTemperateGrowth := by
  have he : spectralLaw h = testLaw (fun x => ‖h x‖ ^ 2) := by
    simp only [spectralLaw,testLaw,spatialLaw,funext (density_ennreal h),Real.eNorm_of_nonneg (sq_nonneg _)]
  rw [he]
  exact A.b.testLaw

theorem spectralLaw_integral (hm : Measurable h) (φ : Space d → ℂ) :
    (∫ x, φ x ∂spectralLaw h) = ∫ x, φ x * (↑(‖h x‖ ^ 2 : ℝ) : ℂ) := by
  rw [spectralLaw,integral_withDensity_eq_integral_toReal_smul (symbolDensity_meas hm)
    (ae_of_all _ fun x => by rw [density_ennreal]; exact ENNReal.ofReal_lt_top)]
  simp only [density_ennreal,ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul,mul_comm]

theorem A1.power_two (A : A1 κ h f) (hn : ∀ x, 0 ≤ κ x) :
    A3 κ 2 (spectralLaw h) := by
  have ha := A.autocorrelation hn
  have he : (fun r => (powerKernel κ 2 r).toReal) =ᵐ[volume] f := by
    filter_upwards [ha] with r hr
    simp only [powerKernel_two,hr,ENNReal.toReal_ofReal (A.pos _)]
  refine ⟨?_,?_,spectralLaw_tempered A,fun φ => ?_⟩
  · rw [powerKernel_two]
    exact ha.mono fun x hx => hx.trans_ne ENNReal.ofReal_ne_top
  · obtain ⟨_,l,hl,hi⟩ := A.c.kernel
    refine ⟨(powerKernel_meas A.a.kernel.1 _).ennreal_toReal,l,hl,hi.congr ?_⟩
    exact he.symm.mono fun x hx => by dsimp only at hx ⊢; rw [hx]
  · rw [spectralLaw_integral A.a.symbol.1,← A.c.eq.test]
    exact integral_congr_ae (he.mono fun x hx => by dsimp only at hx ⊢; rw [hx])

end BJ2026
