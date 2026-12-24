module

public import BJ2026.HomogeneousDistribution

/-!
# Regular representatives of a homogeneous distribution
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


theorem weakTransform_null (d : ℕ) :
    WeakTransform (fun _ : Space d => 0) (fun _ => 0) :=
  ⟨(integrable_zero _ _ _).locallyIntegrable,(integrable_zero _ _ _).locallyIntegrable,
    fun _ => by simp⟩

theorem SpectralPair.vanish_iff (A : SpectralPair f h) :
    f =ᵐ[volume] 0 ↔ h =ᵐ[volume] 0 := by
  refine ⟨fun h₀ => A.eq.unique_right (weakTransform_null d) ?_,fun h₀ => ?_⟩
  · filter_upwards [h₀] with x hx
    simp [hx]
  · filter_upwards [A.eq.unique_left (weakTransform_null d) h₀] with x hx
    exact Complex.ofReal_eq_zero.mp hx

theorem A1.vanish_iff (A : A1 κ h f) :
    f =ᵐ[volume] 0 ↔ h =ᵐ[volume] 0 := by
  rw [A.c.vanish_iff]
  apply eventually_congr
  filter_upwards with x
  simp

theorem SpectralPair.regular (A : SpectralPair f h) :
    LocalDistributionRep (𝓕⁻ A.symbol.distribution) (fun x => (f x : ℂ)) := by
  refine ⟨A.eq.left,fun φ _ => ?_⟩
  rw [TemperedDistribution.fourierInv_apply,A.symbol.distribution_apply,A.eq.inverse]

theorem SpectralPair.degree_lt_dim [NeZero d] (A : SpectralPair f h)
    (H : SpatialHomogeneity f a) (hn : ¬ f =ᵐ[volume] 0) : a < (d : ℝ) := by
  by_contra! ha
  have hh := A.symbol.inverse_degree ((A.scale_iff _).mp H)
  exact A.symbol.inverse_nonzero (mt A.vanish_iff.mpr hn)
    (hh.regular_zero (by linarith) A.regular)

end BJ2026
