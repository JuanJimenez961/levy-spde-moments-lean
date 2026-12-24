module

public import BJ2026.VariationalRate

/-!
# Theorem 7.7 and Corollary 7.8 with the physical variational constant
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

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {w : GaussianWhite d P} {Z : LevyIntegration.Field d Ω} {e : Equation}
  {L : Dynamics} {η l θ : ℝ} [IsSFiniteKernel G]

/-- Theorem 7.7. The Gaussian noise has coefficient θ, with covariance multiplied by θ².
The variational problem uses real H¹ functions of mass one. -/
theorem gaussianExponent (B : FundamentalModel G L) (s : GaussianSolution w G κ η θ Z)
    (A : A1 κ h f) (hn : ∀ x, 0 ≤ κ x) (he : Function.Even κ) (D : Dalang h)
    (H : SpatialHomogeneity f a) (_hp : 0 < a) (ha : a < min (d:ℝ) 2)
    (hη : η ≠ 0) (hθ : 0 < θ) (x : Space d) :
    L.rateStatement (fun t => moment P 2 (pt Z (t,x)))
      (L.gaussianRate a θ (variationalEnergy f)) := by
  have ha' := (lt_min_iff.mp ha).2
  rw [L.gaussianRate_eq hθ.le,L.variationalRate_eq A (green_symmetric B.dim A.a hn D)
    H ha' (sq_nonneg θ)]
  exact L.rate_of_limit (gaussian_spectral_limit B s A.a hn he D
    ((A.scale_iff _).mp H) ha' hη x)

/-- Corollary 7.8. Only the variance of the Lévy measure enters the exponent. -/
theorem levyExponent (B : FundamentalModel G L) (hw : ξ.White) (s : Mild ξ G κ e Z)
    (hu : UniformMoment P 2 Z) (A : A1 κ h f) (hn : ∀ x, 0 ≤ κ x)
    (he : Function.Even κ) (D : Dalang h)
    (H : SpatialHomogeneity κ ((d:ℝ)-α/2)) (_hp : 0 < α) (_hd : α < d)
    (ha : (d:ℝ)-α < 2) (hη : e.η ≠ 0) (hb : e.b = 0) (_hl : 0 < l)
    (hl : ∀ r, e.σ r = l*r) (x : Space d) :
    L.rateStatement (fun t => moment P 2 (pt Z (t,x)))
      (L.variationalRate (d-α) (ξ.variance.toReal * l^2) (variationalEnergy f)) := by
  rw [L.variationalRate_eq A (green_symmetric B.dim A.a hn D) (A.homogeneous H)
    ha (by positivity)]
  exact L.rate_of_limit (anderson_spectral_limit B hw s hu A.a hn he D (A.a.homogeneous H)
    ha hη hb hl x)

end BJ2026
