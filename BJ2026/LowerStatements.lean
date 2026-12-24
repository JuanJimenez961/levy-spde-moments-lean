module

public import BJ2026.AngularCondition

/-!
# The two lower bounds, with the coefficient hypotheses kept separate
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {Z Y U : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)}
    {p q t T β η : ℝ} {C : ℝ≥0∞} {a : ST d}

variable {ν : Measure ℝ} {μ μ' : Measure ℝ} {α : ℝ}

variable {e : Equation} {V : LevyIntegration.Field d Ω} {L : ℝ≥0} {f : ℝ → ℝ} {D : ℝ≥0∞}


variable {M H : ℝ → ℝ≥0∞} {X : ℕ → LevyIntegration.Field d Ω} {K : ℝ≥0∞}

variable {h : Space d → ℂ} {c : Space d → ℝ} {W : ColoredFamily d Ω}

open scoped RealInnerProductSpace
variable {R : NoiseSet d → ℝ≥0 → Ω → ℝ} {n : ℕ} {x y : Space d} {l θ : ℝ}
  {g : ℝ → Space d → ℝ} {J : Dynamics}

variable [IsSFiniteKernel G]

/-- Theorem 6.1. The one-sided coefficient hypothesis applies for
positive and negative arguments. The initial value need only be nonzero. -/
theorem FundamentalModel.lower (B : FundamentalModel G J) (hw : ξ.White)
    (hv : 0 < ξ.variance) (a₁ : A1 κ h c) (a₂ : SpatialA2 κ h c) (D : Dalang h)
    (s : MildOn ξ G κ e Z) (hu : UniformMoment P 2 Z)
    (hb : e.b = 0) (hη : e.η ≠ 0)
    (hl : 0 < l) (hσ : ∀ r, l * |r| ≤ e.σ r) (hd : AngularDecreasing h)
    (hc : J.boxCondition h (ξ.variance * ‖l‖ₑ^2)) (x : Space d) :
    0 < lyapunov P 2 Z x := by
  have b := B.hypothesis D
  rw [← freeExtension_lyapunov P 2 e.η Z x]
  exact lowerExponent hw hv.ne' (b.data a₁.a a₂.nonneg a₂.even) a₁.a b.rapid a₂.nonneg
    s.extension ((freeExtension_uniform _ _ _ _).mpr hu) hb hη ⟨hl,hσ⟩ hd.density
    (B.lowerCondition D.meas hc) x

/-- Corollary 7.5. The coefficient may change sign. -/
theorem FundamentalModel.andersonPositive (B : FundamentalModel G J) (hw : ξ.White)
    (hv : 0 < ξ.variance) (a₁ : A1 κ h c) (a₂ : SpatialA2 κ h c) (D : Dalang h)
    (s : MildOn ξ G κ e Z) (hu : UniformMoment P 2 Z)
    (hb : e.b = 0) (hη : e.η ≠ 0)
    (hl : l ≠ 0) (hσ : ∀ r, e.σ r = l*r) (hd : AngularDecreasing h)
    (hc : J.boxCondition h (ξ.variance * ‖l‖ₑ^2)) (x : Space d) :
    0 < lyapunov P 2 Z x := by
  have b := B.hypothesis D
  rw [← freeExtension_lyapunov P 2 e.η Z x]
  exact anderson_positive hw hv.ne' (b.data a₁.a a₂.nonneg a₂.even) a₁.a b.rapid a₂.nonneg
    s.extension ((freeExtension_uniform _ _ _ _).mpr hu) hb hη hl hσ hd.density
    (B.lowerCondition D.meas hc) x

theorem FundamentalModel.angular_second (B : FundamentalModel G J) (hw : ξ.White)
    (a₁ : A1 κ h c) (a₂ : SpatialA2 κ h c) (D : Dalang h)
    (s : MildOn ξ G κ e Z) (hu : UniformMoment P 2 Z)
    (hb : e.b = 0) (hl : ∀ r, e.σ r = l*r) (ht : 0 ≤ t) (x : Space d) :
    moment P 2 (pt Z (t,x)) =
      ‖e.η‖ₑ^2 * (1 + ∑' n : ℕ, (ξ.variance * ‖l‖ₑ^2)^(n+1) * angularJ G h (n+1) t) ∧
    ∀ n, angularJ G h n t ≠ ∞ := by
  simp_rw [angularJ_eq D.meas]
  obtain ⟨h₁,h₂⟩ := B.second hw a₁ a₂ D s hu hb hl ht x
  exact ⟨h₁,fun n => (h₂ n).1⟩

theorem FundamentalModel.angular_laplace (B : FundamentalModel G J) (hw : ξ.White)
    (a₁ : A1 κ h c) (a₂ : SpatialA2 κ h c) (D : Dalang h)
    (s : MildOn ξ G κ e Z) (hu : UniformMoment P 2 Z)
    (hb : e.b = 0) (hl : ∀ r, e.σ r = l*r) (hβ : 0 < β) (x : Space d) :
    laplace dt β (fun t => moment P 2 (pt Z (t,x))) =
      ‖e.η‖ₑ^2 * (ENNReal.ofReal β)⁻¹ *
        ∑' n : ℕ, (ξ.variance * ‖l‖ₑ^2)^n * angularQ G h β n := by
  simp_rw [angularQ_eq D.meas,Qterm_product D.meas]
  exact B.laplace_second hw a₁ a₂ D s hu hb hl hβ x

theorem MildOn.nonlinearWeak (s : MildOn ξ G κ e Z) (hu : UniformMoment P 2 Z)
    (b : IntermittencyCase G κ) (hw : ξ.White) (hv : 0 < ξ.variance)
    (hb : e.b = 0) (hη : e.η ≠ 0) (hl : 0 < l) (hσ : ∀ r, l * |r| ≤ e.σ r)
    (hm : ∀ p, 2 ≤ p → markMoment ξ.ν p ≠ ∞) : WeaklyIntermittent P Z :=
  (freeExtension_weak P e.η Z).mp (BJ2026.nonlinearWeak b hw hv.ne' s.extension
    ((freeExtension_uniform _ _ _ _).mpr hu) hb hη ⟨hl,hσ⟩ hm)

theorem MildOn.andersonWeak (s : MildOn ξ G κ e Z) (hu : UniformMoment P 2 Z)
    (b : IntermittencyCase G κ) (hw : ξ.White) (hv : 0 < ξ.variance)
    (hb : e.b = 0) (hη : e.η ≠ 0) (hl : 0 < l) (hσ : ∀ r, e.σ r = l*r)
    (hm : ∀ p, 2 ≤ p → markMoment ξ.ν p ≠ ∞) : WeaklyIntermittent P Z :=
  (freeExtension_weak P e.η Z).mp (BJ2026.andersonWeak b hw hv.ne' s.extension
    ((freeExtension_uniform _ _ _ _).mpr hu) hb hη hl hσ hm)

end BJ2026
