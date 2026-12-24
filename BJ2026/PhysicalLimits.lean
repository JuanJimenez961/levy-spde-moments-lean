module

public import BJ2026.PhysicalGaussian
public import BJ2026.HomogeneousExponent
public import BJ2026.VanishingColor
public import BJ2026.SpectralDegree

/-!
# Theorems 7.7 to 7.10 on the physical time domain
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

variable {w : GaussianWhite d P} {a₀ : ℝ}

theorem freeExtension_log (P : Measure Ω) (p η : ℝ)
    (Z : LevyIntegration.Field d Ω) (x : Space d) :
    scaledLog (fun t => moment P p (pt (freeExtension η Z) (t,x))) =ᶠ[atTop]
      scaledLog (fun t => moment P p (pt Z (t,x))) := by
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp only [scaledLog,freeExtension_pt Z η (a := (t,x)) ht]

theorem Dynamics.rate_freeExtension (J : Dynamics) (P : Measure Ω) (p η : ℝ)
    (Z : LevyIntegration.Field d Ω) (x : Space d) (r : ℝ) :
    J.rateStatement (fun t => moment P p (pt (freeExtension η Z) (t,x))) r →
    J.rateStatement (fun t => moment P p (pt Z (t,x))) r := by
  cases J with
  | heat => exact fun H => Tendsto.congr' (freeExtension_log P p η Z x) H
  | wave => exact fun H => (limsup_congr (freeExtension_log P p η Z x)).symm.trans H

variable [IsSFiniteKernel G]

theorem GaussianOn.exponent (s : GaussianOn w G κ η θ Z) (B : FundamentalModel G J)
    (a₁ : A1 κ h c) (a₂ : SpatialA2 κ h c) (D : Dalang h)
    (H : SpatialHomogeneity c a₀) (hp : 0 < a₀) (ha : a₀ < min (d:ℝ) 2)
    (hη : η ≠ 0) (hθ : 0 < θ) (x : Space d) :
    J.rateStatement (fun t => moment P 2 (pt Z (t,x)))
      (J.gaussianRate a₀ θ (variationalEnergy c)) :=
  J.rate_freeExtension P 2 η Z x _ (gaussianExponent B s.extension a₁
    a₂.nonneg a₂.even D H hp ha hη hθ x)

theorem MildOn.levy_exponent (s : MildOn ξ G κ e Z) (hu : UniformMoment P 2 Z)
    (B : FundamentalModel G J) (hw : ξ.White)
    (a₁ : A1 κ h c) (a₂ : SpatialA2 κ h c) (D : Dalang h)
    (H : SpatialHomogeneity κ ((d:ℝ)-α/2)) (hp : 0 < α) (hd : α < d)
    (hn : ¬ κ =ᵐ[volume] 0) (hη : e.η ≠ 0) (hb : e.b = 0)
    (hpos : 0 < l) (hl : ∀ r, e.σ r = l*r) (x : Space d) :
    (d:ℝ)-α < 2 ∧
    J.rateStatement (fun t => moment P 2 (pt Z (t,x)))
      (J.variationalRate (d-α) (ξ.variance.toReal * l^2) (variationalEnergy c)) := by
  have ha := (a₁.a.homogeneous H).degree_lt_two D (mt a₁.a.vanish_iff.mpr hn)
  exact ⟨ha,J.rate_freeExtension P 2 e.η Z x _
    (levyExponent B hw s.extension ((freeExtension_uniform _ _ _ _).mpr hu)
      a₁ a₂.nonneg a₂.even D H hp hd ha hη hb hpos hl x)⟩

theorem GaussianOn.null_rate (s : GaussianOn w G κ η θ Z) (a₁ : A1 κ h c)
    (h₀ : c =ᵐ[volume] 0) (hη : η ≠ 0) (x : Space d) :
    Tendsto (scaledLog (fun t => moment P 2 (pt Z (t,x)))) atTop (𝓝 0) :=
  (s.extension.null_rate a₁ h₀ hη x).congr' (freeExtension_log P 2 η Z x)

theorem MildOn.null_rate (s : MildOn ξ G κ e Z) (hk : Measurable κ)
    (h₀ : κ =ᵐ[volume] 0) (hb : e.b = 0) (hη : e.η ≠ 0) (x : Space d) :
    Tendsto (scaledLog (fun t => moment P 2 (pt Z (t,x)))) atTop (𝓝 0) :=
  (s.extension.null_rate hk h₀ hb hη x).congr' (freeExtension_log P 2 e.η Z x)

theorem GaussianOn.riesz_limit (s : GaussianOn w G (riesz d (α/2)) η θ Z)
    (B : FundamentalModel G J) (ha : 0 < α) (hd : α < d) (hD : (d:ℝ)-α < 2)
    (hη : η ≠ 0) (hθ : 0 < θ) (x : Space d) :
    Tendsto (scaledLog (fun t => moment P 2 (pt Z (t,x)))) atTop
      (𝓝 (J.spectralRate (d-α) (θ^2) (rieszRho d α).toReal : EReal)) :=
  (gaussianRiesz B s.extension ha hd hD hη hθ x).congr' (freeExtension_log P 2 η Z x)

theorem MildOn.riesz_limit (s : MildOn ξ G (riesz d (α/2)) e Z) (hu : UniformMoment P 2 Z)
    (B : FundamentalModel G J) (hw : ξ.White)
    (ha : 0 < α) (hd : α < d) (ha₂ : α < 2) (hD : (d:ℝ)-α < 2)
    (hη : e.η ≠ 0) (hb : e.b = 0) (hpos : 0 < l) (he : ∀ r, e.σ r = l*r) (x : Space d) :
    Tendsto (scaledLog (fun t => moment P 2 (pt Z (t,x)))) atTop
      (𝓝 (J.spectralRate (d-α) (ξ.variance.toReal * l^2) (rieszRho d α).toReal : EReal)) :=
  (levyRiesz B hw s.extension ((freeExtension_uniform _ _ _ _).mpr hu) ha hd ha₂ hD
    hη hb hpos he x).congr' (freeExtension_log P 2 e.η Z x)

end BJ2026
