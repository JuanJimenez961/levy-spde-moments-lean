module

public import BJ2026.AndersonExpansion
public import BJ2026.SeriesInitial

/-!
# Corollary 7.4 for a solution on nonnegative times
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

theorem MildOn.second (s : MildOn ξ G κ e Z) (hu : UniformMoment P 2 Z)
    (hw : ξ.White) (b : KernelData G κ) (a : SpectralPair κ h)
    (br : ∀ t, 0 < t → RapidMeasure (G t)) (hn : ∀ v, 0 ≤ κ v)
    (hb : e.b = 0) (hl : ∀ r, e.σ r = l*r) (ht : 0 ≤ t) (x : Space d) :
    moment P 2 (pt Z (t,x)) = momentSeries G h (‖e.η‖ₑ^2) (ξ.variance * ‖l‖ₑ^2) t := by
  have H := anderson_second s.extension ((freeExtension_uniform _ _ _ _).mpr hu)
    hw b a br hn hb hl t x
  rw [freeExtension_pt _ _ (a := (t,x)) ht] at H
  exact H

/-- The domains are the open time simplex and the product of n copies
of the spatial spectrum. Every individual integral is finite. -/
theorem FundamentalModel.second (B : FundamentalModel G J) (hw : ξ.White)
    (a₁ : A1 κ h c) (a₂ : SpatialA2 κ h c) (D : Dalang h)
    (s : MildOn ξ G κ e Z) (hu : UniformMoment P 2 Z)
    (hb : e.b = 0) (hl : ∀ r, e.σ r = l*r) (ht : 0 ≤ t) (x : Space d) :
    moment P 2 (pt Z (t,x)) =
      ‖e.η‖ₑ^2 * (1 + ∑' n : ℕ, (ξ.variance * ‖l‖ₑ^2)^(n+1) * Jterm G h (n+1) t) ∧
    ∀ n, Jterm G h n t ≠ ∞ ∧
      Jterm G h n t =
        ∫⁻ u in timeSimplex n t,
          ∫⁻ z, ∏ i, ‖measureFT (G (nextTime u t i - u i)) (prefixFreq z i)‖ₑ ^ (2:ℝ)
            ∂tensorMeasure (spectralLaw h) n ∂tensorMeasure volume n := by
  have b := B.hypothesis D
  have k := b.data a₁.a a₂.nonneg a₂.even
  refine ⟨(s.second hu hw k a₁.a b.rapid a₂.nonneg hb hl ht x).trans
    (momentSeries_split _ _ _ _ _),fun n => ⟨?_,Jterm_simplex a₁.a.symbol.1 n t⟩⟩
  let _ := freqChain_finite a₁.a b.rapid k.linear n t
  exact measure_ne_top (freqChain G h n t) univ

/-- The left side is the actual second moment of the solution. The
identity permits infinite Laplace transforms and does not divide by η. -/
theorem FundamentalModel.laplace_second (B : FundamentalModel G J) (hw : ξ.White)
    (a₁ : A1 κ h c) (a₂ : SpatialA2 κ h c) (D : Dalang h)
    (s : MildOn ξ G κ e Z) (hu : UniformMoment P 2 Z)
    (hb : e.b = 0) (hl : ∀ r, e.σ r = l*r) (hβ : 0 < β) (x : Space d) :
    laplace dt β (fun t => moment P 2 (pt Z (t,x))) =
      ‖e.η‖ₑ^2 * (ENNReal.ofReal β)⁻¹ * ∑' n : ℕ, (ξ.variance * ‖l‖ₑ^2)^n *
        ∫⁻ z, ∏ i, resolvent G β (prefixFreq z i) ∂tensorMeasure (spectralLaw h) n := by
  have b := B.hypothesis D
  have k := b.data a₁.a a₂.nonneg a₂.even
  have hx : (fun t => moment P 2 (pt Z (t,x))) =ᵐ[dt]
      momentSeries G h (‖e.η‖ₑ^2) (ξ.variance * ‖l‖ₑ^2) := by
    filter_upwards [show ∀ᵐ t ∂dt, 0 < t from ae_restrict_mem measurableSet_Ioi] with t ht
    exact s.second hu hw k a₁.a b.rapid a₂.nonneg hb hl ht.le x
  refine Eq.trans (lintegral_congr_ae (EventuallyEq.refl (ae dt) (expo (-β)) |>.mul hx)) ?_
  change laplace dt β (momentSeries G h (‖e.η‖ₑ^2) (ξ.variance * ‖l‖ₑ^2)) = _
  rw [laplace_series a₁.a.symbol.1 hβ]
  simp_rw [Qterm_product a₁.a.symbol.1]

end BJ2026
