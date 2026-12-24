module

public import BJ2026.BoxThreshold
public import BJ2026.Upper

/-!
# Theorem 6.1 and Corollary 7.5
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


variable {x : Space d} {h : Space d → ℂ} {l : ℝ} [IsSFiniteKernel G]

theorem UniformMoment.window (hz : UniformMoment P 2 Z) (T : ℝ) (x : Space d) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ t ∈ Ioo 0 T, moment P 2 (pt Z (t,x)) ≤ C := by
  let M := max 1 T
  refine ⟨_,hz M (lt_sup_of_lt_left zero_lt_one),fun t ht => ?_⟩
  exact le_iSup_of_le (t,x) (le_iSup_of_le
    (show (t,x).1 ∈ Icc 0 M from ⟨ht.1.le,ht.2.le.trans (le_max_right _ _)⟩) le_rfl)

theorem positive_of_series (hu : UniformMoment P 2 Z)
    (hw : ξ.White) (hv : ξ.variance ≠ 0) (hm : Measurable h) (hd : CoordinateDecreasing h)
    (he : η ≠ 0) (hl : l ≠ 0) (hc : LowerCondition G h (ξ.variance * ‖l‖ₑ^2))
    (hs : ∀ t, momentSeries G h (‖η‖ₑ^2) (ξ.variance * ‖l‖ₑ^2) t ≤
      moment P 2 (pt Z (t,x))) : 0 < lyapunov P 2 Z x := by
  have h₁ := ENNReal.mul_ne_top hw.finite (ENNReal.pow_ne_top (eNorm_ne_top (x := l)) (n := 2))
  have h₂ := mul_ne_zero hv (pow_ne_zero 2 (eNorm_ne_zero.mpr hl))
  obtain ⟨B,β,hβ,hr⟩ := hc.rate hm h₁ h₂
  have hinf := laplace_infinite hm hd B hβ (pow_ne_zero 2 (eNorm_ne_zero.mpr he)) hr.le
  refine lt_of_lt_of_le (EReal.coe_pos.mpr hβ)
    (growth_ge_laplace hβ (fun T => hu.window T x) (top_unique ?_))
  rw [← hinf]
  exact lintegral_mono fun t => mul_le_mul_right (hs t) _

/-- Theorem 6.1. The condition on σ is one-sided, the free value can have either sign. -/
theorem lowerExponent (hw : ξ.White) (hv : ξ.variance ≠ 0)
    (b : KernelData G κ) (a : SpectralPair κ h)
    (br : ∀ t, 0 < t → RapidMeasure (G t)) (hn : ∀ v, 0 ≤ κ v)
    (s : Mild ξ G κ e Z) (hu : UniformMoment P 2 Z) (hb : e.b = 0) (he : e.η ≠ 0)
    (hl : Dominates e.σ l) (hd : CoordinateDecreasing h)
    (hc : LowerCondition G h (ξ.variance * ‖l‖ₑ^2)) (x : Space d) :
    0 < lyapunov P 2 Z x :=
  positive_of_series hu hw hv a.symbol.1 hd he hl.1.ne' hc
    (fun t => nonlinear_second s hu hw b a br hn hb hl t x)

/-- Corollary 7.5. No inequality σ(r) ≥ L |r| is used here. -/
theorem anderson_positive (hw : ξ.White) (hv : ξ.variance ≠ 0)
    (b : KernelData G κ) (a : SpectralPair κ h)
    (br : ∀ t, 0 < t → RapidMeasure (G t)) (hn : ∀ v, 0 ≤ κ v)
    (s : Mild ξ G κ e Z) (hu : UniformMoment P 2 Z) (hb : e.b = 0) (he : e.η ≠ 0)
    (hl : l ≠ 0) (heq : ∀ r, e.σ r = l*r) (hd : CoordinateDecreasing h)
    (hc : LowerCondition G h (ξ.variance * ‖l‖ₑ^2)) (x : Space d) :
    0 < lyapunov P 2 Z x :=
  positive_of_series hu hw hv a.symbol.1 hd he hl hc
    (fun t => (anderson_second s hu hw b a br hn hb heq t x).ge)

/-- The upper and lower estimates combine for the same solution. -/
theorem weakIntermittency (hw : ξ.White) (b : KernelData G κ)
    (s : Mild ξ G κ e Z) (hu : UniformMoment P 2 Z) (hb : e.b = 0)
    (hp : ∀ x, 0 < lyapunov P 2 Z x) (hm : ∀ p, 2 ≤ p → markMoment ξ.ν p ≠ ∞)
    (hc : ∀ p, 2 ≤ p → ∃ β, youngCost G κ p dt β ≠ ∞) :
    WeaklyIntermittent P Z := by
  intro x
  refine ⟨hp x,fun p h => ?_⟩
  obtain ⟨β,hβ⟩ := hc p h
  have ha := (rates_eventually hw b.meas h (hm p h) e.Lσ hβ).exists
  exact (upperExponent hw b s hu hb h (hm p h) ha x).trans_lt (EReal.coe_lt_top _)

end BJ2026
