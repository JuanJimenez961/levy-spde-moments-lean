module

public import BJ2026.PhysicalStationarity
public import BJ2026.LipschitzConstant

/-!
# Theorems 5.4 and 5.6 with the physical time domain and the exact admissible set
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

variable [IsSFiniteKernel G]

theorem MildOn.moment (s : MildOn ξ G κ e Z) (hw : ξ.White) (b : HypothesisB G h)
    (a₁ : A1 κ h c) (a₂ : SpatialA2 κ h c) (hz : UniformMoment P 2 Z)
    (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞)
    (hg : ∀ T, 0 < T → columnMoment (detProfile G κ) p T ≠ ∞) :
    UniformMoment P p Z := by
  have B := b.data a₁.a a₂.nonneg a₂.even
  apply (freeExtension_uniform _ _ e.η _).mp
  apply solutionMoment hw B s.extension ((freeExtension_uniform _ _ _ _).mpr hz) hp hm
  intro T hT
  rw [B.toLinearData.column_moment a₂.nonneg]
  exact hg T hT

theorem MildOn.weighted (s : MildOn ξ G κ e Z) (hw : ξ.White) (b : KernelData G κ)
    (hn : ∀ x, 0 ≤ κ x) (hz : UniformMoment P 2 Z) (hb : e.b = 0)
    (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞)
    (hβ : β ∈ admissibleSet ξ.ν (detProfile G κ) e.σ p) : weightedNorm P p β Z ≠ ∞ := by
  have he : weightedNorm P p β Z = weightedNorm P p β (freeExtension e.η Z) :=
    weightedNorm_congr (fun a ha => by rw [freeExtension_pt _ _ ha]) _ _
  rw [he]
  rw [← e.optimal_rates b.toLinearData hn (zero_lt_two.trans_le hp)] at hβ
  exact s.extension.optimal.weighted hw b ((freeExtension_uniform _ _ _ _).mpr hz) hb hp hm hβ

/-- Dividing the extended logarithmic growth rate is valid also for the
identically zero solution, whose exponent is minus infinity. -/
theorem MildOn.upper (s : MildOn ξ G κ e Z) (hw : ξ.White) (b : KernelData G κ)
    (hn : ∀ x, 0 ≤ κ x) (hz : UniformMoment P 2 Z) (hb : e.b = 0)
    (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞)
    (hs : (admissibleSet ξ.ν (detProfile G κ) e.σ p).Nonempty) (x : Space d) :
    lyapunov P p Z x / (p : EReal) ≤ (sInf (admissibleSet ξ.ν (detProfile G κ) e.σ p) : ℝ) := by
  rw [EReal.div_le_iff_le_mul (EReal.coe_pos.mpr (zero_lt_two.trans_le hp)) (EReal.coe_ne_top _),
    ← EReal.coe_mul,← freeExtension_lyapunov P p e.η Z x]
  exact upperExponent_optimal hw b hn s.extension ((freeExtension_uniform _ _ _ _).mpr hz)
    hb hp hm hs x

theorem HypothesisB.upper (b : HypothesisB G h) (hw : ξ.White) (a₁ : A1 κ h c)
    (a₂ : SpatialA2 κ h c) (s : MildOn ξ G κ e Z) (hz : UniformMoment P 2 Z) (hb : e.b = 0)
    (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞)
    (hs : (admissibleSet ξ.ν (detProfile G κ) e.σ p).Nonempty) :
    (∀ β ∈ admissibleSet ξ.ν (detProfile G κ) e.σ p, weightedNorm P p β Z ≠ ∞) ∧
    ∀ x, lyapunov P p Z x / (p : EReal) ≤
      (sInf (admissibleSet ξ.ν (detProfile G κ) e.σ p) : ℝ) := by
  have B := b.data a₁.a a₂.nonneg a₂.even
  exact ⟨fun _ => s.weighted hw B a₂.nonneg hz hb hp hm,
    s.upper hw B a₂.nonneg hz hb hp hm hs⟩

variable {u v : ℝ}

/-- The two exponents in the table concern the same spatial norms that
occur in the growth theorem. -/
theorem MomentRow.column_rates (r : MomentRow G κ p u v) (hk : Measurable κ)
    (he : Function.Even κ) (hn : ∀ x, 0 ≤ κ x) :
    0 < u ∧ 0 < v ∧ TwoPowers (columnCost (detProfile G κ) p) (-u) (-v) := by
  have b : LinearData G κ := ⟨hk,he,r.linear⟩
  have heq := funext (b.cost hn (zero_lt_two.trans_le r.order))
  exact ⟨r.rates.first,r.rates.second,heq ▸ r.rates.bound⟩

theorem MomentRow.admissible (r : MomentRow G κ p u v) (hw : ξ.White)
    (hk : Measurable κ) (he : Function.Even κ) (hn : ∀ x, 0 ≤ κ x)
    (e : Equation) (hm : markMoment ξ.ν p ≠ ∞) :
    ∀ᶠ β in atTop, β ∈ admissibleSet ξ.ν (detProfile G κ) e.σ p := by
  have b : LinearData G κ := ⟨hk,he,r.linear⟩
  obtain ⟨_,hβ⟩ := r.rates.admissible
  rw [← e.optimal_rates b hn (zero_lt_two.trans_le r.order)]
  exact rates_eventually hw hk r.order hm e.optimal.Lσ hβ

end BJ2026
