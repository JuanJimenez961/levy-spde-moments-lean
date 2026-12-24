module

public import BJ2026.YoungColumn

/-!
# The least Lipschitz constant in the admissible set of Theorem 5.6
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

/-- The supremum of the Lipschitz quotients over distinct arguments. -/
def lipValue (f : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ x : ℝ, ⨆ y : ℝ, ⨆ _ : x ≠ y, ‖f x - f y‖ₑ / ‖x-y‖ₑ

theorem lipValue_le : lipValue f ≤ L ↔ LipschitzWith L f := by
  simp only [lipValue,iSup_le_iff,← eDist_eq_eNorm_sub]
  constructor
  · intro h x y
    by_cases he : x = y
    · simp [he]
    exact (ENNReal.div_le_iff (mt edist_eq_zero.mp he) (edist_ne_top _ _)).mp (h x y he)
  exact fun h x y he => (ENNReal.div_le_iff (mt edist_eq_zero.mp he)
    (edist_ne_top _ _)).mpr (h.edist_le_mul _ _)

theorem lipValue_finite (h : LipschitzWith L f) : lipValue f ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.coe_ne_top (lipValue_le.mpr h)

theorem lipValue_least (h : LipschitzWith L f) :
    IsLeast {c : ℝ≥0 | LipschitzWith c f} (lipValue f).toNNReal := by
  have he := ENNReal.coe_toNNReal (lipValue_finite h)
  refine ⟨lipValue_le.mp he.ge,fun c hc => ENNReal.coe_le_coe.mp ?_⟩
  rw [he]
  exact lipValue_le.mpr hc

/-- The coefficients and the free value are unchanged. -/
def Equation.optimal (e : Equation) : Equation :=
  ⟨e.η,e.σ,e.b,(lipValue e.σ).toNNReal,(lipValue e.b).toNNReal,
    (lipValue_least e.noiseLip).1,(lipValue_least e.driftLip).1⟩

theorem Mild.optimal (hu : Mild ξ G κ e Z) : Mild ξ G κ e.optimal Z :=
  ⟨hu.pred,hu.noise,hu.ordinary,hu.equation⟩

def admissibleSet (ν : Measure ℝ) (D : ST d → ℝ) (f : ℝ → ℝ) (p : ℝ) : Set ℝ :=
  {β | 0 < β ∧ columnCost D p β ≠ ∞ ∧
    lipValue f ^ p * rosConstant ν p * columnCost D p β < 1}

variable [IsSFiniteKernel G]

theorem Equation.optimal_rates (e : Equation) (b : LinearData G κ)
    (hn : ∀ x, 0 ≤ κ x) (hp : 0 < p) (ν : Measure ℝ) :
    admissibleRates ν G κ e.optimal.Lσ p = admissibleSet ν (detProfile G κ) e.σ p := by
  rw [column_admissible b hn hp]
  simp only [Equation.optimal,ENNReal.coe_toNNReal (lipValue_finite e.noiseLip),admissibleSet]

theorem upperExponent_optimal (hw : ξ.White) (b : KernelData G κ)
    (hn : ∀ x, 0 ≤ κ x) (h : Mild ξ G κ e Z) (hz : UniformMoment P 2 Z) (hb : e.b = 0)
    (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞)
    (hs : (admissibleSet ξ.ν (detProfile G κ) e.σ p).Nonempty) (x : Space d) :
    lyapunov P p Z x ≤ ((p * sInf (admissibleSet ξ.ν (detProfile G κ) e.σ p) : ℝ) : EReal) := by
  rw [← e.optimal_rates b.toLinearData hn (zero_lt_two.trans_le hp)] at hs ⊢
  exact upperExponent hw b h.optimal hz hb hp hm hs x

end BJ2026
