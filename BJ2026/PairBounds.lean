module

public import BJ2026.PairSeries
public import BJ2026.Mild

/-!
# Positive lower iteration and the signed linear coefficient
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


variable {x y : Space d} {l : ℝ} {X : ℕ → LevyIntegration.Field d Ω}

theorem ofReal_sq (l : ℝ) : ENNReal.ofReal (l^2) = ‖l‖ₑ^2 := by
  rw [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]

/-- The comparison hypothesis of Theorem 6.1. -/
def Dominates (σ : ℝ → ℝ) (l : ℝ) := 0 < l ∧ ∀ r, l * |r| ≤ σ r

theorem Dominates.nonneg (h : Dominates f l) (r : ℝ) : 0 ≤ f r :=
  (mul_nonneg h.1.le (abs_nonneg _)).trans (h.2 _)

theorem Dominates.product (h : Dominates f l) (r q : ℝ) :
    l^2 * (r*q) ≤ f r * f q := by
  calc
    _ ≤ l^2 * |r*q| := mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
    _ = l * |r| * (l * |q|) := by rw [abs_mul,sq,mul_mul_mul_comm]
    _ ≤ _ := mul_le_mul (h.2 _) (h.2 _) (mul_nonneg h.1.le (abs_nonneg _)) (h.nonneg _)

theorem Dominates.positive (h : Dominates f l) (P : Measure Ω) (Z : LevyIntegration.Field d Ω) :
    positivePair P (f ∘ Z) :=
  fun _ _ _ => integral_nonneg fun _ => mul_nonneg (h.nonneg _) (h.nonneg _)

theorem Regular.pair_int (h : Regular ξ Z) (t : ℝ) (x y : Space d) :
    Integrable (fun ω => Z ((t,x),ω)*Z ((t,y),ω)) P :=
  (h.bound.mem h.pred.measurable _).integrable_mul (h.bound.mem h.pred.measurable _)

theorem Dominates.compare (h : Dominates e.σ l) (hz : Regular ξ Z) (t : ℝ) (x y : Space d) :
    ‖l‖ₑ^2 * expPair P Z t x y ≤ expPair P (e.σ ∘ Z) t x y := by
  unfold expPair twoPoint
  rw [← ofReal_sq,← ENNReal.ofReal_mul (sq_nonneg _),← integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (integral_mono ((hz.pair_int t x y).const_mul _)
    ((hz.comp e.noiseLip).pair_int t x y) fun _ => h.product _ _)

theorem linear_pair (h : ∀ r, f r = l * r) (P : Measure Ω) (Z : LevyIntegration.Field d Ω)
    (t : ℝ) (x y : Space d) :
    twoPoint P (f ∘ Z) t x y = l^2 * twoPoint P Z t x y := by
  rw [twoPoint,twoPoint,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [Function.comp_apply,h,sq]
  exact mul_mul_mul_comm _ _ _ _

variable [IsSFiniteKernel G]

theorem Mild.compare (s : Mild ξ G κ e Z) (hu : UniformMoment P 2 Z)
    (hw : ξ.White) (b : KernelData G κ) (hn : ∀ v, 0 ≤ κ v)
    (hb : e.b = 0) (h : Dominates e.σ l) (n : ℕ) (t : ℝ) (x y : Space d) :
    pairSum G κ (‖e.η‖ₑ^2) (ξ.variance * ‖l‖ₑ^2) n t (x-y) ≤ expPair P Z t x y := by
  have hz := s.regular hu hw b
  have hh := s.equation.pair hw b.toLinearData hn hz hb (h.positive P Z)
  induction n generalizing t x y with
  | zero => rw [pairSum_zero,(hh t x y).2]; exact le_self_add
  | succ n ih =>
    rw [← pairSum_step b.meas,(hh t x y).2]
    exact add_le_add le_rfl (mul_le_mul_right
      (lintegral_mono fun s => lintegral_mono fun u => lintegral_mono fun v =>
        mul_le_mul_left ((mul_le_mul_right (ih s u v) _).trans (h.compare hz s u v)) _) _)

theorem Picard.linear_pair (hx : Picard ξ G κ e X) (hw : ξ.White)
    (b : LinearData G κ) (hn : ∀ v, 0 ≤ κ v) (hb : e.b = 0) (h : ∀ r, e.σ r = l*r) (n : ℕ) :
    positivePair P (X n) ∧ ∀ t x y, expPair P (X n) t x y =
      pairSum G κ (‖e.η‖ₑ^2) (ξ.variance * ‖l‖ₑ^2) n t (x-y) := by
  let _ := ξ.isProbability
  induction n with
  | zero =>
    rw [hx.start]
    have hf (t x y) : twoPoint P (e.free d Ω) t x y = e.η^2 := by
      simp [twoPoint,Equation.free,sq]
    exact ⟨fun t x y => (hf t x y).symm ▸ sq_nonneg _,fun t x y => by
      rw [expPair,hf,ofReal_sq,pairSum_zero]⟩
  | succ n ih =>
    have hp : positivePair P (e.σ ∘ X n) := by
      intro t x y
      rw [BJ2026.linear_pair h]
      exact mul_nonneg (sq_nonneg _) (ih.1 _ _ _)
    have hh := (hx.step n).pair hw b hn (hx.regular n) hb hp
    refine ⟨fun t x y => (hh t x y).1,fun t x y => ?_⟩
    have hf : expPair P (e.σ ∘ X n) = fun s u v => ‖l‖ₑ^2 *
        pairSum G κ (‖e.η‖ₑ^2) (ξ.variance * ‖l‖ₑ^2) n s (u-v) := by
      funext s u v
      rw [expPair,BJ2026.linear_pair h,ENNReal.ofReal_mul (sq_nonneg _),ofReal_sq,← ih.2]
      rfl
    rw [(hh t x y).2,hf,pairSum_step b.meas]

end BJ2026
