module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Tactic.Linarith

/-!
# A finite crossing argument for Proposition 2.1

Start measuring the displacement from x at the first crossing of x.
Stop at a crossing of 2x, a jump exceeding r, or the variance threshold
r². Until then, the conditional change of (X − x)² − V integrates to zero.
The deterministic part below uses only the values on the grid.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BJ2026.Grid

variable {X V : ℕ → ℝ} {x r : ℝ} {i : ℕ}

def hit (X : ℕ → ℝ) (x : ℝ) (n : ℕ) := ∃ j ≤ n, x < X j

def quiet (X : ℕ → ℝ) (r : ℝ) (n : ℕ) :=
  ∀ j < n, |X (j+1) - X j| ≤ r

def live (X V : ℕ → ℝ) (x r : ℝ) (n : ℕ) :=
  hit X x n ∧ ¬ hit X (2*x) n ∧ V n ≤ r^2 ∧ quiet X r n

def good (X V : ℕ → ℝ) (x r : ℝ) (n : ℕ) :=
  hit X (2*x) n ∧ V n ≤ r^2 ∧ quiet X r n

def potential (X V : ℕ → ℝ) (x : ℝ) (n : ℕ) := (X n - x)^2 - V n

open Classical in
def gain (X V : ℕ → ℝ) (x r : ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range n, if live X V x r j then
    potential X V x (j+1) - potential X V x j else 0

theorem hit_succ : hit X x (i+1) ↔ hit X x i ∨ x < X (i+1) := by
  constructor
  · rintro ⟨j,hj,h⟩
    rcases hj.eq_or_lt with he | hl
    · exact .inr (he ▸ h)
    · exact .inl ⟨j,Nat.le_of_lt_succ hl,h⟩
  · rintro (⟨j,hj,h⟩ | h)
    · exact ⟨j,hj.trans (Nat.le_succ i),h⟩
    · exact ⟨_,le_rfl,h⟩

theorem hit_mono (h : hit X x i) : hit X x (i+1) :=
  hit_succ.mpr (.inl h)

theorem quiet_prev (h : quiet X r (i+1)) : quiet X r i :=
  fun _ hj => h _ (Nat.lt_succ_of_lt hj)

theorem at_first_hit (hq : quiet X r (i+1)) (hh : ¬hit X x i)
    (hx : hit X x (i+1)) : 0 < X (i+1) - x ∧ X (i+1) - x ≤ r := by
  have ha := (hit_succ.mp hx).resolve_left hh
  have hb : X i ≤ x := le_of_not_gt fun e => hh ⟨_,le_rfl,e⟩
  have hc := (abs_le.mp (hq i (Nat.lt_succ_self _))).2
  constructor <;> linarith

/-- The three inductive bounds before, during and after a crossing. -/
theorem gain_bounds (hx : 0 < x) (hr : r ≤ x) (h0 : X 0 = 0)
    (hv : ∀ j ≤ i, 0 ≤ V j) (hvm : Monotone V)
    (hvstep : ∀ j < i, V (j+1) ≤ V j + r^2) :
    (¬ hit X x i → gain X V x r i = 0) ∧
    -3*r^2 ≤ gain X V x r i ∧
    (live X V x r i → potential X V x i - r^2 ≤ gain X V x r i) ∧
    (good X V x r i → x^2 - 3*r^2 ≤ gain X V x r i) := by
  classical
  induction i with
  | zero =>
    have hn : ¬hit X x 0 := by simp [hit,h0,hx.le]
    have hn' : ¬hit X (2*x) 0 := by simp [hit,h0,not_lt_of_ge (by positivity : 0 ≤ 2*x)]
    simp [gain,live,good,hn,hn']
    nlinarith [sq_nonneg r]
  | succ i ih =>
    obtain ⟨hz,hl,ha,hb⟩ := ih (fun j h => hv _ (Nat.le_succ_of_le h))
      (fun j h => hvstep _ (Nat.lt_succ_of_lt h))
    have step : gain X V x r (i+1) = gain X V x r i +
        if live X V x r i then potential X V x (i+1) - potential X V x i else 0 :=
      Finset.sum_range_succ _ i
    have hvm' := hvm (Nat.le_succ i)
    have hg (h : live X V x r i) :
        potential X V x (i+1) - r^2 ≤ gain X V x r (i+1) := by
      rw [step, ite_eq_left h]
      linarith [ha h]
    refine ⟨?_,?_,?_,?_⟩
    · intro nh
      have nh' : ¬hit X x i := fun e => nh (hit_mono e)
      rw [step, ite_eq_right (fun h => nh' h.1), hz nh', zero_add]
    · by_cases h : live X V x r i
      · refine le_trans ?_ (hg h)
        unfold potential
        linarith [h.2.2.1, hvstep i (Nat.lt_succ_self i), sq_nonneg (X (i+1)-x)]
      · rwa [step, ite_eq_right h, add_zero]
    · rintro ⟨hh,hn,he,hq⟩
      by_cases h : hit X x i
      · exact hg ⟨h,fun e => hn (hit_mono e),hvm'.trans he,quiet_prev hq⟩
      · rw [step, ite_eq_right (fun e => h e.1), hz h, zero_add]
        have ha' := at_first_hit hq h hh
        unfold potential
        exact sub_nonpos.mpr ((sub_le_self _ (hv _ le_rfl)).trans
          (pow_le_pow_left₀ ha'.1.le ha'.2 _))
    · rintro ⟨hh,he,hq⟩
      by_cases h : hit X (2*x) i
      · rw [step, ite_eq_right (fun e => e.2.1 h), add_zero]
        exact hb ⟨h,hvm'.trans he,quiet_prev hq⟩
      · have hi := (hit_succ.mp hh).resolve_left h
        have hlow : hit X x i := by
          refine ⟨i,le_rfl,?_⟩
          linarith [(abs_le.mp (hq i (Nat.lt_succ_self _))).2]
        refine le_trans ?_ (hg ⟨hlow,h,hvm'.trans he,quiet_prev hq⟩)
        have hs : x^2 ≤ (X (i+1)-x)^2 := pow_le_pow_left₀ hx.le (by linarith) _
        unfold potential
        linarith [sq_nonneg r]

end BJ2026.Grid
