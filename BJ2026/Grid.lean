module

public import BJ2026.Crossing
public import Mathlib.Tactic.Ring

/-!
# First crossings on an adapted grid

Only equality of the past-event integrals of the compensated square
is required here. The local application to Poisson integrals supplies
this equality for every pair of successive times.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace BJ2026.Grid

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X V : ℕ → Ω → ℝ} {F : ℕ → MeasurableSpace Ω}
    {x r δ : ℝ} {i N : ℕ}

def hits (X : ℕ → Ω → ℝ) (x : ℝ) (n : ℕ) : Set Ω :=
  {ω | hit (X · ω) x n}

def smallSteps (X : ℕ → Ω → ℝ) (r : ℝ) (n : ℕ) : Set Ω :=
  {ω | quiet (X · ω) r n}

def active (X V : ℕ → Ω → ℝ) (x r : ℝ) (n : ℕ) : Set Ω :=
  {ω | live (X · ω) (V · ω) x r n}

def success (X V : ℕ → Ω → ℝ) (x r : ℝ) (n : ℕ) : Set Ω :=
  {ω | good (X · ω) (V · ω) x r n}

def step (X V : ℕ → Ω → ℝ) (x : ℝ) (i : ℕ) (ω : Ω) :=
  potential (X · ω) (V · ω) x (i+1) - potential (X · ω) (V · ω) x i

structure SquareLaw (P : Measure Ω) (F : ℕ → MeasurableSpace Ω)
    (X V : ℕ → Ω → ℝ) : Prop where
  mono : Monotone F
  le : ∀ j, F j ≤ m
  adapted : ∀ j, Measurable[F j] (X j)
  clock : ∀ j, Measurable[F j] (V j)
  initial : ∀ᵐ ω ∂P, X 0 ω = 0
  nonneg : ∀ ω i, 0 ≤ V i ω
  increasing : ∀ ω, Monotone (V · ω)
  integrable : ∀ x i, Integrable (step X V x i) P
  drift : ∀ x i A, MeasurableSet[F i] A → (∫ ω in A, step X V x i ω ∂P) = 0

namespace SquareLaw

variable (h : SquareLaw P F X V)
include h

theorem meas_hits (x : ℝ) (i : ℕ) : MeasurableSet[F i] (hits X x i) := by
  induction i with
  | zero =>
    simpa [hits,hit] using measurableSet_lt (measurable_const (a := x)) (h.adapted 0)
  | succ i ih =>
    rw [show hits X x (i+1) = hits X x i ∪ {ω | x < X (i+1) ω} by
      ext ω; exact hit_succ]
    exact ((h.mono (Nat.le_succ i)) _ ih).union
      (measurableSet_lt measurable_const (h.adapted _))

theorem meas_steps (r : ℝ) (i : ℕ) : MeasurableSet[F i] (smallSteps X r i) := by
  induction i with
  | zero =>
    rw [show smallSteps X r 0 = univ by ext; simp [smallSteps, quiet]]
    exact .univ
  | succ i ih =>
    have he : smallSteps X r (i+1) =
        smallSteps X r i ∩ {ω | |X (i+1) ω - X i ω| ≤ r} := by
      ext ω
      change quiet (X · ω) r (i+1) ↔ quiet (X · ω) r i ∧ _
      exact ⟨fun q => ⟨quiet_prev q,q i (Nat.lt_succ_self _)⟩, fun ⟨a,b⟩ j hj => by
        rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | hl
        · exact b
        · exact a j hl⟩
    rw [he]
    have hh := h.mono (Nat.le_succ i)
    exact (hh _ ih).inter (measurableSet_le
      (continuous_abs.measurable.comp ((h.adapted _).sub ((h.adapted i).mono hh le_rfl))) measurable_const)

theorem meas_active (x r : ℝ) (i : ℕ) :
    MeasurableSet[F i] (active X V x r i) :=
  (h.meas_hits x i).inter ((h.meas_hits (2*x) i).compl.inter
    ((measurableSet_le (h.clock i) (measurable_const (a := r^2))).inter (h.meas_steps r i)))

theorem meas_success (x r : ℝ) (i : ℕ) : MeasurableSet (success X V x r i) :=
  h.le i _ ((h.meas_hits (2*x) i).inter
    ((measurableSet_le (h.clock i) (measurable_const (a := r^2))).inter (h.meas_steps r i)))

theorem gain_zero (x r : ℝ) (n : ℕ) :
    Integrable (fun ω => gain (X · ω) (V · ω) x r n) P ∧
      (∫ ω, gain (X · ω) (V · ω) x r n ∂P) = 0 := by
  classical
  let G (j : ℕ) := (active X V x r j).indicator (step X V x j)
  have hm (j) := h.le j _ (h.meas_active x r j)
  have hi (j) : Integrable (G j) P := (h.integrable x j).indicator (hm j)
  have he (ω) : gain (X · ω) (V · ω) x r n = ∑ j ∈ Finset.range n, G j ω := by
    unfold gain
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases he : live (X · ω) (V · ω) x r j <;>
      simp [G, active, he, step]
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun j _ => hi j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j)]
  apply Finset.sum_eq_zero
  intro j _
  rw [show G j = _ from rfl, integral_indicator (hm j)]
  exact h.drift x j _ (h.meas_active x r j)

variable [IsFiniteMeasure P]

theorem success_bound (hx : 0 < x) (hr : r ≤ x)
    (hs : ∀ ω j, j < N → V (j+1) ω ≤ V j ω + r^2) :
    P.real (success X V x r N) * x^2 ≤ P.real (hits X x N) * (3*r^2) := by
  classical
  have hh := h.le N _ (h.meas_hits x N)
  have hg := h.meas_success x r N
  obtain ⟨ha,hb⟩ := h.gain_zero x r N
  have hc := (integrable_const (μ := P) (3*r^2)).indicator hh
  have hed : ∀ᵐ ω ∂P, (success X V x r N).indicator (fun _ => x^2) ω ≤
      gain (X · ω) (V · ω) x r N + (hits X x N).indicator (fun _ => 3*r^2) ω := by
    filter_upwards [h.initial] with ω hω
    obtain ⟨hz,hl,_,he⟩ := gain_bounds (X := (X · ω)) (V := (V · ω)) (i := N) hx hr hω
      (fun j _ => h.nonneg ω j) (h.increasing ω) (hs ω)
    by_cases he' : ω ∈ success X V x r N
    · have hh' : ω ∈ hits X x N := by
        obtain ⟨⟨j,hj,hm⟩,_⟩ := he'
        exact ⟨j,hj,by linarith⟩
      rw [indicator_of_mem he',indicator_of_mem hh']
      exact sub_le_iff_le_add.mp (he he')
    · rw [indicator_of_notMem he']
      by_cases hh' : ω ∈ hits X x N
      · rw [indicator_of_mem hh']
        linarith
      · rw [indicator_of_notMem hh', hz hh', zero_add]
  have he := integral_mono_ae ((integrable_const _).indicator hg) (ha.add hc) hed
  simp only [Pi.add_apply] at he
  rw [integral_add ha hc, hb, zero_add, integral_indicator_const _ hg,
    integral_indicator_const _ hh] at he
  exact he

/-- The discrete crossing inequality before removing the grid. -/
theorem tail (hx : 0 < x) (hd : δ ≤ 1)
    (hs : ∀ ω j, j < N → V (j+1) ω ≤ V j ω + (δ*x)^2) :
    P (hits X (2*x) N) ≤ ENNReal.ofReal (3*δ^2) * P (hits X x N) +
      P {ω | (δ*x)^2 < V N ω} + P (smallSteps X (δ*x) N)ᶜ := by
  have he : hits X (2*x) N ⊆ (success X V x (δ*x) N ∪ {ω | (δ*x)^2 < V N ω}) ∪
      (smallSteps X (δ*x) N)ᶜ := by
    intro ω hω
    by_cases hq : ω ∈ smallSteps X (δ*x) N
    · rcases le_or_gt (V N ω) ((δ*x)^2) with h' | h'
      · exact .inl (.inl ⟨hω,h',hq⟩)
      · exact .inl (.inr h')
    · exact .inr hq
  have hb := h.success_bound hx (mul_le_of_le_one_left hx.le hd) hs
  have hb' : P.real (success X V x (δ*x) N) ≤ (3*δ^2) * P.real (hits X x N) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < x^2)
    exact hb.trans_eq (by ring)
  have ht := ENNReal.ofReal_le_ofReal hb'
  rw [ENNReal.ofReal_mul (by positivity), measureReal_def, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)] at ht
  exact (measure_mono he).trans ((measure_union_le _ _).trans
    (add_le_add_left ((measure_union_le _ _).trans (add_le_add_left ht _)) _))

end SquareLaw
end BJ2026.Grid
