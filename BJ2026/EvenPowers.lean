module

public import BJ2026.CompactTrial

/-!
# A lower bound on every even power from one test of the Rayleigh quotient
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


def iterateStep (m : Measure (Space d)) (W : Space d → Space d → ℝ≥0∞)
    (n : ℕ) := (walk m W)^[n]

theorem iterateStep_zero (m : Measure (Space d)) (W : Space d → Space d → ℝ≥0∞)
    (F : Space d → ℝ≥0∞) : iterateStep m W 0 F = F := rfl

theorem iterateStep_succ (m : Measure (Space d)) (W : Space d → Space d → ℝ≥0∞)
    (n : ℕ) (F : Space d → ℝ≥0∞) :
    iterateStep m W (n+1) F = walk m W (iterateStep m W n F) :=
  Function.iterate_succ_apply' _ _ _

theorem iterateStep_add (m : Measure (Space d)) (W : Space d → Space d → ℝ≥0∞)
    (n k : ℕ) (F : Space d → ℝ≥0∞) :
    iterateStep m W (n+k) F = iterateStep m W n (iterateStep m W k F) :=
  Function.iterate_add_apply _ _ _ _

theorem iterateStep_mono (m : Measure (Space d)) (W : Space d → Space d → ℝ≥0∞)
    (n : ℕ) (h : F ≤ H) : iterateStep m W n F ≤ iterateStep m W n H :=
  Monotone.iterate (fun _ _ h => walk_mono m W h) n h

theorem iterateStep_mul (m : Measure (Space d)) (W : Space d → Space d → ℝ≥0∞)
    (n : ℕ) (F : Space d → ℝ≥0∞) (hc : c ≠ ∞) :
    iterateStep m W n (fun x => c * F x) = fun x => c * iterateStep m W n F x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterateStep_succ,ih,walk_mul _ _ _ hc,iterateStep_succ]

structure BoundedL1 (m : Measure (Space d)) (F : Space d → ℝ≥0∞) : Prop where
  meas : Measurable F
  bound : ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ x, F x ≤ M
  finite : (∫⁻ x, F x ∂m) ≠ ∞

theorem Trial.L1 (m : Measure (Space d)) [IsLocallyFiniteMeasure m] (h : Trial F) :
    BoundedL1 m F := ⟨h.meas,h.bound,h.integrable m⟩

theorem BoundedL1.square (h : BoundedL1 m F) : pairing m F F ≠ ∞ := by
  obtain ⟨_,hM,hb⟩ := h.bound
  exact pairing_self_finite hM hb h.finite

theorem BoundedL1.mul (h : BoundedL1 m F) (hc : c ≠ ∞) :
    BoundedL1 m (fun x => c * F x) := by
  obtain ⟨M,hM,hb⟩ := h.bound
  refine ⟨measurable_const.mul h.meas,⟨c*M,ENNReal.mul_ne_top hc hM,fun x =>
    mul_le_mul_right (hb x) _⟩,?_⟩
  rw [lintegral_const_mul _ h.meas]
  exact ENNReal.mul_ne_top hc h.finite

theorem BoundedL1.add (h : BoundedL1 m F) (h' : BoundedL1 m H) : BoundedL1 m (F+H) := by
  obtain ⟨M,hM,hb⟩ := h.bound
  obtain ⟨C,hC,he⟩ := h'.bound
  refine ⟨h.meas.add h'.meas,⟨M+C,ENNReal.add_ne_top.mpr ⟨hM,hC⟩,
    fun x => add_le_add (hb x) (he x)⟩,?_⟩
  simp only [Pi.add_apply,lintegral_add_left h.meas]
  exact ENNReal.add_ne_top.mpr ⟨h.finite,h'.finite⟩

variable [SFinite m]

theorem BoundedL1.walk (f : BoundedL1 m F) (h : SymmetricStep m W) :
    BoundedL1 m (walk m W F) := by
  obtain ⟨M,hM,hb⟩ := h.bound
  obtain ⟨C,hC,he⟩ := f.bound
  refine ⟨h.map f.meas,⟨C*M,ENNReal.mul_ne_top hC hM,fun x => ?_⟩,h.L1 f.meas f.finite⟩
  have hx := walk_mono m W (H := fun _ => C) he x
  rw [walk_const _ _ hC] at hx
  exact hx.trans (mul_le_mul_right (hb x) _)

theorem BoundedL1.iterate (f : BoundedL1 m F) (h : SymmetricStep m W) (n : ℕ) :
    BoundedL1 m (iterateStep m W n F) := by
  induction n with
  | zero => exact f
  | succ n ih => rw [iterateStep_succ]; exact ih.walk h

theorem SymmetricStep.iterate_meas (h : SymmetricStep m W) (hf : Measurable F) (n : ℕ) :
    Measurable (iterateStep m W n F) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [iterateStep_succ]; exact h.map ih

theorem SymmetricStep.iterate_dual (h : SymmetricStep m W)
    (hf : Measurable F) (hh : Measurable H) (n : ℕ) :
    pairing m F (iterateStep m W n H) = pairing m (iterateStep m W n F) H := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [iterateStep_succ,h.dual hf (h.iterate_meas hh n),ih (h.map hf)]
    rfl

theorem SymmetricStep.log_convex (h : SymmetricStep m W) (hf : Measurable F) :
    pairing m (walk m W F) (walk m W F) ^ 2 ≤
      pairing m F F * pairing m (walk m W (walk m W F)) (walk m W (walk m W F)) := by
  rw [← h.dual hf (h.map hf)]
  exact pairing_sq_le m hf (h.map (h.map hf))

theorem SymmetricStep.step_ratio (h : SymmetricStep m W) (f : BoundedL1 m F)
    (hp : 0 < pairing m F F)
    (hr : c * pairing m F F ≤ pairing m (walk m W F) (walk m W F)) :
    c * pairing m (walk m W F) (walk m W F) ≤
      pairing m (walk m W (walk m W F)) (walk m W (walk m W F)) := by
  apply (ENNReal.mul_le_mul_iff_right hp.ne' f.square).mp
  refine le_trans ?_ (h.log_convex f.meas)
  rw [← mul_assoc,mul_comm _ c,sq]
  exact mul_le_mul_left hr _

theorem SymmetricStep.even_bound (h : SymmetricStep m W) (f : BoundedL1 m F)
    (hc : 0 < c) (hp : 0 < pairing m F F) (hr : c * pairing m F F ≤ pairing m F (walk m W F))
    (n : ℕ) : c^(2*n) * pairing m F F ≤ pairing m F (iterateStep m W (2*n) F) := by
  let Y := fun n => iterateStep m W n F
  let A := fun n => pairing m (Y n) (Y n)
  have h₁ : c^2 * A 0 ≤ A 1 := by
    apply (ENNReal.mul_le_mul_iff_right hp.ne' f.square).mp
    refine le_trans ?_ (pairing_sq_le m f.meas (h.map f.meas))
    change pairing m F F * (c^2 * pairing m F F) ≤ _
    rw [mul_left_comm,← sq,← mul_pow]
    exact pow_le_pow_left₀ zero_le hr _
  have he (n : ℕ) : 0 < A n ∧ c^2 * A n ≤ A (n+1) := by
    induction n with
    | zero => exact ⟨hp,h₁⟩
    | succ n ih =>
      exact ⟨(pos_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hc.ne') ih.1.ne')).trans_le ih.2,by
        simpa only [A,Y,iterateStep_succ] using h.step_ratio (f.iterate h n) ih.1
          (c := c^2) (by simpa only [A,Y,iterateStep_succ] using ih.2)⟩
  rw [two_mul,iterateStep_add,h.iterate_dual f.meas (h.iterate_meas f.meas n),← two_mul]
  change c^(2*n) * A 0 ≤ A n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,pow_add,mul_comm _ (c^2),mul_assoc]
    exact (mul_le_mul_right ih _).trans (he n).2

end BJ2026
