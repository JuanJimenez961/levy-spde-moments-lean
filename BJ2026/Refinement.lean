module

public import BJ2026.Grid
public import BJ2026.PowerTail

/-!
# Passage to increasing grids

The supremum is over the countable collection of grid points. Only a
fixed terminal value is required in Proposition 2.1. No path regularity
of a version of the limiting process is presumed.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace BJ2026.Grid

variable {Ω Z : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Z]
    {P : Measure Ω} {Q : Measure Z}
    {X V : ℕ → ℕ → Ω → ℝ} {F : ℕ → ℕ → MeasurableSpace Ω}
    {N : ℕ → ℕ} {I : Ω → ℝ} {E : Ω → ℝ≥0∞} {G : Z → ℝ≥0∞}

/-- The variance error and the probability of a collision vanish with
the mesh. The jump term counts marks larger than half the threshold. -/
structure Refinement (P : Measure Ω) (Q : Measure Z) (N : ℕ → ℕ)
    (F : ℕ → ℕ → MeasurableSpace Ω) (X V : ℕ → ℕ → Ω → ℝ)
    (I : Ω → ℝ) (E : Ω → ℝ≥0∞) (G : Z → ℝ≥0∞) : Prop where
  law : ∀ n, SquareLaw P (F n) (X n) (V n)
  nested : ∀ n j, j ≤ N n → ∃ k ≤ N (n+1), X (n+1) k = X n j
  last : ∀ n, X n (N n) = I
  energy : ∀ n ω, ENNReal.ofReal (V n (N n) ω) = E ω
  marks : Measurable G
  steps : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
    ∀ ω j, j < N n → V n (j+1) ω ≤ V n j ω + r^2
  jumps : ∀ r : ℝ, 0 < r → ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ n in atTop,
    P (smallSteps (X n) r (N n))ᶜ ≤ Layer.tail Q G (r/2) + ε

def peak (X : ℕ → ℕ → Ω → ℝ) (N : ℕ → ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n, ⨆ j : Fin (N n + 1), ENNReal.ofReal (X n j ω)

theorem peak_tail {x : ℝ} (hx : 0 ≤ x) :
    {ω | ENNReal.ofReal x < peak X N ω} = ⋃ n, hits (X n) x (N n) := by
  ext ω
  simp only [peak, mem_ofPred, lt_iSup_iff, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx,
    mem_iUnion, hits, hit]
  exact ⟨fun ⟨n,j,hj⟩ => ⟨n,j.val,Nat.le_of_lt_succ j.isLt,hj⟩,
    fun ⟨n,j,hj,h⟩ => ⟨n,⟨j,Nat.lt_succ_of_le hj⟩,h⟩⟩

theorem SquareLaw.neg {X V : ℕ → Ω → ℝ} {F : ℕ → MeasurableSpace Ω}
    (h : SquareLaw P F X V) : SquareLaw P F (-X) V := by
  have he (x : ℝ) (i : ℕ) : step (-X) V x i = step X V (-x) i := by
    funext ω
    simp only [step, potential, Pi.neg_apply]
    ring
  refine ⟨h.mono,h.le,fun j => (h.adapted j).neg, h.clock, ?_, h.nonneg,
    h.increasing, fun x i => by rw [he]; exact h.integrable _ _, ?_⟩
  · simpa using h.initial
  · intro x i A ha
    rw [he]
    exact h.drift _ _ _ ha

namespace Refinement
variable (h : Refinement P Q N F X V I E G)
include h

theorem neg : Refinement P Q N F (-X) V (-I) E G := by
  refine ⟨fun n => (h.law n).neg, ?_, fun n => by simp [h.last n], h.energy,
    h.marks, h.steps, ?_⟩
  · intro n j hj
    obtain ⟨k,hk,e⟩ := h.nested n j hj
    exact ⟨k,hk,congrArg Neg.neg e⟩
  · intro r hr ε he
    have heq (n) : smallSteps ((-X) n) r (N n) = smallSteps (X n) r (N n) := by
      ext ω
      simp only [smallSteps, quiet, mem_ofPred, Pi.neg_apply, neg_sub_neg,
        abs_sub_comm (X n _ ω) (X n (_+1) ω)]
    simp_rw [heq]
    exact h.jumps r hr ε he

theorem peak_meas : Measurable (peak X N) :=
  Measurable.iSup fun n => Measurable.iSup fun j =>
    (((h.law n).adapted j).mono ((h.law n).le j) le_rfl).ennreal_ofReal

theorem energy_meas : Measurable E := by
  rw [← funext (h.energy 0)]
  exact (((h.law 0).clock _).mono ((h.law 0).le _) le_rfl).ennreal_ofReal

theorem increasing_hits (x : ℝ) : Monotone (fun n => hits (X n) x (N n)) := by
  apply monotone_nat_of_le_succ
  rintro n ω ⟨j,hj,hx⟩
  obtain ⟨k,hk,e⟩ := h.nested n j hj
  exact ⟨k,hk,by dsimp only; rw [e]; exact hx⟩

variable [IsFiniteMeasure P]

theorem tail_peak {x δ : ℝ} (hx : 0 < x) (hd : 0 < δ) (hd' : δ ≤ 1) :
    Layer.tail P (peak X N) (2*x) ≤ ENNReal.ofReal (3*δ^2) * Layer.tail P (peak X N) x +
      Layer.tail P (fun ω => E ω ^ (2:ℝ)⁻¹) (δ*x) + Layer.tail Q G (δ*x/2) := by
  have hr := mul_pos hd hx
  have hv (n) : {ω | (δ*x)^2 < V n (N n) ω} =
      {ω | ENNReal.ofReal (δ*x) < E ω ^ (2:ℝ)⁻¹} := by
    ext ω
    simp only [mem_ofPred]
    rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sq_nonneg _), h.energy,
      ENNReal.ofReal_pow hr.le, ← ENNReal.rpow_two,
      ← ENNReal.rpow_lt_rpow_iff (x := ENNReal.ofReal (δ*x)) (z := 2) (by norm_num),
      ENNReal.rpow_inv_rpow two_ne_zero]
  unfold Layer.tail
  rw [peak_tail (by positivity : 0 ≤ 2*x), peak_tail hx.le]
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  apply le_of_tendsto (tendsto_measure_iUnion_atTop (μ := P) (h.increasing_hits (2*x)))
  filter_upwards [h.steps _ hr, h.jumps _ hr ε hε] with n hn hj
  have he := (h.law n).tail hx hd' hn
  rw [hv n] at he
  refine he.trans ?_
  rw [add_assoc (_ + _) _ (ε:ℝ≥0∞)]
  exact add_le_add (add_le_add_left
    (mul_le_mul_right (measure_mono (subset_iUnion (fun n => hits (X n) x (N n)) n)) _) _) hj

variable [SFinite Q]

theorem positive_moment {p δ : ℝ} (hp : 0 < p) (hd : Layer.Scale p δ) :
    (∫⁻ ω, ENNReal.ofReal (I ω) ^ p ∂P) ≤ Layer.cost p δ *
      ((∫⁻ ω, E ω ^ (p/2) ∂P) + ∫⁻ z, G z ^ p ∂Q) := by
  have hh := Layer.integrate_power hp hd h.peak_meas
    (h.energy_meas.pow_const (2:ℝ)⁻¹) h.marks (fun _ hx => h.tail_peak hx hd.pos hd.le)
  simp only [← ENNReal.rpow_mul, show (2:ℝ)⁻¹*p = p/2 by ring] at hh
  refine le_trans (lintegral_mono fun ω => ENNReal.rpow_le_rpow ?_ hp.le) hh
  unfold peak
  rw [← h.last 0]
  exact le_iSup_of_le 0 (le_iSup_of_le ⟨N 0,Nat.lt_succ_self _⟩ le_rfl)

theorem moment_bound {p δ : ℝ} (hp : 0 < p) (hd : Layer.Scale p δ) :
    moment P p I ≤ (2 * Layer.cost p δ) *
      ((∫⁻ ω, E ω ^ (p/2) ∂P) + ∫⁻ z, G z ^ p ∂Q) := by
  have hm : Measurable I := by
    rw [← h.last 0]
    exact ((h.law 0).adapted _).mono ((h.law 0).le _) le_rfl
  rw [mul_assoc,two_mul]
  refine le_trans ?_ (add_le_add (h.positive_moment hp hd) (h.neg.positive_moment hp hd))
  rw [← lintegral_add_left (hm.ennreal_ofReal.pow_const p)]
  apply lintegral_mono
  intro ω
  dsimp only [Pi.neg_apply]
  rw [Real.eNorm_eq_ofReal_abs]
  rcases le_total 0 (I ω) with hω | hω
  · rw [abs_of_nonneg hω]; exact le_self_add
  · rw [abs_of_nonpos hω]; exact le_add_self

end Refinement
end BJ2026.Grid
