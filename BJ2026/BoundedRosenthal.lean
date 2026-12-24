module

public import BJ2026.Dyadic

/-!
# Proposition 2.1 on bounded windows

Apply the grid lemma to the actual compensated integral. The terminal
time is on every grid. All the null events used below come from the
count law, compensation or integrability of the marked field.
-/

@[expose] public section
open MeasureTheory Set Filter LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal Topology
noncomputable section
namespace BJ2026

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {R : MarkField d Ω} {K : ℝ} {B : Box ξ}

def martGrid (ξ : Noise d P) (R : MarkField d Ω) (n j : ℕ) :=
  ξ.centered (atTime R (time n j))

def varGrid (ξ : Noise d P) (R : MarkField d Ω) (n j : ℕ) :=
  clock ξ (atTime R (time n j))

def markedCost (ξ : Noise d P) (R : MarkField d Ω) (p : ℝ) : ℝ≥0∞ :=
  (∫⁻ ω, (moment ξ.intensity 2 (R ω)) ^ (p/2) ∂P) +
  ∫⁻ ω, moment ξ.intensity p (R ω) ∂P

theorem mesh_control (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, a * (mesh n * b) ≤ r := by
  have ht : Tendsto (fun n => a * (mesh n * b)) atTop (𝓝 0) := by
    simpa using (mesh_zero.mul_const b).const_mul a
  exact (ht.eventually (gt_mem_nhds hr)).mono fun _ h => (le_of_lt h)

namespace BoundedMark
variable (h : BoundedMark ξ R B.all K)
include h

theorem clock_control (r : ℝ) (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ ω j, j < B.size n →
      varGrid ξ R n (j+1) ω ≤ varGrid ξ R n j ω + r^2 := by
  filter_upwards [mesh_control (K^2) B.rate (by positivity : 0 < r^2)] with n hn
  intro ω j _
  have he := h.clock_step ω (time_mono n (Nat.le_succ j))
  rw [time_step] at he
  exact he.trans (add_le_add_right hn _)

theorem jump_control (r : ℝ) (hr : 0 < r) (ε : ℝ≥0) (he : 0 < ε) :
    ∀ᶠ n in atTop, P (Grid.smallSteps (martGrid ξ R n) r (B.size n))ᶜ ≤
      Layer.tail (P.prod ξ.intensity) (markSize R) (r/2) + ε := by
  filter_upwards [B.collision_small he,mesh_control K B.rate
    (by positivity : 0 < r/2)] with n hc hd
  refine le_trans ?_ ((measure_union_le (anyJump ξ R (r/2)) (B.collision n)).trans
    (add_le_add (anyJump_le h.pred (by positivity)) hc))
  apply measure_mono_ae
  filter_upwards [ξ.ae_null_of_lt_one,h.pred.integrable_sample h.first] with ω hn hi
  intro hbad
  by_contra hno
  obtain ⟨hj,hc'⟩ := not_or.mp hno
  apply hbad
  intro j hj'
  have hcj : ξ.N ω (B.bin n j) ≤ 1 := le_of_not_gt fun e =>
    hc' (mem_iUnion.mpr ⟨⟨j,hj'⟩,e⟩)
  have hm := time_mono n (Nat.le_succ j)
  have hd' := h.drift_bound ω hm
  rw [time_step] at hd'
  have hs := raw_small (by positivity : 0 ≤ r/2) hj hn hcj
  unfold martGrid
  rw [h.sample_step ω hi hm]
  apply (abs_sub _ _).trans
  exact (add_le_add hs (hd'.trans hd)).trans_eq (add_halves r)

theorem refinement :
    Grid.Refinement P (P.prod ξ.intensity) B.size (fun n j => ξ.F (time n j))
      (martGrid ξ R) (varGrid ξ R) (ξ.centered R) (fun ω => moment ξ.intensity 2 (R ω))
      (markSize R) := by
  refine ⟨fun n => h.squareLaw _ (time_mono n) (time_zero n),?_,?_,?_,
    h.pred.measurable.eNorm,h.clock_control,h.jump_control⟩
  · intro n j hj
    refine ⟨2*j,?_,?_⟩
    · unfold Box.size at *
      rw [pow_succ,← mul_assoc,mul_comm _ 2]
      exact Nat.mul_le_mul_left 2 hj
    · rw [martGrid,martGrid,time_double]
  · intro n
    rw [martGrid,Box.size,time_end,h.cut_terminal]
  · intro n ω
    rw [varGrid,Box.size,time_end,h.cut_terminal,h.clock_eq]

theorem moment_bound {p δ : ℝ} (hp : 0 < p) (hd : Layer.Scale p δ) :
    moment P p (ξ.centered R) ≤ (2 * Layer.cost p δ) * markedCost ξ R p := by
  let _ := ξ.isProbability
  have hm : Measurable (markSize R) := h.pred.measurable.eNorm
  have he := h.refinement.moment_bound hp hd
  rw [lintegral_prod _ (hm.pow_const p).aemeasurable] at he
  exact he

end BoundedMark
end BJ2026
