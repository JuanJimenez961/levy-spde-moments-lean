module

public import BJ2026.EvenPowers

/-!
# Passage from even quadratic forms to the iterates starting at frequency zero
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


def ReachesBalls (m : Measure (Space d)) (W : Space d → Space d → ℝ≥0∞) :=
  ∀ R : ℝ, ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ x, ‖x‖ < R → ε ≤ walk m W (W 0) x

theorem Trial.positive_bound (f : Trial F) :
    ∃ M : ℝ≥0∞, 0 < M ∧ M ≠ ∞ ∧ ∀ x, F x ≤ M := by
  obtain ⟨M,hM,hb⟩ := f.bound
  exact ⟨M+1,zero_lt_one.trans_le le_add_self,ENNReal.add_ne_top.mpr ⟨hM,ENNReal.one_ne_top⟩,
    fun x => (hb x).trans le_self_add⟩

theorem ReachesBalls.dominate (h : ReachesBalls m W) (f : Trial F) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ∞ ∧ ∀ x, F x ≤ C * walk m W (W 0) x := by
  obtain ⟨M,hM,hM',hb⟩ := f.positive_bound
  obtain ⟨R,hR⟩ := f.cutoff
  obtain ⟨ε,hε,he⟩ := h R
  let δ := min ε 1
  have hd : 0 < δ := lt_min hε zero_lt_one
  have hd' : δ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  refine ⟨M/δ,ENNReal.div_pos hM.ne' hd',ENNReal.div_ne_top hM' hd.ne',fun x => ?_⟩
  rcases lt_or_ge ‖x‖ R with hx|hx
  · exact (hb x).trans ((ENNReal.div_mul_cancel hd.ne' hd').symm.le.trans
      (mul_le_mul_right ((min_le_left ε 1).trans (he x hx)) _))
  rw [hR x hx]
  exact zero_le

variable [SFinite m]

theorem SymmetricStep.compare_zero (h : SymmetricStep m W) (hb : ReachesBalls m W)
    (f : Trial F) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ∞ ∧ ∀ n,
      pairing m F (iterateStep m W n F) ≤ C * iterateStep m W (n+2) 1 0 := by
  obtain ⟨M,hM,hm,hf⟩ := f.positive_bound
  obtain ⟨D,hD,hd,hg⟩ := hb.dominate f
  refine ⟨M*D,pos_iff_ne_zero.mpr (mul_ne_zero hM.ne' hD.ne'),ENNReal.mul_ne_top hm hd,fun n => ?_⟩
  have he := iterateStep_mono m W n (F := F) (H := fun x => M * (1 : Space d → ℝ≥0∞) x)
    (fun x => by simpa only [Pi.one_apply,mul_one] using hf x)
  rw [iterateStep_mul _ _ _ _ hm] at he
  refine (pairing_mono m (show F ≤ fun x => D * walk m W (W 0) x from hg) he).trans_eq ?_
  rw [pairing_mul m _ _ hm,pairing_comm,pairing_mul m _ _ hd,pairing_comm,
    ← h.dual (h.row 0) (h.iterate_meas measurable_one n),mul_assoc,
    iterateStep_succ,iterateStep_succ]
  rfl

theorem walk_lower [IsLocallyFiniteMeasure m] (h : SymmetricStep m W)
    (hb : ReachesBalls m W) (hc : 0 < c) (hc' : c < rayleigh m W) :
    ∃ A : ℝ≥0∞, 0 < A ∧ A ≠ ∞ ∧ ∀ n : ℕ, A * c^(2*n) ≤ iterateStep m W (2*n+2) 1 0 := by
  obtain ⟨F,hf,hp,hr⟩ := h.trial_witness hc'
  obtain ⟨D,hD,hd,he⟩ := h.compare_zero hb hf
  refine ⟨pairing m F F / D,ENNReal.div_pos hp.ne' hd,ENNReal.div_ne_top (hf.square m) hD.ne',
    fun n => ?_⟩
  rw [← ENNReal.mul_le_mul_iff_right hD.ne' hd,← mul_assoc,mul_comm D,
    ENNReal.div_mul_cancel hD.ne' hd,mul_comm _ (c^(2*n))]
  exact (h.even_bound (hf.L1 m) hc hp hr.le n).trans (he _)

end BJ2026
