module

public import BJ2026.Rayleigh

/-!
# Reduction of the variational supremum to bounded tests with bounded support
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

structure Trial (F : Space d → ℝ≥0∞) : Prop where
  meas : Measurable F
  bound : ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ x, F x ≤ M
  cutoff : ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → F x = 0

theorem Trial.integrable (m : Measure (Space d)) [IsLocallyFiniteMeasure m] (h : Trial F) :
    (∫⁻ x, F x ∂m) ≠ ∞ := by
  obtain ⟨M,hM,hb⟩ := h.bound
  obtain ⟨R,hR⟩ := h.cutoff
  have hi : (∫⁻ x, (ball 0 R).indicator (fun _ : Space d => M) x ∂m) ≠ ∞ := by
    rw [lintegral_indicator measurableSet_ball,setLIntegral_const]
    exact ENNReal.mul_ne_top hM measure_ball_lt_top.ne
  refine ne_top_of_le_ne_top hi (lintegral_mono (fun x => ?_))
  by_cases hx : x ∈ ball (0:Space d) R
  · rw [indicator_of_mem hx]; exact hb _
  rw [hR x (not_lt.mp (mt mem_ball_zero_iff.mpr hx))]
  exact zero_le

theorem Trial.square (m : Measure (Space d)) [IsLocallyFiniteMeasure m] (h : Trial F) :
    pairing m F F ≠ ∞ := by
  obtain ⟨_,hM,hb⟩ := h.bound
  exact pairing_self_finite hM hb (h.integrable m)

def truncateTrial (F : Space d → ℝ≥0∞) (n : ℕ) :=
  (ball 0 (n:ℝ)).indicator (fun x => min (F x) (n:ℝ≥0∞))

theorem truncateTrial_valid (hf : Measurable F) (n : ℕ) : Trial (truncateTrial F n) := by
  refine ⟨(hf.min measurable_const).indicator measurableSet_ball,
    ⟨n,ENNReal.natCast_ne_top _,fun x => ?_⟩,n,fun x hx => ?_⟩
  · exact (indicator_le_self _ _ x).trans (min_le_right _ _)
  · exact indicator_of_notMem (mt mem_ball_zero_iff.mp hx.not_gt) _

theorem truncateTrial_mono (F : Space d → ℝ≥0∞) : Monotone (truncateTrial F) := by
  intro i j hij x
  by_cases hx : x ∈ ball (0:Space d) i
  · have hy := ball_subset_ball (by exact_mod_cast hij : (i:ℝ) ≤ j) hx
    rw [truncateTrial,truncateTrial,indicator_of_mem hx,indicator_of_mem hy]
    exact min_le_min le_rfl (by exact_mod_cast hij)
  rw [truncateTrial,indicator_of_notMem hx]
  exact zero_le

theorem truncateTrial_le (F : Space d → ℝ≥0∞) (n : ℕ) : truncateTrial F n ≤ F :=
  fun x => (indicator_le_self _ _ x).trans (min_le_left _ _)

theorem truncateTrial_sup (F : Space d → ℝ≥0∞) (x : Space d) : (⨆ n, truncateTrial F n x) = F x := by
  refine le_antisymm (iSup_le (fun n => truncateTrial_le _ n _)) ?_
  by_contra! hb
  obtain ⟨i,hi⟩ := ENNReal.exists_nat_gt (hb.trans_le le_top).ne
  obtain ⟨j,hj⟩ := exists_nat_gt ‖x‖
  have hx : x ∈ ball (0:Space d) (↑(max i j):ℝ) :=
    mem_ball_zero_iff.mpr (hj.trans_le (by exact_mod_cast le_max_right i j))
  have h := le_iSup (fun n => truncateTrial F n x) (max i j)
  rw [truncateTrial,indicator_of_mem hx] at h
  exact (lt_min hb (hi.trans_le (by exact_mod_cast le_max_left i j))).not_ge h

theorem pairing_iSup {V : ℕ → Space d → ℝ≥0∞} (m : Measure (Space d)) (hf : Measurable F)
    (hv : ∀ n, Measurable (V n)) (h : Monotone V) :
    pairing m F (fun x => ⨆ n, V n x) = ⨆ n, pairing m F (V n) := by
  simp only [pairing,ENNReal.mul_iSup]
  exact lintegral_iSup (fun n => hf.mul (hv n)) (fun i j hij x => mul_le_mul_right (h hij x) _)

theorem walk_truncate {m : Measure (Space d)} (h : SymmetricStep m W) (hf : Measurable F)
    (x : Space d) : (⨆ n, walk m W (truncateTrial F n) x) = walk m W F x := by
  have he := pairing_iSup m (h.row x) (fun n => (truncateTrial_valid hf n).meas)
    (truncateTrial_mono F)
  simp only [truncateTrial_sup] at he
  exact he.symm

variable [SFinite m]

theorem SymmetricStep.rayleigh_le_of_trial (h : SymmetricStep m W)
    (hb : ∀ U : Space d → ℝ≥0∞, Trial U →
      pairing m U (walk m W U) ≤ c * pairing m U U) : rayleigh m W ≤ c := by
  apply rayleigh_le
  intro F hf _
  have hv := truncateTrial_mono F
  have hm (n) := (truncateTrial_valid hf n).meas
  have hl := pairing_iSup m (h.map hf) hm hv
  simp only [truncateTrial_sup] at hl
  rw [pairing_comm,hl]
  refine iSup_le fun i => ?_
  have hr := pairing_iSup m (hm i) (fun n => h.map (hm n))
    (fun _ _ h' => walk_mono m W (hv h'))
  simp only [walk_truncate h hf] at hr
  rw [pairing_comm,hr]
  refine iSup_le fun j => ?_
  have hl' := truncateTrial_le F (max i j)
  exact (pairing_mono _ (hv (le_max_left i j)) (walk_mono m W (hv (le_max_right i j)))).trans
    ((hb _ (truncateTrial_valid hf _)).trans (mul_le_mul_right (pairing_mono _ hl' hl') _))

theorem SymmetricStep.trial_witness [IsLocallyFiniteMeasure m] (h : SymmetricStep m W) (hc : c < rayleigh m W) :
    ∃ F, Trial F ∧ 0 < pairing m F F ∧ c * pairing m F F < pairing m F (walk m W F) := by
  have hb : ¬∀ F, Trial F → pairing m F (walk m W F) ≤ c * pairing m F F :=
    fun h' => hc.not_ge (h.rayleigh_le_of_trial h')
  push Not at hb
  obtain ⟨F,hf,hl⟩ := hb
  refine ⟨F,hf,?_,hl⟩
  by_contra! hn
  have he := nonpos_iff_eq_zero.mp hn
  have h' := hl.trans_le (h.quadratic hf.meas (hf.square m))
  simp [he] at h'

end BJ2026
