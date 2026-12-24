module

public import BJ2026.GreenDecay

/-!
# Uniform control of the large values of the symmetric resolvent kernel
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

open FourierTransform SchwartzMap
open scoped ComplexConjugate Real
variable {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
  {α a t s β : ℝ} {μ : Measure (Space d)}


theorem angular_sub_le (x y : Space d) : angular (x-y) ≤ angular x + angular y := by
  unfold angular
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le x y) (by positivity)

def shiftFactor (R : ℝ) := 2 + 2*(2*π*R)^2

theorem green_translate (hx : ‖x‖ ≤ R) (u : Space d) :
    greenWeight 1 (u+x) ≤ ENNReal.ofReal (shiftFactor R) * greenWeight 1 u := by
  have h : angular u ≤ angular (u+x)+2*π*R := by
    refine le_trans ?_ (add_le_add le_rfl (show angular x ≤ 2*π*R from
      mul_le_mul_of_nonneg_left hx (by positivity)))
    simpa only [add_sub_cancel_right] using angular_sub_le (u+x) x
  have hs := pow_le_pow_left₀ (show 0 ≤ angular u by unfold angular; positivity) h 2
  have he : 1+angular u ^ 2 ≤ shiftFactor R * (1+angular (u+x) ^ 2) := by
    unfold shiftFactor
    nlinarith [sq_nonneg (angular (u+x) - 2*π*R),sq_nonneg (2*π*R*angular (u+x))]
  have hr : 0 ≤ shiftFactor R := by unfold shiftFactor; positivity
  rw [greenWeight,greenWeight,← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_inv_of_pos (by positivity),← ENNReal.ofReal_mul hr,← div_eq_mul_inv,
    ← one_div]
  exact ENNReal.ofReal_le_ofReal ((div_le_div_iff₀ (by positivity) (by positivity)).mpr
    (by rwa [one_mul]))

theorem green_tail_eq (hm : Measurable h) (x : Space d) (M : ℝ≥0∞) :
    rowTail (greenMeasure d) (greenJump h) M x =
    ∫⁻ u, greenWeight 1 (u+x) * ({u | M < evenDensity h u}.indicator (evenDensity h)) u := by
  have hg : Measurable (greenJump h x) := (greenJump_meas hm).comp measurable_prodMk_left
  rw [rowTail,← lintegral_indicator (measurableSet_lt measurable_const hg),
    green_integral (hg.indicator (measurableSet_lt measurable_const hg)),
    ← lintegral_add_right_eq_self _ x]
  simp only [indicator,greenJump,mem_ofPred_eq,add_sub_cancel_right]
  refine lintegral_congr fun u => ?_
  by_cases h₀ : M < evenDensity h u <;> simp [h₀]

theorem green_tail_small (A : SpectralPair κ h) (b : Dalang h) (hM : M ≠ ∞)
    (hε : 0 < ε) : ∃ n : ℕ,
    (∫⁻ u, M * (greenWeight 1 u * ({y | (n:ℝ≥0∞) < evenDensity h y}.indicator
      (evenDensity h)) u)) ≤ ε := by
  let F (n : ℕ) (u : Space d) :=
    M * (greenWeight 1 u * ({y | (n:ℝ≥0∞) < evenDensity h y}.indicator (evenDensity h)) u)
  have hf (n : ℕ) : Measurable (F n) := measurable_const.mul ((greenWeight_meas _).mul
    ((evenDensity_meas b.meas).indicator (measurableSet_lt measurable_const (evenDensity_meas b.meas))))
  have hi : (∫⁻ u, M * (greenWeight 1 u * evenDensity h u)) ≠ ∞ := by
    rw [lintegral_const_mul' _ _ hM]
    exact ENNReal.mul_ne_top hM ((lintegral_congr_ae (EventuallyEq.rfl.mul A.evenDensity)).trans_ne
      b.finite)
  have he : Tendsto (fun n => ∫⁻ u, F n u) atTop (𝓝 (∫⁻ _ : Space d, (0:ℝ≥0∞))) := by
    refine tendsto_lintegral_of_dominated_convergence _ hf ?_ hi ?_
    · exact fun n => ae_of_all _ (fun u => mul_le_mul_right
        (mul_le_mul_right (indicator_le_self _ _ u) _) _)
    · refine ae_of_all _ (fun u => tendsto_const_nhds.congr' ?_)
      obtain ⟨i,hi⟩ := ENNReal.exists_nat_gt (evenDensity_finite h u)
      filter_upwards [eventually_ge_atTop i] with n hn
      have h' := hi.trans_le (show (i:ℝ≥0∞) ≤ n by exact_mod_cast hn)
      simp [F,indicator,h'.not_gt]
  simp only [lintegral_zero] at he
  obtain ⟨n,hn⟩ := (he.eventually (gt_mem_nhds hε)).exists
  exact ⟨n,hn.le⟩

theorem green_vanishing_step (hd : 0 < d) (A : SpectralPair κ h) (hn : ∀ x, 0 ≤ κ x)
    (b : Dalang h) : VanishingStep (greenMeasure d) (greenJump h) := by
  refine ⟨green_symmetric hd A hn b,fun ε hε => ?_,fun _ => green_vanish hd A hn b⟩
  obtain ⟨R,hR⟩ := green_vanish hd A hn b hε
  obtain ⟨n,hi⟩ := green_tail_small A b (ENNReal.ofReal_ne_top (r := shiftFactor R)) hε
  refine ⟨n,ENNReal.natCast_ne_top _,fun x => ?_⟩
  rcases le_total ‖x‖ R with hx|hx
  · rw [green_tail_eq b.meas]
    refine le_trans (lintegral_mono fun u => ?_) hi
    rw [← mul_assoc]
    exact mul_le_mul_left (green_translate hx u) _
  have h' := hR x hx
  simp only [greenStep,walk,Pi.one_apply,mul_one] at h'
  exact (setLIntegral_le_lintegral _ _).trans h'

end BJ2026
