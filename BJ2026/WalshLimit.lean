module

public import BJ2026.WalshPicard

/-!
# Existence and uniqueness for the Gaussian Anderson equation
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace Topology
variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {s t : ℝ≥0} {A C : Set Ω} {B D : Set (ST d)} {X : Ω → ℝ}

variable {w : GaussianWhite d P} {Z Y : LevyIntegration.Field d Ω}
  {G : Kernel ℝ (Space d)} {κ : Space d → ℝ} {a : ST d} {T θ η : ℝ}

variable {U V : LevyIntegration.Field d Ω} {C D₀ : ℝ≥0∞} {β : ℝ}
  {Seq : ℕ → LevyIntegration.Field d Ω}

open WavePLC (pointLimit)

variable [IsSFiniteKernel G]

namespace WalshPicard
variable (h : WalshPicard w G κ η θ Seq) (b : LinearData G κ)
include h b

theorem ae (a : ST d) :
    ∀ᵐ ω ∂P, Tendsto (fun n => pt (Seq n) a ω) atTop (𝓝 (pt (pointLimit Seq) a ω)) := by
  let _ := w.probability
  obtain ⟨B,hB,hc⟩ := h.cauchy b a.1
  have hm (n : ℕ) := pt_meas (h.regular n).pred.measurable a
  have hg := WavePLC.geometric_cauchy (P := P) (Y := fun n => pt (Seq n) a)
    zero_lt_one hm hB (fun n => by
      have ht := (pnorm_lower (by norm_num : (1:ℝ) ≤ 2)).trans (hc n 1 a le_rfl)
      rw [pnorm_eq zero_lt_one ((hm (n+1)).sub (hm n)).aemeasurable,inv_one,ENNReal.rpow_one] at ht
      exact ht)
  filter_upwards [hg] with ω hω
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hω
  rw [show pt (pointLimit Seq) a ω = x from hx.liminf_eq]
  exact hx

omit b [IsSFiniteKernel G] in
theorem pred : w.clock.Predictable (pointLimit Seq) :=
  WavePLC.predictable_limit fun n => (h.regular n).pred

theorem bound : BoundedP P 2 (pointLimit Seq) := by
  intro T _
  obtain ⟨β,hβ,_,C,hC,hb⟩ := h.uniform b T
  refine ⟨C * expo β (max T 0),ENNReal.mul_ne_top hC (expo_fin _ _),fun a ha => ?_⟩
  exact pnorm_fatou zero_lt_two (fun n => pt_meas (h.regular n).pred.measurable a)
    (pt_meas h.pred.measurable a) (h.ae b a) (Eventually.of_forall fun n =>
      (hb n).unweight hβ.le ha)

theorem error (T : ℝ) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ n : ℕ, ∀ a : ST d, a.1 ≤ T →
      pnorm P 2 (pt (pointLimit Seq) a - pt (Seq n) a) ≤ WavePLC.ratio 1 ^ n * B := by
  obtain ⟨B,hB,hc⟩ := h.cauchy b T
  refine ⟨B,hB,fun n a ha => ?_⟩
  have hma (k : ℕ) := pt_meas (h.regular k).pred.measurable a
  refine pnorm_fatou (F := fun k => pt (Seq (n+k)) a - pt (Seq n) a) zero_lt_two
    (fun k => (hma _).sub (hma _)) ((pt_meas h.pred.measurable a).sub (hma _)) ?_
    (Eventually.of_forall fun k => hc n k a ha)
  filter_upwards [h.ae b a] with ω hω
  exact (hω.comp (tendsto_atTop_mono (f := id) (g := fun k => n+k)
    (fun k => Nat.le_add_left k n) tendsto_id)).sub tendsto_const_nhds

theorem regular_limit : Regular w.clock (pointLimit Seq) :=
  ⟨h.pred,h.bound b,meanContinuous_of_uniform (fun n => (h.regular n).cont) (h.error b)⟩

omit b in
theorem solution (d₀ : KernelData G κ) : GaussianSolution w G κ η θ (pointLimit Seq) := by
  have hr := h.regular_limit d₀.toLinearData
  obtain ⟨Y,_,_,sy⟩ := walsh_step_exists w d₀ hr η θ
  refine ⟨hr.pred,hr.bound,fun a => EventuallyEq.trans ?_ (sy a)⟩
  obtain ⟨B,hB,he⟩ := h.error d₀.toLinearData a.1
  obtain ⟨β,hβ,hq⟩ := small_walsh d₀.toLinearData θ a.1
  have hf := ENNReal.mul_ne_top hB (expo_fin β (max a.1 0))
  have ht := ((ratio_limit hB).add (ratio_limit hf)).comp (tendsto_add_atTop_nat 1)
  rw [add_zero] at ht
  refine pnorm_zero_sub zero_lt_two (ge_of_tendsto ht (Eventually.of_forall fun n => ?_))
  have h₁ := sy.lip (h.step n) d₀.toLinearData hr.pred hr.bound (h.regular n).pred
    (h.regular n).bound hβ.le (WeightedOn.of_const hβ.le (he n))
  have h₂ := h₁.mono (mul_le_mul_left hq _)
  refine (pnorm_triangle (by norm_num : (1:ℝ) ≤ 2) _ (pt (Seq (n+1)) a) _).trans
    (add_le_add (he (n+1) a le_rfl) ?_)
  rw [pnorm_comm,pow_succ',← mul_assoc,mul_assoc (WavePLC.ratio 1) _ B]
  exact h₂ a le_rfl

theorem eq_solution (s : GaussianSolution w G κ η θ Z) (a : ST d) :
    pt Z a =ᵐ[P] pt (pointLimit Seq) a := by
  obtain ⟨B,hB,hb⟩ := h.compare b s a.1
  obtain ⟨C,hC,hc⟩ := h.error b a.1
  have ht := (ratio_limit hB).add (ratio_limit hC)
  rw [add_zero] at ht
  refine pnorm_zero_sub zero_lt_two (ge_of_tendsto ht (Eventually.of_forall fun n => ?_))
  refine (pnorm_triangle (by norm_num : (1:ℝ) ≤ 2) _ (pt (Seq n) a) _).trans
    (add_le_add (hb n a le_rfl) ?_)
  rw [pnorm_comm]
  exact hc n a le_rfl

end WalshPicard

theorem gaussian_exists_unique (w : GaussianWhite d P) (b : KernelData G κ) (η θ : ℝ) :
    ∃ Z, GaussianSolution w G κ η θ Z ∧ MeanContinuous P Z ∧
      ∀ Y, GaussianSolution w G κ η θ Y → ∀ a, pt Y a =ᵐ[P] pt Z a := by
  obtain ⟨X,h⟩ := walsh_picard w b η θ
  exact ⟨_,h.solution b,(h.regular_limit b.toLinearData).cont,fun _ => h.eq_solution b.toLinearData⟩

end BJ2026
