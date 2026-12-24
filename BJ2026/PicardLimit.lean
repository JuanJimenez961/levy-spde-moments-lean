module

public import BJ2026.Picard

/-!
# Uniform convergence on finite time windows and Theorem 5.4 for the limit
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


variable {X : ℕ → LevyIntegration.Field d Ω}

theorem pnorm_fatou {F : ℕ → Ω → ℝ} {H : Ω → ℝ} (hp : 0 < p)
    (hm : ∀ n, Measurable (F n)) (hh : Measurable H)
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (H ω)))
    (hb : ∀ᶠ n in atTop, pnorm P p (F n) ≤ C) : pnorm P p H ≤ C := by
  rw [pnorm_le hp hh.aemeasurable]
  refine WavePLC.cost_fatou hm ht ?_
  filter_upwards [hb] with n hn
  exact (pnorm_le hp (hm n).aemeasurable).mp hn

theorem ratio_fin (n : ℕ) : WavePLC.ratio 1 ^ n ≠ ∞ :=
  ENNReal.pow_ne_top (WavePLC.ratio_lt zero_lt_one).ne_top

theorem ratio_limit (hC : C ≠ ∞) :
    Tendsto (fun n : ℕ => WavePLC.ratio 1 ^ n * C) atTop (𝓝 0) := by
  simpa only [mul_comm C] using en_mul_zero hC (WavePLC.ratio_zero zero_lt_one)

variable [IsSFiniteKernel G]

theorem Picard.tail (h : Picard ξ G κ e X) (hw : ξ.White) (b : KernelData G κ)
    (hp : 2 ≤ p) (hβ : 0 < β) (hq : contraction ξ.ν G κ e p (during T) β ≤ WavePLC.ratio 1)
    (hC : C ≠ ∞) (hb : ∀ n, WeightedOn P p β T (X n) C) (n k : ℕ) :
    WeightedOn P p β T (X (n+k) - X n) (WavePLC.ratio 1 ^ n * (C+C)) := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul]
    exact (hb _).sub (hb _) (by linarith)
  | succ n ih =>
    rw [Nat.succ_add,pow_succ',mul_assoc]
    exact ((h.step (n+k)).lip (h.step n) hw b (h.regular _).pred (h.regular _).pred
      (h.regular _).bound (h.regular _).bound hp hβ.le le_rfl
      (ENNReal.mul_ne_top (ratio_fin n) (ENNReal.add_ne_top.mpr ⟨hC,hC⟩)) ih).mono
      (mul_le_mul_left hq _)

theorem Picard.cauchy (h : Picard ξ G κ e X) (hw : ξ.White) (b : KernelData G κ)
    (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞) (hg : LocMoment G κ p) (T : ℝ) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ n k : ℕ, ∀ a : ST d, a.1 ≤ T →
      pnorm P p (pt (X (n+k)) a - pt (X n) a) ≤ WavePLC.ratio 1 ^ n * B := by
  obtain ⟨β,hβ,hq,C,hC,hb⟩ := h.local_bound hw b hp hm hg T
  refine ⟨(C+C)*expo β (max T 0),ENNReal.mul_ne_top
    (ENNReal.add_ne_top.mpr ⟨hC,hC⟩) (expo_fin _ _),fun n k a ha => ?_⟩
  rw [← mul_assoc]
  exact (h.tail hw b hp hβ hq hC hb n k).unweight hβ.le ha

open WavePLC (pointLimit)

theorem Picard.ae (h : Picard ξ G κ e X) (hw : ξ.White) (b : KernelData G κ) (a : ST d) :
    ∀ᵐ ω ∂P, Tendsto (fun n => pt (X n) a ω) atTop (𝓝 (pt (pointLimit X) a ω)) := by
  let _ := ξ.isProbability
  obtain ⟨B,hB,hc⟩ := h.cauchy hw b le_rfl hw.finite b.linear a.1
  have hm (n : ℕ) := pt_meas (h.regular n).pred.measurable a
  have hg := WavePLC.geometric_cauchy (P := P) (Y := fun n => pt (X n) a)
    zero_lt_one hm hB (fun n => by
      have ht := (pnorm_lower (by norm_num : (1:ℝ) ≤ 2)).trans (hc n 1 a le_rfl)
      rw [pnorm_eq zero_lt_one ((hm (n+1)).sub (hm n)).aemeasurable,inv_one,ENNReal.rpow_one] at ht
      exact ht)
  filter_upwards [hg] with ω hω
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hω
  rw [show pt (pointLimit X) a ω = x from hx.liminf_eq]
  exact hx

omit [IsSFiniteKernel G] in
theorem Picard.pred (h : Picard ξ G κ e X) : ξ.Predictable (pointLimit X) :=
  WavePLC.predictable_limit fun n => (h.regular n).pred

theorem Picard.pass_bound (h : Picard ξ G κ e X) (hw : ξ.White) (b : KernelData G κ)
    (hp : 0 < p) (hb : ∀ n, WeightedOn P p β T (X n) C) :
    WeightedOn P p β T (pointLimit X) C :=
  fun a ha => pnorm_fatou hp (fun n => pt_meas (h.regular n).pred.measurable a)
    (pt_meas h.pred.measurable a) (h.ae hw b a) (Eventually.of_forall fun n => hb n a ha)

theorem Picard.bound (h : Picard ξ G κ e X) (hw : ξ.White) (b : KernelData G κ)
    (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞) (hg : LocMoment G κ p) :
    BoundedP P p (pointLimit X) := by
  intro T _
  obtain ⟨β,hβ,_,C,hC,hb⟩ := h.local_bound hw b hp hm hg T
  exact ⟨_,ENNReal.mul_ne_top hC (expo_fin β (max T 0)),fun _ ha =>
    (h.pass_bound hw b (by linarith) hb).unweight hβ.le ha⟩

theorem Picard.error (h : Picard ξ G κ e X) (hw : ξ.White) (b : KernelData G κ)
    (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞) (hg : LocMoment G κ p) (T : ℝ) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ n : ℕ, ∀ a : ST d, a.1 ≤ T →
      pnorm P p (pt (pointLimit X) a - pt (X n) a) ≤ WavePLC.ratio 1 ^ n * B := by
  obtain ⟨B,hB,hc⟩ := h.cauchy hw b hp hm hg T
  refine ⟨B,hB,fun n a ha => ?_⟩
  have hma (k : ℕ) := pt_meas (h.regular k).pred.measurable a
  refine pnorm_fatou (F := fun k => pt (X (n+k)) a - pt (X n) a) (by linarith : 0 < p)
    (fun k => (hma _).sub (hma _)) ((pt_meas h.pred.measurable a).sub (hma _)) ?_
    (Eventually.of_forall fun k => hc n k a ha)
  filter_upwards [h.ae hw b a] with ω hω
  exact (hω.comp (tendsto_atTop_mono (f := id) (g := fun k => n+k)
    (fun k => Nat.le_add_left k n) tendsto_id)).sub tendsto_const_nhds

end BJ2026
