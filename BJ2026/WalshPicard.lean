module

public import BJ2026.WalshBound

/-!
# Construction and uniform error bounds for the Gaussian Picard iterates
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

structure WalshPicard (w : GaussianWhite d P) (G : Kernel ℝ (Space d)) (κ : Space d → ℝ)
    (η θ : ℝ) (X : ℕ → LevyIntegration.Field d Ω) : Prop where
  start : X 0 = fun _ => η
  regular : ∀ n, Regular w.clock (X n)
  step : ∀ n, WalshStep w G κ η θ (X n) (X (n+1))

variable [IsSFiniteKernel G]

theorem WalshStep.bounded (s : WalshStep w G κ η θ Z Y) (b : LinearData G κ)
    (h : Regular w.clock Z) : BoundedP P 2 Y := by
  intro T hT
  obtain ⟨C,hC,hb⟩ := h.bound T hT
  obtain ⟨β,hβ,hq⟩ := small_walsh b θ T
  have hf := (hq.trans_lt (WavePLC.ratio_lt zero_lt_one)).ne_top
  have hh := s.affine b h.pred h.bound hβ.le (WeightedOn.of_const hβ.le hb)
  exact ⟨_,ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨eNorm_ne_top,
    ENNReal.mul_ne_top hf hC⟩) (expo_fin β (max T 0)),fun _ ha => hh.unweight hβ.le ha⟩

theorem walsh_picard (w : GaussianWhite d P) (b : KernelData G κ) (η θ : ℝ) :
    ∃ X, WalshPicard w G κ η θ X := by
  let _ := w.probability
  let R := {Z : LevyIntegration.Field d Ω // Regular w.clock Z}
  have h (Z : R) : ∃ Y : R, WalshStep w G κ η θ Z.val Y.val := by
    obtain ⟨Y,hy,hc,hs⟩ := walsh_step_exists w b Z.property η θ
    exact ⟨⟨Y,hy,hs.bounded b.toLinearData Z.property,hc⟩,hs⟩
  have hf : Regular w.clock (fun _ => η) := by
    refine ⟨predictable_constant _ _,fun _ _ => ⟨‖η‖ₑ,eNorm_ne_top,fun _ _ =>
      (pnorm_const zero_lt_two η).le⟩,fun a => ?_⟩
    change Tendsto (fun _ => pnorm P 2 ((fun _ => η)-(fun _ => η))) (𝓝 a) (𝓝 0)
    rw [sub_self,pnorm_zero]
    exact tendsto_const_nhds
  choose F hF using h
  let X : ℕ → R := Nat.rec ⟨_,hf⟩ (fun _ => F)
  exact ⟨fun n => (X n).val,rfl,fun n => (X n).property,fun n => hF (X n)⟩

namespace WalshPicard
variable (h : WalshPicard w G κ η θ Seq) (b : LinearData G κ)
include h b

theorem uniform (T : ℝ) :
    ∃ β, 0 < β ∧ walshFactor G κ θ T β ≤ WavePLC.ratio 1 ∧
      ∃ C, C ≠ ∞ ∧ ∀ n, WeightedOn P 2 β T (Seq n) C := by
  let _ := w.probability
  obtain ⟨β,hβ,hq⟩ := small_walsh b θ T
  obtain ⟨C,hC,hc,he⟩ := geometric_budget (eNorm_ne_top (x := η))
    (hq.trans_lt (WavePLC.ratio_lt zero_lt_one))
  refine ⟨β,hβ,hq,C,hC,fun n => ?_⟩
  induction n with
  | zero =>
    rw [h.start]
    exact WeightedOn.of_const hβ.le fun _ _ => (pnorm_const zero_lt_two η).le.trans hc
  | succ n ih =>
    exact ((h.step n).affine b (h.regular n).pred (h.regular n).bound hβ.le ih).mono he.le

theorem cauchy (T : ℝ) : ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ n k : ℕ, ∀ a : ST d, a.1 ≤ T →
    pnorm P 2 (pt (Seq (n+k)) a - pt (Seq n) a) ≤ WavePLC.ratio 1 ^ n * B := by
  obtain ⟨β,hβ,hq,C,hC,hb⟩ := h.uniform b T
  have hs (n k : ℕ) : WeightedOn P 2 β T (Seq (n+k) - Seq n) (WavePLC.ratio 1 ^ n * (C+C)) := by
    induction n with
    | zero =>
      rw [pow_zero,one_mul]
      exact (hb _).sub (hb _) (by norm_num)
    | succ n ih =>
      rw [Nat.succ_add,pow_succ',mul_assoc]
      exact ((h.step (n+k)).lip (h.step n) b (h.regular _).pred (h.regular _).bound
        (h.regular _).pred (h.regular _).bound hβ.le ih).mono (mul_le_mul_left hq _)
  refine ⟨(C+C)*expo β (max T 0),ENNReal.mul_ne_top
    (ENNReal.add_ne_top.mpr ⟨hC,hC⟩) (expo_fin _ _),fun n k a ha => ?_⟩
  rw [← mul_assoc]
  exact (hs n k).unweight hβ.le ha

theorem compare (s : GaussianSolution w G κ η θ Z) (T : ℝ) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ n : ℕ, ∀ a : ST d, a.1 ≤ T →
      pnorm P 2 (pt Z a - pt (Seq n) a) ≤ WavePLC.ratio 1 ^ n * B := by
  obtain ⟨β,hβ,hq⟩ := small_walsh b θ T
  obtain ⟨C,hC,hb⟩ := (s.bound.sub (by norm_num) (h.regular 0).bound).before T
  have hs (n : ℕ) : WeightedOn P 2 β T (Z - Seq n) (WavePLC.ratio 1 ^ n * C) := by
    induction n with
    | zero => rw [pow_zero,one_mul]; exact WeightedOn.of_const hβ.le hb
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact (s.eq.lip (h.step n) b s.pred s.bound (h.regular n).pred (h.regular n).bound
        hβ.le ih).mono (mul_le_mul_left hq _)
  refine ⟨C*expo β (max T 0),ENNReal.mul_ne_top hC (expo_fin _ _),fun n a ha => ?_⟩
  rw [← mul_assoc]
  exact (hs n).unweight hβ.le ha

end WalshPicard

end BJ2026
