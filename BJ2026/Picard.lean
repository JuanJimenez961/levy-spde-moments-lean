module

public import BJ2026.StepBounds
public import WavePLC.Convergence

/-!
# Picard iteration and propagation of weighted moment bounds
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


/-- A single sequence, independent of the finite time window and the moment order. -/
structure Picard (ξ : Noise d P) (G : Kernel ℝ (Space d)) (κ : Space d → ℝ)
    (e : Equation) (X : ℕ → LevyIntegration.Field d Ω) : Prop where
  start : X 0 = e.free d Ω
  regular : ∀ n, Regular ξ (X n)
  step : ∀ n, Step ξ G κ e (X n) (X (n+1))

variable {X : ℕ → LevyIntegration.Field d Ω}

theorem geometric_budget (hC : C ≠ ∞) (hD : D < 1) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ C ≤ B ∧ C + D*B = B := by
  let S := (1-D)⁻¹
  have hn := (tsub_pos_iff_lt.mpr hD).ne'
  have hs : S ≠ ∞ := ENNReal.inv_ne_top.mpr hn
  have he : 1 + D*S = S := by
    have hh : (1-D)*S = 1 := ENNReal.mul_inv_cancel hn (ne_top_of_le_ne_top
      ENNReal.one_ne_top tsub_le_self)
    calc
      _ = (1-D)*S + D*S := by rw [hh]
      _ = S := by rw [← add_mul,tsub_add_cancel_of_le hD.le,one_mul]
  have hb : C + D*(S*C) = S*C := by
    simpa only [add_mul,one_mul,mul_assoc] using congrArg (· * C) he
  exact ⟨_,ENNReal.mul_ne_top hs hC,le_self_add.trans_eq hb,hb⟩

theorem small_contraction [IsSFiniteKernel G] (hw : ξ.White) (b : KernelData G κ)
    (e : Equation) (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞) (hg : LocMoment G κ p) (T : ℝ) :
    ∃ β : ℝ, 0 < β ∧ contraction ξ.ν G κ e p (during T) β ≤ WavePLC.ratio 1 := by
  have h0 : 0 < WavePLC.ratio 1 := by
    apply pos_iff_ne_zero.mpr
    intro hh
    have he := WavePLC.ratio_id zero_lt_one
    rw [hh,mul_zero] at he
    exact (show (2:ℝ≥0∞)⁻¹ ≠ 0 by simp) he.symm
  exact ((eventually_gt_atTop (0:ℝ)).and
    ((contraction_decay hw b e hp hm hg T).eventually (gt_mem_nhds h0))).exists.imp
      fun _ h => ⟨h.1,h.2.le⟩

variable [IsSFiniteKernel G]

theorem Step.bounded (s : Step ξ G κ e Z Y) (hw : ξ.White) (b : KernelData G κ)
    (hz : ξ.Predictable Z) (hb : BoundedP P 2 Z) : BoundedP P 2 Y := by
  intro T hT
  obtain ⟨C,hC,h⟩ := hb T hT
  have hm : markMoment ξ.ν 2 ≠ ∞ := hw.finite
  obtain ⟨β,hβ,hq⟩ := small_contraction hw b e le_rfl hm b.linear T
  have hf := (hq.trans_lt (WavePLC.ratio_lt zero_lt_one)).trans ENNReal.one_lt_top
  have h1 := s.affine hw b.toLinearData hz le_rfl hβ.le le_rfl hC (WeightedOn.of_const hβ.le h)
  exact ⟨_,ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr
    ⟨intercept_finite hw b e le_rfl hm b.linear hβ.le T,ENNReal.mul_ne_top hf.ne hC⟩)
    (expo_fin β (max T 0)),fun _ ha => h1.unweight hβ.le ha⟩

theorem picard_exists (hw : ξ.White) (b : KernelData G κ) (e : Equation) :
    ∃ X, Picard ξ G κ e X := by
  let R := {Z : LevyIntegration.Field d Ω // Regular ξ Z}
  have h (Z : R) : ∃ Y : R, Step ξ G κ e Z.val Y.val := by
    obtain ⟨Y,hy,hc,hs⟩ := step_exists hw b e Z.property
    exact ⟨⟨Y,hy,hs.bounded hw b Z.property.pred Z.property.bound,hc⟩,hs⟩
  choose F hF using h
  let X : ℕ → R := Nat.rec ⟨e.free d Ω,regular_free e ξ⟩ (fun _ => F)
  exact ⟨fun n => (X n).val,rfl,fun n => (X n).property,fun n => hF (X n)⟩

theorem Picard.uniform (h : Picard ξ G κ e X) (hw : ξ.White) (b : LinearData G κ)
    (hp : 2 ≤ p) (hβ : 0 ≤ β) (hi : intercept ξ.ν G κ e p μ β ≠ ∞)
    (hs : contraction ξ.ν G κ e p μ β < 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ T, during T ≤ μ → ∀ n, WeightedOn P p β T (X n) C := by
  let _ := ξ.isProbability
  obtain ⟨B,hB,hle,he⟩ := geometric_budget hi hs
  refine ⟨B,hB,fun T hT n => ?_⟩
  induction n with
  | zero =>
    rw [h.start]
    apply WeightedOn.of_const hβ
    intro a _
    exact (pnorm_const (P := P) (by linarith : 0 < p) e.η).le.trans
      (le_trans (le_trans le_self_add le_self_add) hle)
  | succ n ih =>
    exact ((h.step n).affine hw b (h.regular n).pred hp hβ hT hB ih).mono he.le

theorem Picard.local_bound (h : Picard ξ G κ e X) (hw : ξ.White) (b : KernelData G κ)
    (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞) (hg : LocMoment G κ p) (T : ℝ) :
    ∃ β : ℝ, 0 < β ∧ contraction ξ.ν G κ e p (during T) β ≤ WavePLC.ratio 1 ∧
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n, WeightedOn P p β T (X n) C := by
  obtain ⟨β,hβ,hq⟩ := small_contraction hw b e hp hm hg T
  obtain ⟨C,hC,hb⟩ := h.uniform hw b.toLinearData hp hβ.le
    (intercept_finite hw b e hp hm hg hβ.le T) (hq.trans_lt (WavePLC.ratio_lt zero_lt_one))
  exact ⟨β,hβ,hq,C,hC,hb T le_rfl⟩

end BJ2026
