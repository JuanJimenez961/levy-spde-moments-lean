module

public import BJ2026.PicardDifferences
public import BJ2026.Volterra

/-!
# Equations (5.8), (5.9) and (5.13) on the same sequence of iterates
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


variable {M H : ℝ → ℝ≥0∞} {X : ℕ → LevyIntegration.Field d Ω} {K : ℝ≥0∞}

variable [IsSFiniteKernel G]

theorem Picard.recurrence_two (h : Picard ξ G κ e X) (hw : ξ.White)
    (b : KernelData G κ) (hK : K ≠ ∞) (hk : ∀ r ∈ Ioc 0 T, mass G r ≤ K)
    (n : ℕ) (ht : t ≤ T) :
    maxMoment P 2 (increments X (n+1)) t ≤ recurrenceConstant ξ G κ e 2 T K * 2 *
      ∫⁻ s, maxMoment P 2 (increments X n) s * (kPower G κ 2 (t-s) + 1) ∂during t := by
  refine (h.recurrence hw b le_rfl hw.finite b.linear hK hk n ht).trans ?_
  rw [mul_assoc,← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ∞)]
  refine mul_le_mul_right (lintegral_mono fun s => ?_) _
  rw [mul_left_comm (2:ℝ≥0∞),two_mul,recurrenceKernel,add_add_add_comm]
  exact mul_le_mul_right (add_le_add le_rfl le_self_add) _

theorem Picard.summable (h : Picard ξ G κ e X) (hw : ξ.White)
    (b : KernelData G κ) (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞)
    (hg : LocMoment G κ p) (hK : K ≠ ∞) (hk : ∀ r ∈ Ioc 0 T, mass G r ≤ K) :
    (∑' n, (⨆ t ∈ Icc 0 T, maxMoment P p (increments X n) t) ^ p⁻¹) ≠ ∞ := by
  have hp' : 0 < p := by linarith
  let R := recurrenceConstant ξ G κ e p T K
  have hR : R ≠ ∞ := recurrenceConstant_finite hw b hp hm hK T e
  let k := fun r => R * recurrenceKernel G κ p r
  have hkm : Measurable k := measurable_const.mul (recurrenceKernel_meas G b.meas p)
  have hkf : (∫⁻ r, k r ∂during T) ≠ ∞ := by
    rw [show k = _ from rfl,lintegral_const_mul' R _ hR]
    exact ENNReal.mul_ne_top hR (recurrenceKernel_finite b.toLinearData hg T)
  obtain ⟨B,hB,hb⟩ := h.increment_bound hw b hp hm hg T
  refine volterra_summable (D := fun n => maxMoment P p (increments X n)) hkm hkf
    (ENNReal.rpow_ne_top_of_nonneg hp'.le hB) ?_ ?_ hp'
  · intro t ht
    exact iSup_le fun x => (pnorm_le hp'
      (pt_meas (h.increment_meas 0) (t,x)).aemeasurable).mp (hb 0 (t,x) ht.2)
  · intro n t ht
    refine (h.recurrence hw b hp hm hg hK hk n ht.2).trans_eq ?_
    rw [← lintegral_const_mul' R _ hR]
    exact lintegral_congr fun s => mul_left_comm _ _ _

end BJ2026
