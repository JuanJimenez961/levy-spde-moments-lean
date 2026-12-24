module

public import BJ2026.MeasureSpectrum
public import LevySHE.Lag

/-!
# Causal kernels and the change to time lags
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


/-- Lebesgue measure on the positive time window, empty when t ≤ 0. -/
def during (t : ℝ) : Measure ℝ := volume.restrict (Ioo 0 t)

instance (t : ℝ) : IsFiniteMeasure (during t) := by
  unfold during
  infer_instance

theorem during_mass (t : ℝ) : during t univ = ENNReal.ofReal t := by
  simp [during,Real.volume_Ioo]

theorem during_mem (t : ℝ) : ∀ᵐ s ∂during t, s ∈ Ioo 0 t :=
  ae_restrict_mem measurableSet_Ioo

theorem during_zero (ht : t ≤ 0) : during t = 0 := by
  simp [during,Ioo_eq_empty_of_le ht]

theorem during_mono (h : t ≤ T) : during t ≤ during T :=
  Measure.restrict_mono_set _ (Ioo_subset_Ioo_right h)

theorem during_le (t : ℝ) : during t ≤ dt :=
  Measure.restrict_mono_set _ Ioo_subset_Ioi_self

theorem during_restrict (t : ℝ) : dt.restrict (Ioo 0 t) = during t := by
  rw [dt,Measure.restrict_restrict measurableSet_Ioo,inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
  rfl

theorem during_flip (t : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ s, f (t-s) ∂during t) = ∫⁻ r, f r ∂during t := by
  rw [during,← lintegral_indicator measurableSet_Ioo,← lintegral_indicator measurableSet_Ioo,
    ← lintegral_sub_left_eq_self _ t]
  refine lintegral_congr fun r => ?_
  have hm : t-r ∈ Ioo 0 t ↔ r ∈ Ioo 0 t := by simp only [mem_Ioo]; constructor <;> intro h <;>
    constructor <;> linarith
  by_cases h : r ∈ Ioo 0 t <;> simp [indicator,hm,h]

/-- Time integration of a causal column as in the heat library. -/
theorem during_lag {s : ℝ} (hs : 0 ≤ s) (f : ℝ → ℝ≥0∞) (T : ℝ) :
    (∫⁻ t, if s < t then f (t-s) else 0 ∂during T) =
      ∫⁻ r, f r ∂during (T-s) := LevySHE.lag_lintegral hs f

/-- The spatial measure S^{t,x}_s. -/
def lag (G : Kernel ℝ (Space d)) (a : ST d) : Kernel ℝ (Space d) :=
  Kernel.piecewise (measurableSet_Ioo (a := 0) (b := a.1))
    ((G.comap (fun s => a.1-s) (measurable_const.sub measurable_id)).map (fun y => a.2-y)) 0

instance (G : Kernel ℝ (Space d)) [IsSFiniteKernel G] (a : ST d) :
    IsSFiniteKernel (lag G a) := by unfold lag; infer_instance

theorem lag_in {s : ℝ} (hs : s ∈ Ioo 0 a.1) :
    lag G a s = (G (a.1-s)).map (fun y => a.2-y) := by
  rw [lag,Kernel.piecewise_apply,ite_eq_left hs,Kernel.map_apply (f := fun y => a.2-y) _ (measurable_const.sub measurable_id),
    Kernel.comap_apply]

theorem lag_out {s : ℝ} (hs : s ∉ Ioo 0 a.1) : lag G a s = 0 := by
  rw [lag,Kernel.piecewise_apply,ite_eq_right hs,zero_apply]

theorem lag_profile (hk : Measurable κ) (he : Function.Even κ)
    {s : ℝ} (hs : s ∈ Ioo 0 a.1) (w : Space d) :
    profile (lag G a) κ (s,w) = profile G κ (a.1-s,a.2-w) := by
  change (∫⁻ y, ‖κ (w-y)‖ₑ ∂lag G a s) = ∫⁻ y, ‖κ (a.2-w-y)‖ₑ ∂G (a.1-s)
  rw [lag_in hs,lintegral_map (g := fun y => a.2-y) (f := fun y => ‖κ (w-y)‖ₑ) (hk.comp (measurable_const.sub measurable_id)).eNorm
    (measurable_const.sub measurable_id)]
  refine lintegral_congr fun y => ?_
  rw [show w - (a.2-y) = -(a.2-w-y) by abel,he _]

theorem lag_power (G : Kernel ℝ (Space d)) (hk : Measurable κ) (he : Function.Even κ)
    (hp : 0 < p) (a : ST d) (s : ℝ) :
    kPower (lag G a) κ p s =
      (Ioo 0 a.1).indicator (fun u => kPower G κ p (a.1-u)) s := by
  by_cases hs : s ∈ Ioo 0 a.1
  · rw [indicator_of_mem hs]
    unfold kPower
    simp_rw [lag_profile hk he hs]
    exact lintegral_sub_left_eq_self (fun w => profile G κ (a.1-s,w) ^ p) a.2
  · rw [indicator_of_notMem hs]
    simp [kPower,profile,lag_out hs,ENNReal.zero_rpow_of_pos hp]

theorem lag_weighted (G : Kernel ℝ (Space d)) (hk : Measurable κ) (he : Function.Even κ)
    (hp : 0 < p) (a : ST d) (M : ℝ → ℝ≥0∞) :
    weighted (lag G a) κ M p =
      ∫⁻ r, M (a.1-r)^p * kPower G κ p r ∂during a.1 := by
  rw [weighted,← during_flip,← during_restrict,← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun s => ?_
  rw [lag_power G hk he hp]
  by_cases hs : s ∈ Ioo 0 a.1 <;> simp [hs]

def kernelMoment (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) (p t : ℝ) :=
  ∫⁻ r, kPower G κ p r ∂during t

theorem lag_total (G : Kernel ℝ (Space d)) (hk : Measurable κ) (he : Function.Even κ)
    (hp : 0 < p) (a : ST d) :
    totalKernel (lag G a) κ p = kernelMoment G κ p a.1 := by
  simpa [weighted,totalKernel,kernelMoment] using lag_weighted G hk he hp a (fun _ => 1)

def mass (G : Kernel ℝ (Space d)) (s : ℝ) := G s univ

theorem mass_meas (G : Kernel ℝ (Space d)) : Measurable (mass G) :=
  G.measurable_coe MeasurableSet.univ

end BJ2026
