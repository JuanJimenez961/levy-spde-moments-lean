module

public import BJ2026.Stationarity
public import BJ2026.Upper

/-!
# Equations (5.11) and (5.12). The stochastic and ordinary terms on a bounded interval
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

def noiseConstant (ξ : Noise d P) (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) (p T : ℝ) :=
  rosConstant ξ.ν p * max 1 (kernelMoment G κ 2 T ^ (p/2-1))

def driftMass (G : Kernel ℝ (Space d)) (T : ℝ) :=
  ∫⁻ r, mass G r ∂during T

theorem lag_sum (G : Kernel ℝ (Space d)) (b : LinearData G κ) (hp : 0 < p)
    (M : ℝ → ℝ≥0∞) (a : ST d) :
    (∫⁻ s, M s ^ p * (kPower (lag G a) κ 2 s + kPower (lag G a) κ p s) ∂dt) =
      ∫⁻ s, M s ^ p * (kPower G κ 2 (a.1-s) + kPower G κ p (a.1-s)) ∂during a.1 := by
  rw [← during_restrict,← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun s => ?_
  rw [lag_power G b.meas b.even zero_lt_two,lag_power G b.meas b.even hp]
  by_cases hs : s ∈ Ioo 0 a.1 <;> simp [hs]

theorem weighted_lag_finite [IsSFiniteKernel G] (b : LinearData G κ) (hC : C ≠ ∞)
    (hc : ∀ s ∈ Ioo 0 a.1, M s ≤ C) : weighted (lag G a) κ M 2 ≠ ∞ := by
  rw [lag_weighted G b.meas b.even zero_lt_two]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg zero_lt_two.le hC) (b.linear.finite a.1)) ?_
  rw [kernelMoment,← lintegral_const_mul _ (show Measurable (kPower G κ 2) from
    kPower_meas G b.meas _)]
  apply lintegral_mono_ae
  filter_upwards [during_mem a.1] with r hr
  exact mul_le_mul_left (ENNReal.rpow_le_rpow
    (hc _ ⟨sub_pos.mpr hr.2,sub_lt_self _ hr.1⟩) zero_lt_two.le) _

variable [IsSFiniteKernel G]

theorem Stochastic.interval (hu : Stochastic ξ G κ Z U) (hw : ξ.White)
    (b : LinearData G κ) (hz : ξ.Predictable Z) (hp : 2 ≤ p) (ha : a.1 ≤ T)
    (hm : Measurable M) (hC : C ≠ ∞) (hc : ∀ s ∈ Ioo 0 a.1, M s ≤ C)
    (h : ∀ u : ST d, u.1 ∈ Ioo 0 a.1 → pnorm P p (pt Z u) ≤ M u.1) :
    pnorm P p (pt U a) ^ p ≤ noiseConstant ξ G κ p T *
      ∫⁻ s, M s ^ p * (kPower G κ 2 (a.1-s) + kPower G κ p (a.1-s)) ∂during a.1 := by
  have hp' : 0 < p := by linarith
  have hi := hu a
  rw [← past_lift (Z := Z) (a := a)] at hi
  have hn := momentOnInterval hw hp b.meas (WavePLC.predictable_past hz a) hm
    (past_envelope hp' hz.measurable h) (weighted_lag_finite b hC hc) hi
  rw [lag_sum G b hp',lag_total G b.meas b.even zero_lt_two] at hn
  rw [pnorm_pow hp' (hu.meas hz b.meas a).aemeasurable]
  refine hn.trans (mul_le_mul_left (mul_le_mul_right (max_le_max le_rfl
    (ENNReal.rpow_le_rpow ?_ (by linarith : 0 ≤ p/2-1))) _) _)
  exact lintegral_mono' (during_mono ha) (fun _ => le_rfl)

theorem drift_interval [IsProbabilityMeasure P] (hz : Measurable Z) (hp : 1 ≤ p)
    (ha : a.1 ≤ T) (hm : Measurable M)
    (h : ∀ u : ST d, u.1 ∈ Ioo 0 a.1 → pnorm P p (pt Z u) ≤ M u.1) :
    pnorm P p (pt (drift G Z) a) ^ p ≤ driftMass G T ^ (p-1) *
      ∫⁻ r, mass G r * M (a.1-r) ^ p ∂during a.1 := by
  have hM : Measurable (fun r => M (a.1-r)) := hm.comp (measurable_const.sub measurable_id)
  have hj := jensen_power ((during a.1).withDensity (mass G)) hM hp
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    lintegral_withDensity_eq_lintegral_mul _ (mass_meas G) hM,
    lintegral_withDensity_eq_lintegral_mul _ (mass_meas G) (hM.pow_const p)] at hj
  simp only [Pi.mul_apply] at hj
  refine (ENNReal.rpow_le_rpow (drift_bound (G := G) hp hz a hm h)
    (by linarith : 0 ≤ p)).trans ?_
  simp_rw [mul_comm (M _) (mass G _)]
  exact hj.trans (mul_le_mul_left (ENNReal.rpow_le_rpow
    (lintegral_mono' (during_mono ha) (fun _ => le_rfl)) (by linarith)) _)

theorem Stochastic.interval_lip (hu : Stochastic ξ G κ (f ∘ Z - f ∘ Y) U)
    (hw : ξ.White) (b : LinearData G κ) (hz : ξ.Predictable Z) (hy : ξ.Predictable Y)
    (hf : LipschitzWith L f) (hp : 2 ≤ p) (ha : a.1 ≤ T) (hm : Measurable M)
    (hC : C ≠ ∞) (hc : ∀ s ∈ Ioo 0 a.1, M s ≤ C)
    (h : ∀ u : ST d, u.1 ∈ Ioo 0 a.1 → pnorm P p (pt (Z-Y) u) ≤ M u.1) :
    pnorm P p (pt U a) ^ p ≤ noiseConstant ξ G κ p T * (L : ℝ≥0∞) ^ p *
      ∫⁻ s, M s ^ p * (kPower G κ 2 (a.1-s) + kPower G κ p (a.1-s)) ∂during a.1 := by
  have hp' : 0 ≤ p := by linarith
  have hfm := hf.continuous.measurable
  have H := hu.interval hw b ((predictable_comp hz hfm).sub (predictable_comp hy hfm))
    hp ha (M := fun s => L * M s) (measurable_const.mul hm)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hC) (fun s hs => mul_le_mul_right (hc s hs) _)
    (fun u hs => (pnorm_lip hf (pt_meas hz.measurable u) (pt_meas hy.measurable u) p).trans
      (mul_le_mul_right (h u hs) _))
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hp',mul_assoc] at H ⊢
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp'
    (ENNReal.coe_ne_top (r := L)))]
  exact H

theorem drift_interval_lip [IsProbabilityMeasure P] (hz : Measurable Z) (hy : Measurable Y)
    (hf : LipschitzWith L f) (hp : 1 ≤ p) (ha : a.1 ≤ T) (hm : Measurable M)
    (h : ∀ u : ST d, u.1 ∈ Ioo 0 a.1 → pnorm P p (pt (Z-Y) u) ≤ M u.1) :
    pnorm P p (pt (drift G (f ∘ Z - f ∘ Y)) a) ^ p ≤
      driftMass G T ^ (p-1) * (L : ℝ≥0∞) ^ p *
        ∫⁻ r, mass G r * M (a.1-r) ^ p ∂during a.1 := by
  have hp' : 0 ≤ p := by linarith
  have hfm := hf.continuous.measurable
  have H := drift_interval (G := G) ((hfm.comp hz).sub (hfm.comp hy)) hp ha
    (M := fun s => L * M s) (measurable_const.mul hm)
    (fun u hs => (pnorm_lip hf (pt_meas hz u) (pt_meas hy u) p).trans
      (mul_le_mul_right (h u hs) _))
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hp',mul_left_comm (mass G _) ((L : ℝ≥0∞)^p)] at H
  rw [mul_assoc,← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp'
    (ENNReal.coe_ne_top (r := L)))]
  exact H

omit [IsSFiniteKernel G] in
theorem drift_interval_mass (ha : a.1 ≤ T) (hK : K ≠ ∞)
    (hk : ∀ r ∈ Ioc 0 T, mass G r ≤ K) (H : ℝ → ℝ≥0∞) :
    (∫⁻ r, mass G r * H (a.1-r) ∂during a.1) ≤ K * ∫⁻ s, H s ∂during a.1 := by
  rw [← during_flip a.1 H]
  rw [← lintegral_const_mul' _ _ hK]
  exact lintegral_mono_ae ((during_mem a.1).mono fun r hr =>
    mul_le_mul_left (hk r ⟨hr.1,hr.2.le.trans ha⟩) _)

end BJ2026
