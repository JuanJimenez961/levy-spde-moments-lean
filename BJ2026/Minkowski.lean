module

public import BJ2026.Layer
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Two integral inequalities used in Section 3

Minkowski for a positive measure in the inner integral, and Jensen
for a finite weight without division by its mass. The latter formulation
also covers zero mass. All powers are real powers in ℝ≥0∞.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace BJ2026

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} {μ : Measure Y} {p q : ℝ}

private theorem cancel_power (hc : p.HolderConjugate q) {a b : ℝ≥0∞}
    (ha : a ≠ ∞) (h : a ≤ b * a ^ q⁻¹) : a ^ p⁻¹ ≤ b := by
  have hp := hc.pos
  have hq := hc.symm.pos
  by_cases hz : a = 0
  · simpa only [hz,ENNReal.zero_rpow_of_pos (by positivity : 0 < p⁻¹)] using
      (zero_le : (0:ℝ≥0∞) ≤ b)
  apply (ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos (p := q⁻¹) (pos_iff_ne_zero.mpr hz) ha).ne'
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ha)).mp
  rwa [← ENNReal.rpow_add _ _ hz ha,hc.inv_add_inv_eq_one,ENNReal.rpow_one]

theorem minkowski_truncated [IsFiniteMeasure P] [SFinite μ] {F : Ω × Y → ℝ≥0∞}
    (hc : p.HolderConjugate q) (hm : Measurable F)
    {U : Ω → ℝ≥0∞} (hu : Measurable U) (hfin : (∫⁻ ω, U ω ^ p ∂P) ≠ ∞)
    (hU : ∀ ω, U ω ≤ ∫⁻ y, F (ω,y) ∂μ) :
    (∫⁻ ω, U ω ^ p ∂P) ^ p⁻¹ ≤ ∫⁻ y, (∫⁻ ω, F (ω,y) ^ p ∂P) ^ p⁻¹ ∂μ := by
  apply cancel_power hc hfin
  let G (ω : Ω) (y : Y) := F (ω,y) * U ω ^ (p-1)
  have hg : Measurable (Function.uncurry G) :=
    hm.mul ((hu.comp measurable_fst).pow_const _)
  calc
    _ ≤ ∫⁻ ω, ∫⁻ y, G ω y ∂μ ∂P := by
      apply lintegral_mono
      intro ω
      have hf : Measurable (fun y => F (ω,y)) := hm.comp measurable_prodMk_left
      have he : U ω ^ p = U ω * U ω ^ (p - 1) := by
        simpa only [add_sub_cancel, ENNReal.rpow_one] using
          ENNReal.rpow_add_of_nonneg (x := U ω) 1 (p-1) zero_le_one hc.sub_one_pos.le
      dsimp only [G]
      rw [lintegral_mul_const _ hf, he]
      exact mul_le_mul_left (hU ω) _
    _ = ∫⁻ y, ∫⁻ ω, G ω y ∂P ∂μ := lintegral_lintegral_swap hg.aemeasurable
    _ ≤ _ := by
      rw [← lintegral_mul_const _ (show Measurable
        (fun y => (∫⁻ ω, F (ω,y) ^ p ∂P) ^ p⁻¹) from
          (hm.pow_const p).lintegral_prod_left'.pow_const _)]
      apply lintegral_mono
      intro y
      have hf : Measurable (fun ω => F (ω,y)) := hm.comp measurable_prodMk_right
      simpa only [one_div] using
        ENNReal.lintegral_mul_rpow_le_lintegral_rpow_mul_lintegral_rpow
          (μ := P) hc hf.aemeasurable hu.aemeasurable

theorem minkowski_finite [IsFiniteMeasure P] [SFinite μ] {F : Ω × Y → ℝ≥0∞}
    (hp : 1 ≤ p) (hm : Measurable F) :
    (∫⁻ ω, (∫⁻ y, F (ω,y) ∂μ) ^ p ∂P) ≤
      (∫⁻ y, (∫⁻ ω, F (ω,y) ^ p ∂P) ^ p⁻¹ ∂μ) ^ p := by
  rcases hp.eq_or_lt with rfl | hp
  · simp only [ENNReal.rpow_one,inv_one]
    exact (lintegral_lintegral_swap (f := fun ω y => F (ω,y)) hm.aemeasurable).le
  have hp' := zero_lt_one.trans hp
  let U (n : ℕ) (ω : Ω) := min (n:ℝ≥0∞) (∫⁻ y, F (ω,y) ∂μ)
  have hU (n) : Measurable (U n) := measurable_const.min hm.lintegral_prod_right'
  have he (ω) : (∫⁻ y, F (ω,y) ∂μ)^p = ⨆ n, U n ω ^ p := by
    rw [← ENNReal.iSup_rpow_of_nonneg hp'.le]
    unfold U
    rw [← iSup_inf_eq,ENNReal.iSup_natCast,top_inf_eq]
  simp_rw [he]
  rw [lintegral_iSup (fun n => (hU n).pow_const p) (fun i j hij ω =>
    ENNReal.rpow_le_rpow (min_le_min (Nat.cast_le.mpr hij) le_rfl) hp'.le)]
  apply iSup_le
  intro n
  have hf : (∫⁻ ω, U n ω ^ p ∂P) ≠ ∞ := by
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hp'.le (ENNReal.natCast_ne_top n)) (measure_ne_top P univ))
    rw [← lintegral_const]
    exact lintegral_mono fun _ => ENNReal.rpow_le_rpow (min_le_left _ _) hp'.le
  have H := minkowski_truncated (Real.HolderConjugate.conjExponent hp) hm (hU n) hf
    (μ := μ) (fun _ => min_le_right _ _)
  simpa only [ENNReal.rpow_inv_rpow hp'.ne'] using ENNReal.rpow_le_rpow H hp'.le

/-- Integral Minkowski including arbitrary σ-finite spatial volume. -/
theorem minkowski_power [SigmaFinite P] [SFinite μ] {F : Ω × Y → ℝ≥0∞}
    (hp : 1 ≤ p) (hm : Measurable F) :
    (∫⁻ ω, (∫⁻ y, F (ω,y) ∂μ) ^ p ∂P) ≤
      (∫⁻ y, (∫⁻ ω, F (ω,y) ^ p ∂P) ^ p⁻¹ ∂μ) ^ p := by
  have h0 := zero_lt_one.trans_le hp
  rw [← setLIntegral_univ,← iUnion_spanningSets P,setLIntegral_iUnion_of_directed _
    (fun i j => ⟨max i j,spanningSets_mono (le_max_left _ _),spanningSets_mono (le_max_right _ _)⟩)]
  apply iSup_le
  intro i
  let _ : IsFiniteMeasure (P.restrict (spanningSets P i)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_spanningSets_lt_top _ _⟩
  refine (minkowski_finite hp hm).trans (ENNReal.rpow_le_rpow (lintegral_mono fun y =>
    ENNReal.rpow_le_rpow ?_ (by positivity)) h0.le)
  exact lintegral_mono' Measure.restrict_le_self le_rfl

/-- Jensen with the finite mass written explicitly. At p = 1 the
factor with exponent zero is one, even when μ is the zero measure. -/
theorem jensen_power (μ : Measure Y) {f : Y → ℝ≥0∞} (hf : Measurable f) (hp : 1 ≤ p) :
    (∫⁻ y, f y ∂μ)^p ≤ μ univ ^ (p-1) * ∫⁻ y, f y ^ p ∂μ := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  let q := p.conjExponent
  have hc : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc hf.aemeasurable
    (aemeasurable_const (b := (1:ℝ≥0∞)))
  simp only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_const,one_mul,one_div] at h
  have hq := hc.symm.pos
  have he : q⁻¹*p = p-1 := by
    nth_rw 1 [← hc.sub_one_mul_conj]
    rw [mul_left_comm,inv_mul_cancel₀ hq.ne',mul_one]
  have hh := ENNReal.rpow_le_rpow h hc.pos.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hc.pos.le, ENNReal.rpow_inv_rpow hc.pos.ne',
    ← ENNReal.rpow_mul, he,mul_comm] at hh

end BJ2026
