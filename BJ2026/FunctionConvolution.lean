module

public import BJ2026.Bessel
public import BJ2026.Riesz

/-!
# Theorem 4.1(b,c) for real inputs specified as Lᵖ classes
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {κ u : Space d → ℝ} {p q α : ℝ} {C : ℝ≥0∞}

private theorem norm_eq_spatial (hp : 0 < p) (hu : AEStronglyMeasurable u volume) :
    eLpNorm u (ENNReal.ofReal p) volume = spatialNorm p (fun x => ‖u x‖ₑ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top hu,ENNReal.toReal_ofReal hp.le,one_div]
  rfl

/-- The positive majorant controls the absolute integral at almost every point.
This step excludes any use of the default value of a divergent Bochner integral. -/
private theorem conv_from_majorant (hk : Measurable κ) (hp : 0 < p) (hq : 0 < q)
    (hu : MemLp u (ENNReal.ofReal q) volume) (hc : C ≠ ∞)
    (H : ∀ f : Space d → ℝ≥0∞, Measurable f → spatialNorm q f ≠ ∞ →
      spatialNorm p (posConv f (fun y => ‖κ y‖ₑ)) ≤ C * spatialNorm q f) :
    (∀ᵐ x ∂volume, Integrable fun y => u y * κ (x-y)) ∧
    MemLp (spConv κ volume u) (ENNReal.ofReal p) volume ∧
    eLpNorm (spConv κ volume u) (ENNReal.ofReal p) volume ^ (2:ℕ) ≤
      C ^ (2:ℕ) * eLpNorm u (ENNReal.ofReal q) volume ^ (2:ℕ) := by
  let v := hu.aestronglyMeasurable.mk u
  have hv : Measurable v := hu.aestronglyMeasurable.measurable_mk
  have hvu : v =ᵐ[volume] u := hu.aestronglyMeasurable.ae_eq_mk.symm
  have he (x : Space d) :
      (fun y => v y * κ (x-y)) =ᵐ[volume] fun y => u y * κ (x-y) :=
    hvu.mono fun _ h => congrArg (· * _) h
  have hconv : spConv κ volume u = spConv κ volume v :=
    funext fun x => integral_congr_ae (he x).symm
  let F := posConv (fun y => ‖v y‖ₑ) (fun y => ‖κ y‖ₑ)
  have hm : Measurable F := posConv_meas hv.eNorm hk.eNorm
  have hvq : spatialNorm q (fun x => ‖v x‖ₑ) = eLpNorm u (ENNReal.ofReal q) volume :=
    (norm_eq_spatial hq hv.aestronglyMeasurable).symm.trans (eLpNorm_congr_ae hvu)
  have hfin : spatialNorm q (fun x => ‖v x‖ₑ) ≠ ∞ := by
    rw [hvq]
    exact hu.eLpNorm_lt_top.ne
  have hb : spatialNorm p F ≤ C * spatialNorm q (fun x => ‖v x‖ₑ) := H _ hv.eNorm hfin
  have hF : spatialNorm p F ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top hc hfin) hb
  have hl : (∫⁻ x, F x ^ p) ≠ ∞ := by
    rw [← spatialNorm_pow hp]
    exact ENNReal.rpow_ne_top_of_nonneg hp.le hF
  have hme : AEStronglyMeasurable (spConv κ volume v) volume :=
    (spConv_meas volume hk hv).aestronglyMeasurable
  have hbound : eLpNorm (spConv κ volume v) (ENNReal.ofReal p) volume ≤ spatialNorm p F := by
    rw [norm_eq_spatial hp hme]
    apply spatialNorm_mono hp
    intro x
    simpa only [spConv,F,posConv,eNorm_mul] using
      eNorm_integral_le_lintegral_eNorm (fun y => v y * κ (x-y))
  rw [hconv,← hvq,← mul_pow]
  refine ⟨?_,hbound.trans_lt (lt_top_iff_ne_top.mpr hF),
    pow_le_pow_left₀ zero_le (hbound.trans hb) _⟩
  filter_upwards [ae_lt_top (hm.pow_const p) hl] with x hx
  have hFx : F x < ∞ := by
    by_contra! h
    rw [top_le_iff.mp h,ENNReal.top_rpow_of_pos hp] at hx
    exact lt_irrefl _ hx
  refine Integrable.congr ?_ (he x)
  refine ⟨(hv.mul (hk.comp (measurable_const.sub measurable_id))).aestronglyMeasurable,
    hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  simpa only [F,posConv,eNorm_mul] using hFx

/-- Theorem 4.1(b), with the finite constant fixed independently of the input. -/
theorem riesz_convolution_lp (ha : 0 < α) (hd : α < d) (hq : 1 < q)
    (hq' : q < 2*d/α) (he : 1/p = 1/q - α/(2*d))
    (hu : MemLp u (ENNReal.ofReal q) volume) :
    let k := riesz d (α/2)
    let C := rieszBound d (α/2) p q ^ (2:ℕ)
    C ≠ ∞ ∧ (∀ᵐ x ∂volume, Integrable fun y => u y * k (x-y)) ∧
    MemLp (spConv k volume u) (ENNReal.ofReal p) volume ∧
    eLpNorm (spConv k volume u) (ENNReal.ofReal p) volume ^ (2:ℕ) ≤
      C * eLpNorm u (ENNReal.ofReal q) volume ^ (2:ℕ) := by
  have r : RieszRange d (α/2) p q := by
    apply RieszRange.of_order (by positivity) (by linarith) hq
    · rw [div_div_eq_mul_div, mul_comm (d:ℝ)]
      exact hq'
    · rw [he,div_div]
  exact ⟨ENNReal.pow_ne_top (rieszBound_finite r),
    conv_from_majorant (riesz_meas _ _) r.target (zero_lt_one.trans hq) hu
      (rieszBound_finite r) (fun _ => rieszYoung r)⟩

/-- Theorem 4.1(c). The mass in Young's inequality is one. -/
theorem bessel_convolution_lp (ha : 0 < α) (hp : 1 ≤ p)
    (hu : MemLp u (ENNReal.ofReal p) volume) :
    let k := bessel d (α/2)
    (∀ᵐ x ∂volume, Integrable fun y => u y * k (x-y)) ∧
    MemLp (spConv k volume u) (ENNReal.ofReal p) volume ∧
    eLpNorm (spConv k volume u) (ENNReal.ofReal p) volume ^ (2:ℕ) ≤
      eLpNorm u (ENNReal.ofReal p) volume ^ (2:ℕ) := by
  have h0 := zero_lt_one.trans_le hp
  have hk := bessel_meas d (α/2)
  have hy (f : Space d → ℝ≥0∞) (hf : Measurable f) (_ : spatialNorm p f ≠ ∞) :
      spatialNorm p (posConv f (fun y => ‖bessel d (α/2) y‖ₑ)) ≤ 1 * spatialNorm p f := by
    simpa only [bessel_mass d (half_pos ha),mul_one,one_mul] using spatialYoung hf hk.eNorm hp
  simpa only [one_pow,one_mul] using
    conv_from_majorant hk h0 h0 hu ENNReal.one_ne_top hy

end BJ2026
