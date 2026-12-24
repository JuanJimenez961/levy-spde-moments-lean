module

public import BJ2026.Gamma

/-!
# The variance Gamma calculation in probability

The law of a Gamma value is the shape-rate law from Mathlib. First
compute its moments, then use independence on the original probability
space. The clock volume is written w. A zero volume has value zero.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
noncomputable section
namespace BJ2026

theorem gammaAbsoluteMoment {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) :
    moment (gammaMeasure a b) p id =
      ENNReal.ofReal (Real.Gamma (a+p) / (Real.Gamma a * b^p)) := by
  let c := Real.Gamma (a+p) / (Real.Gamma a * b^p)
  have hc : 0 < c := by unfold c; positivity
  have hm (s : ℝ) : Measurable (gammaPDF s b) :=
    (measurable_gammaPDFReal s b).ennreal_ofReal
  rw [moment,gammaMeasure,lintegral_withDensity_eq_lintegral_mul _ (hm a)
    (measurable_id.eNorm.pow_const p)]
  calc
    _ = ∫⁻ z, ENNReal.ofReal c * gammaPDF (a+p) b z := by
      apply lintegral_congr_ae
      filter_upwards [show ∀ᵐ z : ℝ, z ≠ 0 from ae_iff.mpr (by simp)] with z hz
      simp only [Pi.mul_apply,id_eq]
      rcases lt_or_gt_of_ne hz with h | h
      · simp [gammaPDF_of_neg h]
      rw [gammaPDF_of_nonneg h.le,gammaPDF_of_nonneg h.le,Real.eNorm_eq_ofReal_abs,
        abs_of_pos h, ENNReal.ofReal_rpow_of_nonneg h.le hp.le,
        ← ENNReal.ofReal_mul hc.le,← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hga := Real.Gamma_pos_of_pos ha
      have hgb := Real.Gamma_pos_of_pos (add_pos ha hp)
      unfold c
      rw [Real.rpow_add hb, show a+p-1 = a-1+p by ring, Real.rpow_add h]
      field_simp
    _ = _ := by
      rw [lintegral_const_mul _ (hm _),lintegral_gammaPDF_eq_one (add_pos ha hp) hb,mul_one]

theorem gamma_nonnegative (a b : ℝ) : ∀ᵐ z ∂gammaMeasure a b, 0 ≤ z := by
  rw [ae_iff,gammaMeasure]
  simp only [not_le]
  change (volume.withDensity (gammaPDF a b)) (Iio 0) = 0
  rw [withDensity_apply _ measurableSet_Iio]
  rw [setLIntegral_congr_fun measurableSet_Iio
    (fun z (hz : z < 0) => gammaPDF_of_neg hz),lintegral_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {a b : ℝ}

theorem gammaMoments (ha : 0 < a) (hb : 0 < b) (hm : AEMeasurable X P)
    (h : P.map X = gammaMeasure a b) :
    MemLp X 2 P ∧ (∫ ω, X ω ∂P) = a / b ∧ variance X P = a / b^2 := by
  have he (p : ℝ) (hp : 0 < p) :
      moment P p X = ENNReal.ofReal (Real.Gamma (a+p) / (Real.Gamma a * b^p)) := by
    rw [← gammaAbsoluteMoment ha hb hp,← h,moment,
      show moment (P.map X) p id = _ from rfl]
    exact (lintegral_map' (measurable_id.eNorm.pow_const p).aemeasurable hm).symm
  have h1 := he 1 (by norm_num)
  have h2 := he 2 (by norm_num)
  have h₂ : MemLp X 2 P := by
    have he' := (moment_finite_iff (by norm_num : (0:ℝ) < 2) hm).mp
      (h2.trans_ne ENNReal.ofReal_ne_top)
    simpa using he'
  have hx : 0 ≤ᵐ[P] X := by
    have hz := gamma_nonnegative a b
    rw [← h] at hz
    exact (ae_map_iff hm measurableSet_Ici).mp hz
  have hg := Real.Gamma_pos_of_pos ha
  have hm1 : (∫ ω, X ω ∂P) = a / b := by
    rw [integral_eq_lintegral_of_nonneg_ae hx hm.aestronglyMeasurable]
    have hnorm : (∫⁻ ω, ENNReal.ofReal (X ω) ∂P) = moment P 1 X := by
      refine lintegral_congr_ae ?_
      filter_upwards [hx] with ω hω
      simp [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (show 0 ≤ X ω from hω)]
    rw [hnorm,h1,Real.Gamma_add_one ha.ne',Real.rpow_one,ENNReal.toReal_ofReal (by positivity)]
    field_simp
  refine ⟨h₂,hm1,?_⟩
  have he2 : (∫ ω, (X^2) ω ∂P) = (moment P 2 X).toReal := by
    change (∫ ω, X ω ^ 2 ∂P) = _
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      h₂.integrable_sq.aestronglyMeasurable,moment]
    simp_rw [ENNReal.rpow_two,Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
  rw [variance_eq_sub h₂,he2,h2,hm1,show a+2 = a+1+1 by ring,
    Real.Gamma_add_one (by positivity),Real.Gamma_add_one ha.ne',Real.rpow_two,
    ENNReal.toReal_ofReal (by positivity)]
  field_simp
  ring

/-- Example 2, at positive volume w. Independence is needed to subtract
the Gamma components without a mixed variance term. -/
theorem varianceGammaLaw {w θ σ v : ℝ} (hw : 0 < w) (hs : 0 < σ) (hv : 0 < v)
    (hx : AEMeasurable X P) (hy : AEMeasurable Y P) (hind : IndepFun X Y P)
    (hxlaw : P.map X = gammaMeasure (w/v) (1/(v*cPlus θ σ v)))
    (hylaw : P.map Y = gammaMeasure (w/v) (1/(v*cMinus θ σ v))) :
    (∫ ω, X ω - Y ω ∂P) = θ*w ∧
      variance (fun ω => X ω - Y ω) P = (σ^2 + v*θ^2)*w := by
  obtain ⟨h₁,h₂⟩ := rates_positive θ hs hv
  obtain ⟨mx,ex,vx⟩ := gammaMoments (by positivity) (by positivity) hx hxlaw
  obtain ⟨my,ey,vy⟩ := gammaMoments (by positivity) (by positivity) hy hylaw
  constructor
  · rw [integral_sub (mx.integrable (by norm_num)) (my.integrable (by norm_num)),ex,ey]
    calc
      _ = (cPlus θ σ v - cMinus θ σ v)*w := by field_simp
      _ = _ := by rw [rates_difference]
  · rw [variance_fun_sub mx my,hind.covariance_eq_zero mx my,vx,vy,
      ← varianceGammaRate θ σ hv]
    field_simp
    ring

end BJ2026
