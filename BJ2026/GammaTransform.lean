module

public import BJ2026.GammaLaw
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Example 1. The Gamma transform on its half-plane of convergence
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology Real ComplexConjugate
open Complex
variable {a b c u t v θ σ w p : ℝ} {z : ℂ}

theorem gamma_integral (ha : 0 < a) (hb : 0 < b) (F : ℝ → ℝ) :
    (∫ x, F x ∂gammaMeasure a b) = ∫ x, gammaPDFReal a b x * F x := by
  rw [gammaMeasure,integral_withDensity_eq_integral_toReal_smul
    (show Measurable (gammaPDF a b) from (measurable_gammaPDFReal a b).ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [gammaPDF,ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hb _),smul_eq_mul]

theorem gamma_normalization (ha : 0 < a) (hb : 0 < b) :
    (∫ x, gammaPDFReal a b x) = 1 := by
  let _ := isProbabilityMeasure_gammaMeasure ha hb
  simpa only [mul_one,integral_const,probReal_univ,one_smul] using
    (gamma_integral ha hb (fun _ => 1)).symm

theorem gamma_mgf (ha : 0 < a) (hb : 0 < b) (ht : t < b) :
    mgf id (gammaMeasure a b) t = (1-t/b)^(-a) := by
  have hc := sub_pos.mpr ht
  have he : (1-t/b)^(-a) = b^a / (b-t)^a := by
    rw [show 1-t/b = (b-t)/b by field_simp,Real.rpow_neg (by positivity),
      Real.div_rpow hc.le hb.le,inv_div]
  rw [mgf,gamma_integral ha hb,he]
  calc
    _ = b^a / (b-t)^a * (∫ x, gammaPDFReal a (b-t) x) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [id_eq,gammaPDFReal]
      split
      · rw [mul_assoc _ (Real.exp _) _,← Real.exp_add,show -(b*x)+t*x = -((b-t)*x) by ring]
        have hp := Real.rpow_pos_of_pos hc a
        field_simp
      · simp
    _ = _ := by rw [gamma_normalization ha hc,mul_one]

theorem gamma_exp_domain (ha : 0 < a) (hb : 0 < b) :
    Iio b ⊆ interior (integrableExpSet id (gammaMeasure a b)) := by
  apply interior_maximal _ isOpen_Iio
  intro t ht
  have hh : 0 < 1-t/b := sub_pos.mpr ((div_lt_one hb).mpr ht)
  exact Integrable.of_integral_ne_zero
    ((gamma_mgf ha hb ht).trans_ne (Real.rpow_pos_of_pos hh _).ne')

theorem gamma_slit (hb : 0 < b) (hz : z.re < b) :
    1-z/b ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  left
  rw [sub_re,one_re,div_ofReal_re]
  exact sub_pos.mpr ((div_lt_one hb).mpr hz)

theorem gamma_complexMGF (ha : 0 < a) (hb : 0 < b) (hz : z.re < b) :
    complexMGF id (gammaMeasure a b) z = (1-z/b)^(-(a:ℂ)) := by
  let D := {s : ℂ | s.re < b}
  let F := fun s : ℂ => (1-s/b)^(-(a:ℂ))
  have hm : AnalyticOnNhd ℂ (complexMGF id (gammaMeasure a b)) D :=
    analyticOnNhd_complexMGF.mono (fun _ hs => gamma_exp_domain ha hb hs)
  have hf : AnalyticOnNhd ℂ F D := by
    intro s hs
    exact (analyticAt_const.sub (analyticAt_id.div analyticAt_const
      (ofReal_ne_zero.mpr hb.ne'))).cpow analyticAt_const (gamma_slit hb hs)
  have he : ∃ᶠ r : ℝ in 𝓝[≠] 0, complexMGF id (gammaMeasure a b) r = F r := by
    apply Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)] with r hr
    have hp : 0 < 1-r/b := sub_pos.mpr ((div_lt_one hb).mpr hr)
    rw [complexMGF_ofReal,gamma_mgf ha hb hr,Complex.ofReal_cpow hp.le]
    simp only [F,ofReal_sub,ofReal_one,ofReal_div,ofReal_neg]
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hm hf
    ((convex_Iio b).linear_preimage reLm).isPreconnected
    (z₀ := (0:ℂ)) (by simpa [D] using hb) ?_ hz
  rw [frequently_iff_seq_forall] at he ⊢
  obtain ⟨s,hs,hs'⟩ := he
  refine ⟨fun n => (s n : ℂ),?_,hs'⟩
  rw [tendsto_nhdsWithin_iff] at hs ⊢
  exact ⟨by simpa [Function.comp_def] using (continuous_ofReal.tendsto _).comp hs.1,by simpa using hs.2⟩

theorem gamma_charFun (ha : 0 < a) (hb : 0 < b) (u : ℝ) :
    charFun (gammaMeasure a b) u = (1-I*u/b)^(-(a:ℂ)) := by
  rw [← complexMGF_id_mul_I,gamma_complexMGF ha hb (by simp [hb]),mul_comm _ I]

end BJ2026
