module

public import BJ2026.PoissonSymbol
public import BJ2026.SpectrumLimit

/-!
# Poisson convolution at every separation and characteristic function at angular frequency
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped Real ComplexConjugate RealInnerProductSpace Topology
variable {a b r s t x u : ℝ} {d : ℕ}

theorem poissonKernel_bound (hr : 0 < r) (x : Space d) :
    ‖poissonKernel d r x‖ ≤ poissonKernel d r 0 := by
  rw [Real.norm_of_nonneg (poissonKernel_pos hr x).le,poissonKernel,poissonKernel,
    norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.rpow_le_rpow (sq_nonneg r) (le_add_of_nonneg_right (sq_nonneg _)) (by positivity))

theorem poissonKernel_sq (d : ℕ) (hr : 0 < r) :
    MemLp (complexify (poissonKernel d r)) 2 volume := by
  have hi := complexify_integrable (poisson_integrable d hr)
  rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
  simp_rw [sq]
  apply hi.norm.mul_bdd (c := poissonKernel d r 0) hi.aestronglyMeasurable.norm
  exact ae_of_all _ fun x => by
    simpa only [norm_norm,complexify,Complex.norm_real] using poissonKernel_bound hr x

theorem poissonH_mul (r s : ℝ) (x : Space d) :
    poissonH d r x * poissonH d s x = poissonH d (r+s) x := by
  rw [poissonH,poissonH,poissonH,← Complex.ofReal_mul,← Real.exp_add,neg_add,add_mul]

theorem poissonH_integrable (d : ℕ) (hr : 0 < r) :
    Integrable (𝓕 (complexify (poissonKernel d r))) := by
  have h := ((ft_weak (complexify_integrable (poisson_integrable d (half_pos hr)))).memLp.mp
    (poissonKernel_sq d (half_pos hr)))
  rw [poisson_fourier d (half_pos hr)] at h
  rw [poisson_fourier d hr]
  refine (h.integrable_mul h).congr (ae_of_all _ fun x => ?_)
  rw [Pi.mul_apply,poissonH_mul,add_halves]

theorem poisson_inversion (hr : 0 < r) (x : Space d) :
    (∫ ξ, phase x ξ * poissonH d r ξ) = (poissonKernel d r x : ℂ) := by
  have hi := complexify_integrable (poisson_integrable d hr)
  have hc : Continuous (complexify (poissonKernel d r)) :=
    Complex.continuous_ofReal.comp (poissonKernel_cont d hr)
  have e := hi.fourierInv_fourier_eq (poissonH_integrable d hr) (hc.continuousAt (x := -x))
  rw [Real.fourierInv_eq_fourier_neg,neg_neg,poisson_fourier d hr,← massFT_volume,
    massFT,complexify,poissonKernel_even d r x] at e
  simp_rw [phase_symm x]
  exact e

theorem poisson_semigroup (hr : 0 < r) (hs : 0 < s) (x : Space d) :
    (∫ y, poissonKernel d r y * poissonKernel d s (y-x)) = poissonKernel d (r+s) x := by
  have hh := (ft_weak (complexify_integrable (poisson_integrable d hr))).inner
    (ft_weak ((complexify_integrable (poisson_integrable d hs)).comp_sub_right x))
    (poissonKernel_sq d hr) ((poissonKernel_sq d hs).comp_measurePreserving
      (measurePreserving_sub_right volume x))
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,← poisson_inversion (add_pos hr hs)]
  refine Eq.trans ?_ (Eq.trans hh ?_)
  · apply integral_congr_ae
    exact ae_of_all _ fun y => by simp [complexify,mul_comm]
  · apply integral_congr_ae
    refine ae_of_all _ fun ξ => ?_
    dsimp only
    rw [ft_translate,poisson_fourier d hr,poisson_fourier d hs,mul_assoc,
      show conj (poissonH d r ξ) = poissonH d r ξ from Complex.conj_ofReal _,mul_comm (poissonH d s ξ),
      poissonH_mul]

theorem poisson_auto (hr : 0 < r) (x : Space d) :
    auto (poissonKernel d (r/2)) x = ‖poissonKernel d r x‖ₑ := by
  have hh := poisson_semigroup (half_pos hr) (half_pos hr) (-x)
  rw [add_halves,poissonKernel_even d r x] at hh
  simp only [sub_neg_eq_add] at hh
  have hi := Integrable.of_integral_ne_zero (hh.trans_ne (poissonKernel_pos hr x).ne')
  rw [Real.eNorm_of_nonneg (poissonKernel_pos hr x).le,← hh,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y =>
      mul_nonneg (poissonKernel_pos (half_pos hr) y).le (poissonKernel_pos (half_pos hr) _).le)]
  simp only [auto,Real.eNorm_of_nonneg (poissonKernel_pos (half_pos hr) _).le,
    ENNReal.ofReal_mul (poissonKernel_pos (half_pos hr) _).le]

theorem poisson_probability (d : ℕ) (hr : 0 < r) :
    IsProbabilityMeasure (testLaw (poissonKernel d r)) := by
  constructor
  rw [testLaw,spatialLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    poisson_mass d hr]

theorem poisson_characteristic (hr : 0 < r) (x : Space d) :
    charFun (testLaw (poissonKernel d r)) x = (Real.exp (-r * ‖x‖) : ℂ) := by
  have eq (y : Space d) : characters (testLaw (poissonKernel d r)) y =
      measureFT (testLaw (poissonKernel d r)) y := by
    simp only [characters,measureFT,massFT,phase_symm y,mul_one]
  rw [charFun_characters,eq,testLaw,measureFT_density (poissonKernel_cont d hr).measurable
    (fun y => (poissonKernel_pos hr y).le),poisson_fourier d hr,poissonH,
    angular,norm_smul,freqScale,norm_inv,norm_neg,Real.norm_of_nonneg (by positivity),
    mul_inv_cancel_left₀ (by positivity : (2:ℝ)*π ≠ 0)]

end BJ2026
