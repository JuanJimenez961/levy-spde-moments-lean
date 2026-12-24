module

public import BJ2026.SpectralIdentification

/-!
# The reciprocal-weight criterion in Remark 2
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace Topology
variable {d : ℕ} {κ f : Space d → ℝ} {h : Space d → ℂ}
    {I : Type*} [mI : MeasurableSpace I] {ν : Measure I} {μ : Measure (Space d)}
    {U V : Lp ℂ 2 (ν.prod μ)} {F : I × Space d → ℂ}

open Metric
variable {D : Set (Space d)} {x u : Space d} {g : Space d → ℂ}

def invDensity (h : Space d → ℂ) (u : Space d) := (‖h u‖ ^ 2)⁻¹

def offNull (h g : Space d → ℂ) (u : Space d) := if h u = 0 then 0 else g u

def invTest (h : Space d → ℂ) (l : ℝ) (u : Space d) :=
  (1+‖u‖^2) ^ (-l/2) / ‖h u‖

theorem offNull_meas (hm : Measurable h) (hg : Measurable g) : Measurable (offNull h g) :=
  Measurable.ite (measurableSet_eq_fun hm measurable_const) measurable_const hg

theorem offNull_eq (hm : Measurable h) (g : Space d → ℂ) :
    offNull h g =ᵐ[spectralLaw h] g := by
  rw [spectralLaw,EventuallyEq,ae_withDensity_iff (symbolDensity_meas hm)]
  filter_upwards with u hu
  have hn : h u ≠ 0 := fun he => hu (by simp [symbolDensity,he])
  simp [offNull,hn]

theorem spectral_product_energy (hm : Measurable h) (hg : Measurable g) :
    power2 volume (fun x => g x * h x) = power2 (spectralLaw h) g := by
  rw [power2,power2,spectralLaw,lintegral_withDensity_eq_lintegral_mul _
    (symbolDensity_meas hm) (hg.eNorm.pow_const (2:ℝ))]
  simp only [eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ zero_lt_two.le,Pi.mul_apply,symbolDensity,mul_comm]

theorem spectral_product_mem (hm : Measurable h) (hg : Measurable g)
    (hi : power2 (spectralLaw h) g ≠ ∞) : MemLp (fun x => ‖g x * h x‖) 2 volume :=
  ((power2_finite (hg.mul hm).aestronglyMeasurable).mp
    ((spectral_product_energy hm hg).trans_ne hi)).norm

theorem invTest_square (h : Space d → ℂ) (l : ℝ) (u : Space d) :
    invTest h l u ^ 2 = (1+‖u‖^2)^(-l) * ‖invDensity h u‖ := by
  rw [invTest,invDensity,div_pow,← Real.rpow_mul_natCast (by positivity),
    Real.norm_of_nonneg (by positivity),div_eq_mul_inv]
  norm_num

theorem invTest_mem (hm : Measurable h) {l : ℝ}
    (hr : Integrable (fun x => (1+‖x‖^2)^(-l) * ‖invDensity h x‖)) :
    MemLp (invTest h l) 2 volume := by
  have ht : Measurable (invTest h l) := by unfold invTest; fun_prop
  rw [memLp_two_iff_integrable_sq ht.aestronglyMeasurable]
  simpa only [invTest_square] using hr

theorem reciprocal_factor (h g : Space d → ℂ) (l : ℝ) (u : Space d) :
    (1+‖u‖^2)^(-l/2) * ‖offNull h g u‖ = ‖g u * h u‖ * invTest h l u := by
  rw [norm_mul,invTest]
  by_cases hx : h u = 0
  · simp [offNull,hx]
  rw [offNull,ite_eq_right hx]
  field_simp [norm_ne_zero_iff.mpr hx]

theorem reciprocal_bound (hm : Measurable h) (hg : Measurable g)
    (hi : power2 (spectralLaw h) g ≠ ∞) {l : ℝ}
    (hr : Integrable (fun x => (1+‖x‖^2)^(-l) * ‖invDensity h x‖)) :
    (∫ u, (1+‖u‖^2)^(-l/2) * ‖offNull h g u‖) ≤
      Real.sqrt (∫ u, ‖g u‖^2 ∂spectralLaw h) *
        Real.sqrt (∫ u, (1+‖u‖^2)^(-l) * ‖invDensity h u‖) := by
  have hu := spectral_product_mem hm hg hi
  have hv := invTest_mem hm hr
  have e : (∫ u, ‖g u‖^2 ∂spectralLaw h) = ∫ u, ‖g u * h u‖ ^ 2 := by
    rw [spectralLaw,integral_withDensity_eq_integral_toReal_smul (symbolDensity_meas hm)
      (ae_of_all _ fun x => by rw [density_ennreal]; exact ENNReal.ofReal_lt_top)]
    simp only [density_ennreal,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,norm_mul,mul_pow,
      mul_comm]
  have hp (u) : 0 ≤ invTest h l u := by unfold invTest; positivity
  have h₀ := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all volume fun x => norm_nonneg (g x*h x)) (ae_of_all volume hp)
    (by simpa using hu) (by simpa using hv)
  simp only [Real.rpow_two,invTest_square] at h₀
  simp only [reciprocal_factor,e,Real.sqrt_eq_rpow]
  exact h₀

theorem offNull_tempered (hm : Measurable h) (hg : Measurable g)
    (hi : power2 (spectralLaw h) g ≠ ∞) (hr : tempered (invDensity h)) :
    tempered (offNull h g) := by
  obtain ⟨_,l,hl,hr⟩ := hr
  refine ⟨offNull_meas hm hg,l/2,by positivity,?_⟩
  simp only [← neg_div,reciprocal_factor]
  exact (spectral_product_mem hm hg hi).integrable_mul (invTest_mem hm hr)

end BJ2026
