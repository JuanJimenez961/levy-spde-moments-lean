module

public import BJ2026.PositiveDistribution
public import BJ2026.RandomFourier

/-!
# Schwartz smoothing and the moments of a positive measure
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open SchwartzMap
open scoped CompactlySupported ContDiff Topology
variable {d : ℕ} {μ : Measure (Space d)} {T : 𝓢(Space d, ℝ) →L[ℝ] ℝ}
  {φ : 𝓢(Space d,ℝ)} {b : Space d → ℝ}

theorem weight_smear_integrable [IsLocallyFiniteMeasure μ] (hb : Continuous b)
    (hk : HasCompactSupport b) (hp : ∀ x, 0 ≤ b x)
    (he : ∀ x, φ x = ∫ y, b (x-y) ∂μ) (n : ℕ) :
    Integrable (fun p : Space d × Space d => wt n p.1 * b (p.1-p.2)) (volume.prod μ) := by
  have hm : Continuous (fun p : Space d × Space d => wt n p.1 * b (p.1-p.2)) :=
    ((wt_continuous n).comp continuous_fst).mul
    (hb.comp (continuous_fst.sub continuous_snd))
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun x => ?_,?_⟩
  · have hu : Integrable (fun y => b (x-y)) μ :=
      (hb.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
        (hk.comp_homeomorph (Homeomorph.subLeft x))
    exact hu.const_mul (wt n x)
  have hφ : Integrable (fun x => wt n x * ‖φ x‖) := by
    simpa only [postcompCLM_apply,Complex.ofRealCLM_apply,Complex.norm_real] using
      (rapid_schwartz (postcompCLM Complex.ofRealCLM φ)).weight n
  refine hφ.congr (ae_of_all _ fun x => ?_)
  have hp' : 0 ≤ φ x := (he x).symm ▸ integral_nonneg (fun _ => hp _)
  dsimp only
  rw [Real.norm_of_nonneg hp',he]
  simp only [norm_mul,Real.norm_of_nonneg (wt_pos n x).le,Real.norm_of_nonneg (hp _),
    integral_const_mul]

theorem rapid_of_smear [IsLocallyFiniteMeasure μ] (hb : Continuous b)
    (hk : HasCompactSupport b) (hp : ∀ x, 0 ≤ b x) (h0 : b 0 ≠ 0)
    (he : ∀ x, φ x = ∫ y, b (x-y) ∂μ) : RapidMeasure μ := by
  refine ⟨measurable_const,fun n => ?_⟩
  simp only [norm_one,mul_one]
  let q (x : Space d) := b x * (wt n x)⁻¹
  have hq : Continuous q := hb.mul ((wt_continuous n).inv₀ fun x => (wt_pos n x).ne')
  have hi : Integrable q := hq.integrable_of_hasCompactSupport hk.mul_right
  have hc : 0 < ∫ x, q x := integral_pos_of_integrable_nonneg_ne_zero hq hi
    (fun x => mul_nonneg (hp x) (inv_nonneg.mpr (wt_pos n x).le))
    (mul_ne_zero h0 (inv_ne_zero (wt_pos n 0).ne'))
  have hf := weight_smear_integrable hb hk hp he n
  refine (hf.integral_prod_right.div_const (∫ x, q x)).mono'
    (wt_continuous n).aestronglyMeasurable ?_
  filter_upwards [hf.prod_left_ae] with y hy
  rw [Real.norm_of_nonneg (wt_pos n y).le]
  refine (le_div_iff₀ hc).mpr ?_
  rw [← integral_sub_right_eq_self q y,← integral_const_mul]
  refine integral_mono ((hi.comp_sub_right y).const_mul _) hy (fun x => ?_)
  have hw : wt n y ≤ wt n x * wt n (x-y) := by
    simpa only [sub_sub_cancel] using wt_sub n x (x-y)
  change wt n y * (b (x-y) * (wt n (x-y))⁻¹) ≤ wt n x * b (x-y)
  rw [← mul_assoc,← div_eq_mul_inv]
  apply (div_le_iff₀ (wt_pos _ _)).mpr
  exact (mul_le_mul_of_nonneg_right hw (hp _)).trans_eq (by ring)

end BJ2026
