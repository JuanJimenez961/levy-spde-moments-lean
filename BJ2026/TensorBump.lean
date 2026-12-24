module

public import BJ2026.TensorTemperate
public import BJ2026.DoubleBump

/-!
# Rectangular approximate identities with shrinking support
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap Metric
open scoped Real ComplexConjugate RealInnerProductSpace Topology
variable {d : ℕ} {k f : Fin d → Space 1 → ℝ} {h g : Fin d → Space 1 → ℂ}
  {K F G H : Space d → ℂ} {u : ℕ → 𝓢(Space 1,ℂ)}

def tensorBump (d : ℕ) (u : ℕ → 𝓢(Space 1,ℂ)) (n : ℕ) :=
  tensorTest fun _ : Fin d => u n

def tensorBumpFT (d : ℕ) (u : ℕ → 𝓢(Space 1,ℂ)) (n : ℕ) :=
  tensorFT fun _ : Fin d => u n

theorem DoubleBump.tensor_mass (hu : DoubleBump u) (d n : ℕ) :
    (∫ x, tensorBump d u n x) = 1 := by
  rw [tensorBump,tensorTest,tensorFn_integral]
  simp only [← positive_integral (hu.axis n),hu.mass,Complex.ofReal_one,Finset.prod_const_one]

theorem DoubleBump.tensor_norm (hu : DoubleBump u) (d n : ℕ) :
    (∫ x, ‖tensorBump d u n x‖) = 1 := by
  simp only [tensorBump,tensorTest,tensorFn,norm_prod]
  rw [show (fun x : Space d => ∏ i, ‖u n (axisPoint i x)‖) =
    tensorFn (fun _ : Fin d => fun y => ‖u n y‖) from rfl,tensorFn_integral]
  simp only [hu.mass,Finset.prod_const_one]

theorem DoubleBump.tensor_limit (hu : DoubleBump u) (x : Space d) :
    Tendsto (fun n => tensorBumpFT d u n x) atTop (𝓝 1) := by
  have h (y : Space 1) : Tendsto (fun n => 𝓕 (u n) y) atTop (𝓝 1) := by
    simpa only [fourierInv_coe,Real.fourierInv_eq_fourier_neg,neg_neg,fourier_coe] using hu.limit (-y)
  simpa only [Finset.prod_const_one,tensorBumpFT,tensorFT,tensorFn] using
    tendsto_finsetProd (Finset.univ : Finset (Fin d)) (fun i _ => h (axisPoint i x))

theorem DoubleBump.tensor_bound (hu : DoubleBump u) (n : ℕ) (x : Space d) :
    ‖tensorBumpFT d u n x‖ ≤ 1 := by
  rw [tensorBumpFT,tensorFT,tensorFn,norm_prod]
  apply Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
  intro i _
  rw [fourier_coe,← massFT_volume]
  exact (massFT_norm_le _ _ _).trans_eq (hu.mass n)

theorem DoubleBump.tensor_support (hu : DoubleBump u) {D : Set (Space d)}
    (hD : D ∈ 𝓝 (0:Space d)) :
    ∀ᶠ n in atTop, Function.support (tensorBump d u n) ⊆ D := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hD
  let r := Real.sqrt (ε^2/((d:ℝ)+1))
  have hr : 0 < r := by unfold r; positivity
  filter_upwards [hu.support _ (ball_mem_nhds (0:Space 1) hr)] with n hn x hx
  refine he (mem_ball_zero_iff.mpr ((sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_))
  rw [EuclideanSpace.norm_sq_eq]
  have hh (i : Fin d) : ‖x i‖ ≤ r := by
    have h : u n (axisPoint i x) ≠ 0 := by
      intro e
      exact hx (Finset.prod_eq_zero (Finset.mem_univ i) e)
    have hc := mem_ball_zero_iff.mp (hn h)
    rw [axisPoint,LinearIsometryEquiv.norm_map] at hc
    exact hc.le
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hh i) 2)).trans_lt ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    show r^2 = ε^2/((d:ℝ)+1) by unfold r; rw [Real.sq_sqrt (by positivity)]]
  field_simp
  nlinarith

theorem DoubleBump.tensor_pairing (hu : DoubleBump u) (hm : Measurable H)
    (hc : ContinuousAt H 0) :
    Tendsto (fun n => ∫ x, tensorBump d u n x * H x) atTop (𝓝 (H 0)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : {x | dist (H x) (H 0) < ε/2} ∈ 𝓝 (0:Space d) :=
    (Metric.continuousAt_iff'.mp hc (ε/2) (half_pos hε))
  filter_upwards [hu.tensor_support hp] with n hn
  let b := tensorBump d u n
  have hi : Integrable b := tensorTest_integrable _
  have h (x : Space d) : ‖b x * (H x - H 0)‖ ≤ ‖b x‖ * (ε/2) := by
    by_cases hx : b x = 0
    · simp [hx]
    rw [norm_mul,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (le_of_lt (hn hx)) (norm_nonneg _)
  have h' : Integrable (fun x => b x * (H x - H 0)) :=
    (hi.norm.mul_const _).mono' ((tensorTest_meas _).mul
      (hm.sub measurable_const)).aestronglyMeasurable (ae_of_all _ h)
  have hi' : Integrable (fun x => b x * H x) := by
    refine (h'.add (hi.mul_const (H 0))).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply,mul_sub,sub_add_cancel]
  have hle := norm_integral_le_of_norm_le (hi.norm.mul_const _) (ae_of_all _ h)
  simp only [mul_sub,integral_sub hi' (hi.mul_const _),integral_mul_const,b,hu.tensor_mass,
    hu.tensor_norm,one_mul] at hle
  rw [dist_eq_norm]
  exact hle.trans_lt (half_lt_self hε)

end BJ2026
