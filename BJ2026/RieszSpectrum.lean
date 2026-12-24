module

public import BJ2026.RieszMixture

/-!
# Example 4. Transform of the Riesz potential, including the normalization
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ} {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
    {μ τ : Measure (Space d)} {x y r ζ : Space d}
open scoped Real
variable {a b p q t s : ℝ}
variable {c u r₀ β : ℝ} {F : ℝ → ℝ≥0∞} {C : ℝ≥0∞}

open Metric

theorem tempered_cut (hm : Measurable κ) (hi : IntegrableOn κ (ball 0 1))
    (hb : ∀ x, 1 ≤ ‖x‖ → ‖κ x‖ ≤ a) : tempered κ := by
  let r := (d:ℝ)+1
  let w (x : Space d) := (1+‖x‖^2)^(-r/2)
  have hw : Integrable w := by
    apply integrable_rpow_neg_one_add_norm_sq
    simp [Space,r]
  have hwm : Measurable w := by unfold w; fun_prop
  have hpos (x) : 0 ≤ w x := by unfold w; positivity
  refine ⟨hm,r/2,by unfold r; positivity,?_⟩
  rw [← neg_div,← integrableOn_univ,← union_compl_self (ball (0 : Space d) 1),
    integrableOn_union]
  have h' : Measurable (fun x => w x * ‖κ x‖) := hwm.mul hm.norm
  constructor
  · refine hi.norm.mono' h'.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hpos _) (norm_nonneg _))]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _))
        (by unfold r; linarith [Nat.cast_nonneg (α := ℝ) d]))
  · refine ((hw.mul_const a).integrableOn).mono' h'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (hpos _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hb x (by simpa using hx)) (hpos _)

theorem tempered_radial (hd : 0 < d) (ha : -(d:ℝ) < a) (ha' : a ≤ 0) (b : ℝ) :
    tempered (fun x : Space d => b * ‖x‖ ^ a) := by
  refine tempered_cut (a := ‖b‖) (measurable_const.mul (measurable_id.norm.pow_const a))
    (((radial_integrable_iff hd zero_lt_one).mpr ha).const_mul b) (fun x hx => ?_)
  rw [norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos hx ha')

def rieszFactor (a u : ℝ) := u^(-a)

def rieszH (d : ℕ) (a : ℝ) (x : Space d) := (rieszFactor a (angular x) : ℂ)

theorem angular_nonneg (x : Space d) : 0 ≤ angular x := by unfold angular; positivity

theorem angular_pos (hx : x ≠ 0) : 0 < angular x := by
  have := norm_pos_iff.mpr hx
  unfold angular
  positivity

theorem rieszH_tempered (ha : 0 < a) (hd : a < d) :
    tempered (fun x : Space d => rieszFactor a (angular x)) := by
  have hd' : 0 < d := by exact_mod_cast ha.trans hd
  simp only [rieszFactor,angular,Real.mul_rpow (by positivity : 0 ≤ 2*π) (norm_nonneg _)]
  exact tempered_radial hd' (by linarith) (by linarith) _

theorem rieszH_sq (a : ℝ) (x : Space d) :
    ‖rieszH d (a/2) x‖^2 = rieszFactor a (angular x) := by
  rw [rieszH,Complex.norm_real,rieszFactor,Real.norm_of_nonneg
    (Real.rpow_nonneg (angular_nonneg _) _),← Real.rpow_two,← Real.rpow_mul
    (angular_nonneg _),rieszFactor]
  congr 1
  ring

theorem riesz_spectral (ha : 0 < a) (hd : a < d) :
    SpectralPair (riesz d a) (rieszH d a) := by
  have hd' : 0 < d := by exact_mod_cast ha.trans hd
  let _ : NeZero d := ⟨hd'.ne'⟩
  have ha' : 0 < a/2 := by positivity
  have hf : ∀ᵐ t ∂dt, gammaWeight (a/2) 0 t ≠ ∞ :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ ht => gammaWeight_finite ha' _ ht
  refine heatMix_symbol (gammaWeight_meas _ _) hf
    (tempered_radial hd' (a := a-d) (by linarith) (by linarith) (rieszScale d a))
    (riesz_nonneg ha hd) ?_ (rieszH_tempered ha hd)
    (fun x => Real.rpow_nonneg (angular_nonneg _) _) ?_
  · filter_upwards [show ∀ᵐ x : Space d, x ≠ 0 from ae_iff.mpr (by simp)] with x hx
    exact riesz_mixture ha hd hx
  · filter_upwards [show ∀ᵐ x : Space d, x ≠ 0 from ae_iff.mpr (by simp)] with x hx
    have hm := angular_pos hx
    rw [laplace_gammaWeight ha' (by positivity),zero_add,timePower,
      ENNReal.ofReal_rpow_of_pos (by positivity),← Real.rpow_two,
      ← Real.rpow_mul hm.le,show (2:ℝ)*-(a/2) = -a by ring,
      rieszFactor,Real.eNorm_of_nonneg (Real.rpow_nonneg hm.le _)]

theorem riesz_A1 (ha : 0 < a) (hd : a < d) :
    A1 (riesz d (a/2)) (rieszH d (a/2)) (riesz d a) := by
  refine ⟨riesz_spectral (by positivity) (by linarith),?_,?_,riesz_nonneg ha hd⟩
  · simp_rw [rieszH_sq]
    exact rieszH_tempered ha hd
  · simp_rw [rieszH_sq]
    exact riesz_spectral ha hd

end BJ2026
