module

public import BJ2026.Cube

/-!
# Poisson void events and their multiple integrals

On the event that a set is empty, every compensated count of a
subset is the negative of its intensity. This determines the inner
products needed for completeness, including the order-zero term.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {n : ℕ} {t : ℝ≥0}

theorem indicator_tensor_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : Set α} (hm : MeasurableSet A) (hf : μ A ≠ ∞) :
    ‖indicatorConstLp 2 hm hf (1:ℝ)‖^2 = (μ A).toReal := by
  rw [← real_inner_self_eq_norm_sq,inner_indicator_pair,inter_self]

namespace MarkCell
variable (D : MarkCell ξ)

def emptyEvent := {ω | ξ.N ω D.region = 0}
def rate := (ξ.intensity D.region).toReal
def probZero := Real.exp (-D.rate)

theorem empty_meas : MeasurableSet D.emptyEvent :=
  measurableSet_eq_fun ((Measure.measurable_coe D.meas).comp ξ.measurable) measurable_const

theorem empty_finite : P D.emptyEvent ≠ ∞ := by
  let _ := ξ.isProbability
  exact measure_ne_top _ _

def voidVector := indicatorConstLp 2 D.empty_meas D.empty_finite (1:ℝ)

theorem empty_probability : (P D.emptyEvent).toReal = D.probZero := by
  let _ := ξ.isProbability
  have h := ξ.count_law 0 MeasurableSet.univ D.meas D.positive D.finite 0
  simp only [Nat.cast_zero,univ_inter,measure_univ,one_mul,poissonMeasure_singleton,pow_zero,
    Nat.factorial_zero,Nat.cast_one,div_one,mul_one,ENNReal.coe_toNNReal_eq_toReal] at h
  rw [emptyEvent,h,ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rfl

theorem void_norm : ‖D.voidVector‖^2 = D.probZero :=
  (indicator_tensor_norm D.empty_meas D.empty_finite).trans D.empty_probability

theorem power_norm (n) : ‖D.powerKernel n‖^2 = D.rate^n := by
  rw [powerKernel,indicator_tensor_norm,D.cube_mass,ENNReal.toReal_pow,rate]

theorem counts_on_empty (A : TimeBox ξ n) {ω : Ω} (hω : ω ∈ D.emptyEvent) :
    (D.cutBox A).counts ω =
    (-1:ℝ)^n * (tensorMeasure ξ.intensity n (D.cutBox A).rect).toReal := by
  have hN (i) : ξ.N ω ((D.cutBox A).cell i).region = 0 :=
    measure_mono_null (D.cut_subset A i) hω
  simp only [TimeBox.counts,count,centeredCount,hN,ENNReal.toReal_zero,zero_sub,
    TimeBox.rect,tensorMeasure,Measure.pi_pi,ENNReal.toReal_prod,Finset.prod_neg,
    Finset.card_univ,Fintype.card_fin]

theorem void_box (A : TimeBox ξ n) :
    ⟪(D.cutBox A).value,D.voidVector⟫ =
      D.probZero * (-1:ℝ)^n * ⟪(D.cutBox A).kernel,D.powerKernel n⟫ := by
  have hsub : (D.cutBox A).rect ⊆ D.cube n :=
    fun x hx i hi => D.cut_subset A i (hx i hi)
  have hk : ⟪(D.cutBox A).kernel,D.powerKernel n⟫ =
      (tensorMeasure ξ.intensity n (D.cutBox A).rect).toReal := by
    rw [TimeBox.kernel,real_inner_comm,inner_sym (power_symmetric D n),real_inner_comm,
      TimeBox.ordered,powerKernel,inner_indicator_pair,inter_eq_self_of_subset_left hsub]
  rw [hk,real_inner_comm,voidVector,L2.inner_indicatorConstLp_one,TimeBox.value,
    integral_congr_ae (ae_restrict_of_ae (D.cutBox A).counts_mem.coeFn_toLp)]
  refine (setIntegral_congr_fun D.empty_meas (fun _ h => D.counts_on_empty A h)).trans ?_
  rw [setIntegral_const,smul_eq_mul,measureReal_def,D.empty_probability,mul_assoc]

theorem void_multiple {f : Tensor ξ.intensity n}
    (hf : f ∈ closedSpan (fun A : TimeBox ξ n => (D.cutBox A).kernel)) :
    ⟪multiple ξ n f,D.voidVector⟫ = D.probZero * (-1:ℝ)^n * ⟪f,D.powerKernel n⟫ := by
  apply closedSpan_induction (p := fun g => ⟪multiple ξ n g,D.voidVector⟫ =
    D.probZero * (-1:ℝ)^n * ⟪g,D.powerKernel n⟫) _ _ _ _ _ hf
  · intro i; rw [multiple_box]; exact D.void_box i
  · simp
  · intro a b ha hb; rw [map_add,inner_add_left,inner_add_left,ha,hb,mul_add]
  · intro r a ha; rw [map_smul,real_inner_smul_left,real_inner_smul_left,ha]; ring
  · exact isClosed_eq ((multiple ξ n).continuous.inner continuous_const)
      (continuous_const.mul (continuous_id.inner continuous_const))

def voidTerm (n : ℕ) :=
  (D.probZero * (-1:ℝ)^n / factorialWeight n) • multiple ξ n (D.powerKernel n)

theorem voidTerm_pair (n : ℕ) :
    ⟪D.voidTerm n,D.voidVector⟫ = D.probZero^2 * (D.rate^n / factorialWeight n) := by
  rw [voidTerm,real_inner_smul_left,D.void_multiple (D.power_mem n),real_inner_self_eq_norm_sq,
    D.power_norm]
  have h : ((-1:ℝ)^n)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  field_simp
  grind

theorem voidTerm_norm (n : ℕ) :
    ‖D.voidTerm n‖^2 = D.probZero^2 * (D.rate^n / factorialWeight n) := by
  have h : ((-1:ℝ)^n)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  rw [← real_inner_self_eq_norm_sq,voidTerm,real_inner_smul_left,real_inner_smul_right,
    multiple_isometry (D.power_symmetric n) (D.power_symmetric n),real_inner_self_eq_norm_sq,
    D.power_norm]
  have hn := (factorialWeight_pos n).ne'
  field_simp
  grind

end MarkCell

end BJ2026
