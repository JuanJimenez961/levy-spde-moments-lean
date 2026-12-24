module

public import BJ2026.TensorProduct
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# L² sections of a square-integrable field and convergence on almost every section
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace Topology
variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {μ : Measure A} {ν : Measure B} {ρ : Measure C} [SFinite μ] [SFinite ν] [SFinite ρ]
    {X Y : Lp ℝ 2 (μ.prod ν)} {W : Lp ℝ 2 (ρ.prod ν)}

open scoped Classical in
def leftSection (X : Lp ℝ 2 (μ.prod ν)) (z : B) : Lp ℝ 2 μ :=
  if h : MemLp (fun a => X (a,z)) 2 μ then h.toLp _ else 0

theorem section_ae (X : Lp ℝ 2 (μ.prod ν)) :
    ∀ᵐ z ∂ν, ⇑(leftSection X z) =ᵐ[μ] fun a => X (a,z) := by
  filter_upwards [(Lp.memLp X).integrable_sq.prod_left_ae] with z hz
  have hm : Measurable (fun a => X (a,z)) :=
    (Lp.stronglyMeasurable X).measurable.comp (measurable_id.prodMk measurable_const)
  have h := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hz
  rw [leftSection,dite_eq_left h]
  exact h.coeFn_toLp

theorem ae_section {q : A × B → Prop} (h : ∀ᵐ t ∂μ.prod ν, q t) :
    ∀ᵐ z ∂ν, ∀ᵐ a ∂μ, q (a,z) :=
  Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)

theorem section_add (X Y : Lp ℝ 2 (μ.prod ν)) :
    ∀ᵐ z ∂ν, leftSection (X+Y) z = leftSection X z + leftSection Y z := by
  filter_upwards [section_ae X,section_ae Y,section_ae (X+Y),ae_section (Lp.coeFn_add X Y)]
    with z hx hy he ha
  apply Lp.ext
  filter_upwards [hx,hy,he,ha,Lp.coeFn_add (leftSection X z) (leftSection Y z)] with a h₁ h₂ h₃ h₄ h₅
  simp only [h₃,h₄,h₅,Pi.add_apply,h₁,h₂]

theorem section_smul (r : ℝ) (X : Lp ℝ 2 (μ.prod ν)) :
    ∀ᵐ z ∂ν, leftSection (r • X) z = r • leftSection X z := by
  filter_upwards [section_ae X,section_ae (r • X),ae_section (Lp.coeFn_smul r X)] with z hx he ha
  apply Lp.ext
  filter_upwards [hx,he,ha,Lp.coeFn_smul r (leftSection X z)] with a hx he ha hk
  rw [he,ha,hk,Pi.smul_apply,Pi.smul_apply,hx]

theorem section_sub (X Y : Lp ℝ 2 (μ.prod ν)) :
    ∀ᵐ z ∂ν, leftSection (X-Y) z = leftSection X z - leftSection Y z := by
  filter_upwards [section_ae X,section_ae Y,section_ae (X-Y),ae_section (Lp.coeFn_sub X Y)]
    with z hx hy he ha
  apply Lp.ext
  filter_upwards [hx,hy,he,ha,Lp.coeFn_sub (leftSection X z) (leftSection Y z)] with a h₁ h₂ h₃ h₄ h₅
  simp only [h₃,h₄,h₅,Pi.sub_apply,h₁,h₂]

theorem section_zero (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν] :
    ∀ᵐ z ∂ν, leftSection (0 : Lp ℝ 2 (μ.prod ν)) z = 0 := by
  simpa using section_sub (0 : Lp ℝ 2 (μ.prod ν)) 0

theorem section_tensor (f : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) :
    ∀ᵐ z ∂ν, leftSection (tensorPair f g) z = g z • f := by
  filter_upwards [section_ae (tensorPair f g),ae_section (tensorPair_ae f g)] with z he ha
  apply Lp.ext
  filter_upwards [he,ha,Lp.coeFn_smul (g z) f] with a he ha hk
  rw [he,ha,hk,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem section_norm (X : Lp ℝ 2 (μ.prod ν)) :
    (fun z => ‖leftSection X z‖^2) =ᵐ[ν] (fun z => ∫ a, X (a,z)^2 ∂μ) := by
  filter_upwards [section_ae X] with z hz
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae (hz.mono fun _ e => ?_)
  simp [e,sq]

theorem section_distance (X Y : Lp ℝ 2 (μ.prod ν)) :
    eLpNorm (fun z => ‖leftSection X z - leftSection Y z‖^2) 1 ν =
      ENNReal.ofReal (‖X-Y‖^2) := by
  have h := (Lp.memLp (X-Y)).integrable_sq
  have he : (fun z => ‖leftSection X z - leftSection Y z‖^2) =ᵐ[ν]
      (fun z => ‖leftSection (X-Y) z‖^2) := (section_sub X Y).mono (fun z e => congrArg (fun f => ‖f‖^2) e.symm)
  rw [eLpNorm_congr_ae (he.trans (section_norm (X-Y))),
    eLpNorm_one_eq_lintegral_eNorm h.integral_prod_right.1,
    ← ofReal_integral_norm_eq_lintegral_eNorm h.integral_prod_right,
    ← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [RCLike.inner_apply,conj_trivial]
  simp_rw [← sq]
  rw [integral_prod_symm _ h]
  refine congrArg ENNReal.ofReal (integral_congr_ae (ae_of_all _ fun _ => ?_))
  exact Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)

theorem section_subseq {U : ℕ → Lp ℝ 2 (μ.prod ν)}
    (hu : Tendsto U atTop (𝓝 X)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ z ∂ν, Tendsto (fun n => leftSection (U (k n)) z) atTop (𝓝 (leftSection X z)) := by
  let E := fun n z => ‖leftSection (U n) z - leftSection X z‖^2
  have ht : TendstoInMeasure ν E atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_iff_norm_sub_tendsto_zero.mp hu).pow 2)
    rw [show (0:ℝ)^2 = 0 by norm_num,ENNReal.ofReal_zero] at h
    simpa only [E,sub_zero,section_distance,Function.comp_def] using! h
  obtain ⟨k,hk,h⟩ := ht.exists_seq_tendsto_ae
  refine ⟨k,hk,h.mono fun z hz => tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  simpa only [E,Real.sqrt_sq (norm_nonneg _),Pi.zero_apply,Real.sqrt_zero] using! hz.sqrt

end BJ2026
