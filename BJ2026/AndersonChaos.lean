module

public import BJ2026.ProjectedKernel
public import BJ2026.TwoPoint

/-!
# Theorem 7.3. The Poisson chaos of the Anderson solution
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {n : ℕ} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)} {η l : ℝ} {a : ST d}
    {Z : LevyIntegration.Field d Ω} {e : Equation}

def freeVector (ξ : Noise d P) (η : ℝ) := η • (TimeBox.emptyBox ξ).value

theorem freeVector_ae (ξ : Noise d P) (η : ℝ) :
    ⇑(freeVector ξ η) =ᵐ[P] fun _ => η := by
  let B := TimeBox.emptyBox ξ
  filter_upwards [Lp.coeFn_smul η B.value,B.counts_mem.coeFn_toLp] with ω h₁ h₂
  change (η • B.value : Lp ℝ 2 P) ω = η
  rw [h₁,Pi.smul_apply,TimeBox.value,h₂]
  simp [TimeBox.counts]

theorem freeVector_mem (ξ : Noise d P) (η : ℝ) : freeVector ξ η ∈ scalarSpace ξ :=
  (scalarSpace ξ).smul_mem η ((scalarSystem ξ).total_gen 0 (TimeBox.emptyBox ξ))

theorem freeVector_succ (ξ : Noise d P) (η : ℝ) (n : ℕ) :
    coefficient ξ (n+1) (freeVector ξ η) = 0 := by
  rw [freeVector,map_smul,← multiple_box]
  rw [show coefficient ξ (n+1) (multiple ξ 0 (TimeBox.emptyBox ξ).kernel) = 0 from
    (scalarSystem ξ).coeff_other (Nat.succ_ne_zero n) _,smul_zero]

variable [IsSFiniteKernel G]

theorem zero_kernel (hw : ξ.White) (b : LinearData G κ) (η l : ℝ) (a : ST d) :
    andersonKernel hw b η l 0 a = η • (TimeBox.emptyBox ξ).ordered := by
  let B := TimeBox.emptyBox ξ
  have hs : ⇑B.ordered =ᵐ[tensorMeasure ξ.intensity 0] B.rect.indicator
      (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  apply Lp.ext
  filter_upwards [(orderedFn_mem hw b η l 0 a).coeFn_toLp,Lp.coeFn_smul η B.ordered,hs]
    with x hx hy hz
  have hi : x ∈ B.rect := fun i => Fin.elim0 i
  change (orderedFn_mem hw b η l 0 a).toLp _ x = (η • B.ordered : Tensor ξ.intensity 0) x
  rw [hx,hy,Pi.smul_apply,hz,indicator_of_mem hi]
  simp [pt,orderedFn]

theorem zero_multiple (hw : ξ.White) (b : LinearData G κ) (η l : ℝ) (a : ST d) :
    multiple ξ 0 (sym (andersonKernel hw b η l 0 a)) = freeVector ξ η := by
  rw [multiple_sym,zero_kernel,map_smul,multiple_ordered]
  rfl

theorem freeVector_coeff (hw : ξ.White) (b : LinearData G κ) (η l : ℝ) (a : ST d) :
    coefficient ξ 0 (freeVector ξ η) = sym (andersonKernel hw b η l 0 a) := by
  rw [← zero_multiple hw b η l a]
  exact (scalarSystem ξ).coeff_synth (n := 0) (symmetric_dense (symmetric_sym _))

omit [IsSFiniteKernel G] in
/-- Apply the already established predictable divergence theorem to the mild equation. -/
theorem Step.innovation {Y : LevyIntegration.Field d Ω} (s : Step ξ G κ e Z Y)
    (hw : ξ.White) (hf : PoissonFiltration ξ)
    (hb : e.b = 0) (hl : ∀ r, e.σ r = l*r) (a : ST d)
    (hd : LiftDomain ξ (lag G a) κ (e.σ ∘ Z)) (hm : MemLp (pt Y a) 2 P) :
    ∃ hv : MemLp (nextField G κ l Z a) 2 (P.prod ξ.intensity),
      Skorohod ξ (hv.toLp _) (hm.toLp _ - freeVector ξ e.η) := by
  let _ := ξ.isProbability
  have he : e.σ ∘ Z = l • Z := funext fun z => hl _
  obtain ⟨U,hU,hY⟩ := s.noDrift hb
  have hu := hU a
  rw [he] at hd hu
  have hi := (hw.integral_iff hd.predictable hd.energy).mp hu
  have hv : MemLp (nextField G κ l Z a) 2 (P.prod ξ.intensity) := by
    apply (moment_two_iff (jump_meas_any hd.predictable.measurable).aemeasurable).mp
    rw [jump_moment_any _ _ hd.predictable.measurable]
    exact ENNReal.mul_ne_top hw.finite hd.energy
  have heq : hm.toLp _ - freeVector ξ e.η = hi.memLp_two.toLp _ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (hm.toLp _) (freeVector ξ e.η),hm.coeFn_toLp,
      freeVector_ae ξ e.η,hi.memLp_two.coeFn_toLp,hY a] with ω h₁ h₂ h₃ h₄ h₅
    rw [h₁,Pi.sub_apply,h₂,h₃,h₄,h₅]
    simp
  refine ⟨hv,?_⟩
  rw [heq]
  exact divergenceIto hf hd.predictable.jump hv hi

omit [IsSFiniteKernel G] in
theorem Mild.innovation (s : Mild ξ G κ e Z) (hw : ξ.White) (hf : PoissonFiltration ξ)
    (hb : e.b = 0) (hl : ∀ r, e.σ r = l*r) (a : ST d) (hm : MemLp (pt Z a) 2 P) :
    ∃ hv : MemLp (nextField G κ l Z a) 2 (P.prod ξ.intensity),
      Skorohod ξ (hv.toLp _) (hm.toLp _ - freeVector ξ e.η) :=
  s.equation.innovation hw hf hb hl a (s.noise a) hm

theorem anderson_coefficients (hw : ξ.White) (hf : PoissonFiltration ξ)
    (b : KernelData G κ) (s : Mild ξ G κ e Z) (hu : UniformMoment P 2 Z)
    (hb : e.b = 0) (hl : ∀ r, e.σ r = l*r) (n : ℕ) :
    HasKernel ξ Z n (andersonKernel hw b.toLinearData e.η l n) := by
  induction n with
  | zero =>
    intro a hm
    obtain ⟨hv,H⟩ := s.innovation hw hf hb hl a hm
    have h0 : coefficient ξ 0 (hm.toLp _ - freeVector ξ e.η) = 0 := H.kernels.mean_zero
    rw [map_sub,sub_eq_zero] at h0
    exact h0.trans (freeVector_coeff hw _ _ _ _)
  | succ n ih =>
    intro a hm
    obtain ⟨hv,H⟩ := s.innovation hw hf hb hl a hm
    have hs : coefficient ξ (n+1) (hm.toLp _ - freeVector ξ e.η) =
        sym (fieldCoefficient ξ n (hv.toLp _)) := H.kernels.coefficient n
    rw [map_sub,freeVector_succ,sub_zero,
      marked_coefficient hw b.toLinearData (s.regular hu hw b) ih a hv,sym_partialSym] at hs
    exact hs

/-- Theorem 7.3. The equality of kernels is in the tensor power of the
intensity measure. The expansion converges in L² of the probability measure. -/
theorem andersonChaos (hw : ξ.White) (hf : PoissonFiltration ξ)
    (b : KernelData G κ) (s : Mild ξ G κ e Z) (hu : UniformMoment P 2 Z)
    (hb : e.b = 0) (hl : ∀ r, e.σ r = l*r) (a : ST d) :
    ∃ hm : MemLp (pt Z a) 2 P,
      scalarKernels ξ (hm.toLp _) =
        (fun n => sym (andersonKernel hw b.toLinearData e.η l n a)) ∧
      HasSum (fun n => multiple ξ n (sym (andersonKernel hw b.toLinearData e.η l n a)))
        (hm.toLp _) ∧
      ‖hm.toLp _‖ ^ 2 = ∑' n : ℕ, ‖andersonKernel hw b.toLinearData e.η l n a‖ ^ 2 := by
  have hm := (s.regular hu hw b).bound.mem s.pred.measurable a
  obtain ⟨_,H⟩ := s.innovation hw hf hb hl a hm
  have hs : hm.toLp _ ∈ scalarSpace ξ := by
    simpa only [sub_add_cancel] using (scalarSpace ξ).add_mem H.value (freeVector_mem ξ e.η)
  have he : scalarKernels ξ (hm.toLp _) =
      (fun n => sym (andersonKernel hw b.toLinearData e.η l n a)) :=
    funext fun n => anderson_coefficients hw hf b s hu hb hl n a hm
  refine ⟨hm,he,?_,?_⟩
  · have H' := poisson_expansion hs
    rw [he] at H'
    exact H'
  · rw [poisson_parseval hs,he]
    exact tsum_congr fun n => ordered_factorial (anderson_ordered hw b.toLinearData e.η l n a)

omit [IsSFiniteKernel G] in
/-- The representative for order one, with the time window visible. -/
theorem orderedFn_one (b : LinearData G κ) (η l : ℝ) (a : ST d) (q : MarkTuple d 1) :
    pt (orderedFn G κ η l 1) a q =
      if stamp (q 0) ∈ Ioo 0 a.1 then
        η * l * (q 0).2 * ∫ v, κ (a.2-(q 0).1.2-v) ∂G (a.1-stamp (q 0))
      else 0 := by
  rw [orderedFn_succ,Function.comp_apply,splitLast_apply,nextField_eq,show Fin.last 0 = 0 by rfl]
  by_cases hs : stamp (q 0) ∈ Ioo 0 a.1
  · rw [ite_eq_left hs,lag_in hs]
    simp only [orderedFn,integral_const_mul]
    have hm : Measurable (fun y => κ ((q 0).1.2-y)) := b.meas.comp (measurable_const.sub measurable_id)
    rw [integral_map (show Measurable (fun y => a.2-y) from measurable_const.sub measurable_id).aemeasurable hm.aestronglyMeasurable]
    have he (v : Space d) : κ ((q 0).1.2-(a.2-v)) = κ (a.2-(q 0).1.2-v) := by
      rw [show (q 0).1.2-(a.2-v) = -(a.2-(q 0).1.2-v) by abel,b.even]
    simp_rw [he]
    ring
  · rw [ite_eq_right hs,lag_out hs,integral_zero_measure,mul_zero]

end BJ2026
