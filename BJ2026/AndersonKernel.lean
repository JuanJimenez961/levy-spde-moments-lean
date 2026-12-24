module

public import BJ2026.OrderedLift

/-!
# The ordered kernels in Theorem 7.3 by successive spatial integrations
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

variable {A : Type*} [MeasurableSpace A] {Q : Measure A} [SigmaFinite Q]
    {Y : LevyIntegration.Field d A} {S : Kernel ℝ (Space d)} [IsSFiniteKernel S]
    {T : ℝ} {C : ℝ≥0∞}

abbrev MarkTuple (d n : ℕ) := Fin n → Mark d

def nextField (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) (l : ℝ)
    (Y : LevyIntegration.Field d A) (a : ST d) :=
  Function.uncurry (jump (lift (lag G a) κ (l • Y)))

/-- The last mark has the largest time. Each step contributes one λ,
one jump size and one spatial integration against the reflected kernel. -/
def orderedFn (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) (η l : ℝ) :
    (n : ℕ) → LevyIntegration.Field d (MarkTuple d n)
  | 0 => fun _ => η
  | n+1 => fun z => nextField G κ l (orderedFn G κ η l n) z.1 (splitLast (Mark d) n z.2)

theorem orderedFn_succ (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) (η l : ℝ)
    (n : ℕ) (a : ST d) :
    pt (orderedFn G κ η l (n+1)) a =
      nextField G κ l (orderedFn G κ η l n) a ∘ splitLast (Mark d) n := by
  funext x
  rw [pt,orderedFn]
  rfl

omit [MeasurableSpace A] in
theorem nextField_eq (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) (l : ℝ)
    (Y : LevyIntegration.Field d A) (a : ST d) (x : A) (z : Mark d) :
    nextField G κ l Y a (x,z) = l * z.2 *
      ∫ y, Y ((stamp z,y),x) * κ (z.1.2-y) ∂lag G a (stamp z) := by
  change (∫ y, l * Y ((stamp z,y),x) * κ (z.1.2-y) ∂lag G a (stamp z)) * z.2 = _
  simp_rw [mul_assoc l,integral_const_mul]
  ring

variable [IsSFiniteKernel G]

theorem nextField_joint (hk : Measurable κ) (hy : Measurable Y) (l : ℝ) :
    Measurable (Function.uncurry (nextField G κ l Y)) := by
  let I := ST d × A × Mark d
  let s (z : I) := z.2.2.1.1
  let t (z : I) := z.1.1
  let x (z : I) := z.1.2
  have hs : Measurable s := measurable_snd.snd.fst.fst
  have ht : Measurable t := measurable_fst.fst
  have hx : Measurable x := measurable_fst.snd
  let F (z : I) (u : Space d) := Y ((s z,u),z.2.1) * κ (z.2.2.1.2-u)
  have hm : Measurable (Function.uncurry F) :=
    (hy.comp (((hs.comp measurable_fst).prodMk measurable_snd).prodMk
      measurable_fst.snd.fst)).mul (hk.comp (measurable_fst.snd.snd.fst.snd.sub measurable_snd))
  have h : Measurable (fun z : I × Space d => F z.1 (x z.1-z.2)) :=
    hm.comp (measurable_fst.prodMk ((hx.comp measurable_fst).sub measurable_snd))
  have hi : Measurable (fun z : I => ∫ v, F z (x z-v) ∂G (t z-s z)) :=
    (h.stronglyMeasurable.integral_kernel_prod_right'
      (κ := G.comap (fun z => t z-s z) (ht.sub hs))).measurable
  have he : Function.uncurry (nextField G κ l Y) = fun z : I => l * z.2.2.2 *
      (if 0 < s z ∧ s z < t z then ∫ v, F z (x z-v) ∂G (t z-s z) else 0) := by
    funext z
    rw [Function.uncurry,nextField_eq]
    by_cases h' : 0 < s z ∧ s z < t z
    · rw [ite_eq_left h',lag_in (s := stamp z.2.2) (a := z.1) h']
      exact congrArg (l * z.2.2.2 * ·) (integral_map
        (show Measurable (x z-·) from measurable_const.sub measurable_id).aemeasurable
        (show Measurable (F z) from hm.comp measurable_prodMk_left).aestronglyMeasurable)
    · rw [ite_eq_right h',lag_out (s := stamp z.2.2) (a := z.1) h',integral_zero_measure]
  rw [he]
  exact (measurable_const.mul measurable_snd.snd.snd).mul (Measurable.ite
    ((measurableSet_lt measurable_const hs).inter (measurableSet_lt hs ht)) hi measurable_const)

theorem orderedFn_meas (G : Kernel ℝ (Space d)) [IsSFiniteKernel G]
    (hk : Measurable κ) (η l : ℝ) (n : ℕ) : Measurable (orderedFn G κ η l n) := by
  induction n with
  | zero => rw [orderedFn]; exact measurable_const
  | succ n ih =>
    rw [orderedFn]
    have hh : Measurable (fun z : ST d × MarkTuple d (n+1) => (z.1,splitLast (Mark d) n z.2)) :=
      measurable_fst.prodMk ((splitLast (Mark d) n).measurable.comp measurable_snd)
    simpa only [Function.comp_def,Function.uncurry] using (nextField_joint (G := G) hk ih l).comp hh

omit [IsSFiniteKernel G] in
theorem orderedFn_support {q : MarkTuple d n}
    (h : pt (orderedFn G κ η l n) a q ≠ 0) :
    StrictMono (stamp ∘ q) ∧ ∀ i, stamp (q i) ∈ Ioo 0 a.1 := by
  induction n generalizing a with
  | zero => exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    rw [orderedFn_succ,Function.comp_apply,splitLast_apply,nextField_eq] at h
    let z := q (Fin.last n)
    have hz : stamp z ∈ Ioo 0 a.1 := by
      by_contra h'
      apply h
      simp only [lag_out (a := a) (s := stamp (q (Fin.last n))) h',integral_zero_measure,mul_zero]
    have hy : ∃ y, pt (orderedFn G κ η l n) (stamp z,y) (q ∘ Fin.castSucc) ≠ 0 := by
      by_contra! hh
      apply h
      dsimp only [pt,z] at hh
      simp only [hh,zero_mul,integral_zero,mul_zero]
    obtain ⟨y,hy⟩ := hy
    obtain ⟨ho,ht⟩ := ih hy
    constructor
    · intro i j hij
      cases i using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
      | cast i =>
        cases j using Fin.lastCases with
        | last => exact (ht i).2
        | cast j => exact ho (Fin.castSucc_lt_castSucc_iff.mp hij)
    · intro i
      cases i using Fin.lastCases with
      | last => exact hz
      | cast i => exact ⟨(ht i).1,(ht i).2.trans hz.2⟩

theorem nextField_mem (hw : ξ.White) (b : LinearData G κ) (hy : Measurable Y)
    (h : BoundedP Q 2 Y) (l : ℝ) (a : ST d) :
    MemLp (nextField G κ l Y a) 2 (Q.prod ξ.intensity) :=
  Plus.jump_mem hw (lag_plus_sigma b (measurable_const.smul hy) (h.scale l) a)

theorem orderedFn_bound (hw : ξ.White) (b : LinearData G κ) (η l : ℝ) (n : ℕ) :
    BoundedP (tensorMeasure ξ.intensity n) 2 (orderedFn G κ η l n) := by
  induction n with
  | zero =>
    let _ : IsProbabilityMeasure (tensorMeasure ξ.intensity 0) := ⟨Measure.pi_empty_univ _⟩
    rw [orderedFn]
    exact fun _ _ => ⟨‖η‖ₑ,eNorm_ne_top,fun _ _ => (pnorm_const (by norm_num) η).le⟩
  | succ n ih =>
    intro T ht
    obtain ⟨C,hC,h⟩ := ih.scale l T ht
    let D := ξ.variance * (C^(2:ℝ) * kernelMoment G κ 2 T)
    have hd : D ≠ ∞ := ENNReal.mul_ne_top hw.finite (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC) (b.linear.finite _))
    refine ⟨D^((2:ℝ)⁻¹),ENNReal.rpow_ne_top_of_nonneg (by positivity) hd,fun a ha => ?_⟩
    rw [pnorm_le (by norm_num : (0:ℝ) < 2)
      (pt_meas (orderedFn_meas G b.meas η l _) a).aemeasurable,
      ENNReal.rpow_inv_rpow (by norm_num : (2:ℝ) ≠ 0),orderedFn_succ]
    have hm : Measurable (l • orderedFn G κ η l n) :=
      measurable_const.smul (orderedFn_meas G b.meas η l _)
    refine le_trans ?_ (jump_lag_bound ξ b hm ha h)
    exact ((splitLast_mp ξ.intensity n).lintegral_comp_emb
      (splitLast _ _).measurableEmbedding
      (fun z => ‖nextField G κ l (orderedFn G κ η l n) a z‖ₑ ^ (2:ℝ))).le

theorem orderedFn_mem (hw : ξ.White) (b : LinearData G κ) (η l : ℝ) (n : ℕ) (a : ST d) :
    MemLp (pt (orderedFn G κ η l n) a) 2 (tensorMeasure ξ.intensity n) :=
  (orderedFn_bound hw b η l n).mem (orderedFn_meas G b.meas η l n) a

def andersonKernel (hw : ξ.White) (b : LinearData G κ) (η l : ℝ) (n : ℕ) (a : ST d) :=
  (orderedFn_mem hw b η l n a).toLp _

theorem anderson_ordered (hw : ξ.White) (b : LinearData G κ) (η l : ℝ) (n : ℕ) (a : ST d) :
    OrderedSupport stamp (andersonKernel hw b η l n a) := by
  filter_upwards [(orderedFn_mem hw b η l n a).coeFn_toLp] with q hq
  intro h
  exact (orderedFn_support (hq.symm.trans_ne h)).1

end BJ2026
