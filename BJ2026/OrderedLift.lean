module

public import BJ2026.TensorLast
public import BJ2026.Mild

/-!
# The marked spatial lift on a tensor measure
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

theorem jump_meas_any (hy : Measurable Y) : Measurable (Function.uncurry (jump Y)) :=
  (hy.comp (measurable_snd.fst.prodMk measurable_fst)).mul measurable_snd.snd

theorem jump_moment_any (ξ : Noise d P) (Q : Measure A) (hy : Measurable Y) :
    moment (Q.prod ξ.intensity) 2 (Function.uncurry (jump Y)) = ξ.variance * fieldEnergy Y Q := by
  let _ := ξ.sigmaFinite
  have hm : Measurable (fun z : A × ST d => Y (z.2,z.1)) := hy.comp measurable_swap
  rw [moment,lintegral_prod _ ((jump_meas_any hy).eNorm.pow_const _).aemeasurable,fieldEnergy,
    ← lintegral_const_mul _ (hm.eNorm.pow_const (2:ℝ)).lintegral_prod_right']
  refine lintegral_congr fun x => ?_
  have h : Measurable (fun z : Mark d => Y (z.1,x)*z.2) :=
    (hy.comp (measurable_fst.prodMk measurable_const)).mul measurable_snd
  have hm' : Measurable (fun z => Y (z,x)) := hy.comp measurable_prodMk_right
  simp only [Function.uncurry,jump]
  rw [intensity,lintegral_prod _ (h.eNorm.pow_const (2:ℝ)).aemeasurable,
    ← lintegral_const_mul _ (hm'.eNorm.pow_const (2:ℝ))]
  exact lintegral_congr fun z => ξ.mark_energy (Y (z,x))

theorem Plus.jump_mem (hw : ξ.White) (h : Plus Q S κ Y) :
    MemLp (Function.uncurry (jump (lift S κ Y))) 2 (Q.prod ξ.intensity) := by
  have hm := lift_meas S h.kernel h.meas
  apply (moment_two_iff (jump_meas_any hm).aemeasurable).mp
  rw [jump_moment_any ξ Q hm]
  exact ENNReal.mul_ne_top hw.finite ((fieldEnergy_ne_top_iff hm).mpr h.memLp)

omit [SigmaFinite Q] in
theorem BoundedP.scale (h : BoundedP Q 2 Y) (l : ℝ) :
    BoundedP Q 2 (l • Y) := by
  intro T ht
  obtain ⟨C,hC,hb⟩ := h T ht
  refine ⟨‖l‖ₑ*C,ENNReal.mul_ne_top eNorm_ne_top hC,fun a ha => ?_⟩
  exact (eLpNorm_const_smul l (pt Y a) _ Q).le.trans (mul_le_mul_right (hb a ha) _)

variable [IsSFiniteKernel G]

theorem past_mass_bound (b : LinearData G κ) (hy : Measurable Y) (ha : a.1 ≤ T)
    (h : ∀ u : ST d, u.1 ≤ T → pnorm Q 2 (pt Y u) ≤ C) :
    (∫⁻ z, liftMass (lag G a) κ Y z ^ (2:ℝ) ∂(base d).prod Q) ≤
      C ^ (2:ℝ) * kernelMoment G κ 2 T := by
  have he := past_envelope (M := fun _ => C) (a := a) (by norm_num : (0:ℝ) < 2) hy
    (fun u hu => h u (hu.2.le.trans ha))
  have hm : Measurable (WavePLC.strictPast Y a) :=
    hy.indicator ((measurableSet_lt measurable_const measurable_fst.fst).inter
      (measurableSet_lt measurable_fst.fst measurable_const))
  have hz := liftMass_energy (lag G a) b.meas hm measurable_const he
  rw [past_mass,weighted,lintegral_const_mul _ (kPower_meas _ b.meas _)] at hz
  refine hz.trans (mul_le_mul_right ?_ _)
  change totalKernel (lag G a) κ 2 ≤ _
  rw [lag_total _ b.meas b.even (by norm_num)]
  exact lintegral_mono' (during_mono ha) le_rfl

theorem lag_plus_sigma (b : LinearData G κ) (hy : Measurable Y)
    (h : BoundedP Q 2 Y) (a : ST d) : Plus Q (lag G a) κ Y := by
  obtain ⟨C,hC,hb⟩ := h.before a.1
  exact ⟨b.meas,hy,ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC) (b.linear.finite _))
      (past_mass_bound b hy le_rfl hb)⟩

theorem jump_lag_bound (ξ : Noise d P) (b : LinearData G κ) (hy : Measurable Y)
    (ha : a.1 ≤ T) (h : ∀ u : ST d, u.1 ≤ T → pnorm Q 2 (pt Y u) ≤ C) :
    moment (Q.prod ξ.intensity) 2 (Function.uncurry (jump (lift (lag G a) κ Y))) ≤
      ξ.variance * (C ^ (2:ℝ) * kernelMoment G κ 2 T) := by
  rw [jump_moment_any ξ Q (lift_meas _ b.meas hy),fieldEnergy_prod (lift_meas _ b.meas hy)]
  exact mul_le_mul_right ((lintegral_mono fun _ => ENNReal.rpow_le_rpow
    (eNorm_integral_le_lintegral_eNorm _) (by norm_num : (0:ℝ) ≤ 2)).trans
      (past_mass_bound b hy ha h)) _

end BJ2026
