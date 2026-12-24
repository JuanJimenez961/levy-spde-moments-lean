module

public import BJ2026.ColoredClosure

/-!
# Remark 3. Multiplication in the plus space
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {κ : Space d → ℝ} {S : Kernel ℝ (Space d)} [IsSFiniteKernel S]
    {p q t T : ℝ} {I : Ω → ℝ}

variable {H Z : LevyIntegration.Field d Ω} {C : ℝ≥0∞} {u : ST d → ℝ}

theorem predictable_product (hh : ξ.Predictable H) (hz : ξ.Predictable Z) :
    ξ.Predictable (H * Z) :=
  ⟨hh.measurable.mul hz.measurable,hh.predictable.mul hz.predictable⟩

omit [IsSFiniteKernel S] in
theorem Plus.mul_bounded (h : Plus P S κ H) (hz : Measurable Z) (hc : C ≠ ∞)
    (hb : ∀ z, ‖Z z‖ₑ ≤ C) : Plus P S κ (H*Z) := by
  refine ⟨h.kernel,h.meas.mul hz,?_⟩
  have hf := ENNReal.rpow_ne_top_of_nonneg zero_lt_two.le hc
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hf h.finite) ?_
  rw [← lintegral_const_mul' _ _ hf]
  refine lintegral_mono fun z => ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ zero_lt_two.le]
  refine ENNReal.rpow_le_rpow ?_ zero_lt_two.le
  rw [liftMass,liftMass,← lintegral_const_mul' _ _ hc]
  refine lintegral_mono fun y => ?_
  simp only [liftIntegrand,Pi.mul_apply,eNorm_mul]
  rw [mul_comm ‖H _‖ₑ,← mul_assoc]
  exact mul_le_mul_left (mul_le_mul_left (hb _) _) _

def deterministicMass (S : Kernel ℝ (Space d)) (κ : Space d → ℝ)
    (u : ST d → ℝ) (z : ST d) := ∫⁻ y, ‖u (z.1,y) * κ (z.2-y)‖ₑ ∂S z.1

theorem deterministicMass_meas (S : Kernel ℝ (Space d)) [IsSFiniteKernel S]
    (hk : Measurable κ) (hu : Measurable u) :
    Measurable (deterministicMass S κ u) := by
  have h : Measurable (fun x : ST d × Space d => ‖u (x.1.1,x.2) * κ (x.1.2-x.2)‖ₑ) :=
    ((hu.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hk.comp (measurable_fst.snd.sub measurable_snd))).eNorm
  exact h.lintegral_kernel_prod_right' (κ := S.comap Prod.fst measurable_fst)

theorem deterministic_plus [IsProbabilityMeasure P] (S : Kernel ℝ (Space d))
    [IsSFiniteKernel S] (hk : Measurable κ) (hu : Measurable u) :
    Plus P S κ (deterministic u) ↔
      (∫⁻ z, deterministicMass S κ u z ^ (2:ℝ) ∂base d) ≠ ∞ := by
  have hm : Measurable (deterministic u : LevyIntegration.Field d Ω) := hu.comp measurable_fst
  have he : (∫⁻ z, liftMass S κ (deterministic u) z ^ (2:ℝ) ∂(base d).prod P) =
      ∫⁻ z, deterministicMass S κ u z ^ (2:ℝ) ∂base d := by
    rw [lintegral_prod _ ((liftMass_meas S hk hm).pow_const _).aemeasurable]
    simp only [liftMass,liftIntegrand,deterministic,lintegral_const,measure_univ,mul_one,
      deterministicMass]
  exact ⟨fun h => he.symm.trans_ne h.finite,fun h => ⟨hk,hm,he.trans_ne h⟩⟩

theorem deterministic_product_bound [IsProbabilityMeasure P]
    (S : Kernel ℝ (Space d)) [IsSFiniteKernel S] (hk : Measurable κ)
    (hu : Measurable u) (hz : Measurable Z) (hc : C ≠ ∞)
    (he : Envelope P 2 Z (fun _ => C)) :
    ∀ᵐ z ∂base d, (∫⁻ ω, liftMass S κ (deterministic u * Z) (z,ω) ^ (2:ℝ) ∂P) ≤
      (C * deterministicMass S κ u z) ^ (2:ℝ) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with z h
  let F (w : Ω × Space d) := ‖(u (z.1,w.2) * Z ((z.1,w.2),w.1)) * κ (z.2-w.2)‖ₑ
  have hf : Measurable F := (((hu.comp (measurable_const.prodMk measurable_snd)).mul
    (hz.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst))).mul
    (hk.comp (measurable_const.sub measurable_snd))).eNorm
  refine (minkowski_power (P := P) (μ := S z.1) (show (1:ℝ) ≤ 2 by norm_num) hf).trans ?_
  refine ENNReal.rpow_le_rpow ?_ zero_lt_two.le
  rw [deterministicMass,← lintegral_const_mul' _ _ hc]
  refine lintegral_mono fun y => ?_
  have hy : Measurable (fun ω => Z ((z.1,y),ω)) := hz.comp measurable_prodMk_left
  have e : (∫⁻ ω, F (ω,y)^(2:ℝ) ∂P) ≤ (C * ‖u (z.1,y) * κ (z.2-y)‖ₑ)^(2:ℝ) := by
    have ef (ω) : F (ω,y) = ‖Z ((z.1,y),ω)‖ₑ * ‖u (z.1,y) * κ (z.2-y)‖ₑ := by
      simp only [F,eNorm_mul]
      rw [mul_comm ‖u _‖ₑ, mul_assoc]
    simp only [ef,
      ENNReal.mul_rpow_of_nonneg _ _ zero_lt_two.le]
    rw [lintegral_mul_const _ (hy.eNorm.pow_const _)]
    exact mul_le_mul_left (h y) _
  exact (ENNReal.rpow_le_rpow e (by positivity : (0:ℝ) ≤ 2⁻¹)).trans_eq
    (ENNReal.rpow_rpow_inv zero_lt_two.ne' _)

theorem Plus.mul_deterministic [IsProbabilityMeasure P]
    (h : Plus P S κ (deterministic u)) (hu : Measurable u) (hz : Measurable Z)
    (hc : C ≠ ∞) (he : Envelope P 2 Z (fun _ => C)) :
    Plus P S κ (deterministic u * Z) := by
  have hm := h.meas.mul hz
  refine ⟨h.kernel,hm,?_⟩
  have hf := ENNReal.rpow_ne_top_of_nonneg zero_lt_two.le hc
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hf ((deterministic_plus S h.kernel hu).mp h)) ?_
  rw [lintegral_prod _ ((liftMass_meas S h.kernel hm).pow_const _).aemeasurable,
    ← lintegral_const_mul' _ _ hf]
  simp_rw [← ENNReal.mul_rpow_of_nonneg _ _ zero_lt_two.le]
  exact lintegral_mono_ae (deterministic_product_bound S h.kernel hu hz hc he)

end BJ2026
