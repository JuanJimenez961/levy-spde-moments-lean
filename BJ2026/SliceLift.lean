module

public import BJ2026.Translations

/-!
# Absolute convergence and spatial duality for a fixed time
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Space d → ℝ} {μ : Measure (Space d)} [SFinite μ] {Z B Y : Space d → Ω → ℝ}
    {g : Space d → ℝ}

def slicePower (μ : Measure (Space d)) (κ : Space d → ℝ) :=
  ∫⁻ w, (∫⁻ y, ‖κ (w-y)‖ₑ ∂μ) ^ (2:ℝ)

def sliceIntegrand (κ : Space d → ℝ) (Z : Space d → Ω → ℝ) (p : Space d × Ω) (y : Space d) :=
  Z y p.2 * κ (p.1-y)

def sliceLift (μ : Measure (Space d)) (κ : Space d → ℝ) (Z : Space d → Ω → ℝ) (p : Space d × Ω) :=
  ∫ y, sliceIntegrand κ Z p y ∂μ

def sliceMass (μ : Measure (Space d)) (κ : Space d → ℝ) (Z : Space d → Ω → ℝ) (p : Space d × Ω) :=
  ∫⁻ y, ‖sliceIntegrand κ Z p y‖ₑ ∂μ

theorem sliceIntegrand_meas (hk : Measurable κ) (hz : Measurable (Function.uncurry Z)) :
    Measurable (Function.uncurry (sliceIntegrand κ Z)) :=
  (hz.comp (measurable_snd.prodMk measurable_fst.snd)).mul
    (hk.comp (measurable_fst.fst.sub measurable_snd))

theorem sliceMass_meas (hk : Measurable κ) (hz : Measurable (Function.uncurry Z)) :
    Measurable (sliceMass μ κ Z) :=
  (sliceIntegrand_meas hk hz).eNorm.lintegral_prod_right'

theorem sliceMass_le (hk : Measurable κ) (hz : Measurable (Function.uncurry Z))
    {C : ℝ≥0∞} (he : ∀ y, moment P 2 (Z y) ≤ C) (w : Space d) :
    (∫⁻ ω, sliceMass μ κ Z (w,ω) ^ (2:ℝ) ∂P) ≤
      C * (∫⁻ y, ‖κ (w-y)‖ₑ ∂μ) ^ (2:ℝ) := by
  let F (p : Ω × Space d) := ‖Z p.2 p.1 * κ (w-p.2)‖ₑ
  have hf : Measurable F := ((hz.comp measurable_swap).mul
    (hk.comp (measurable_const.sub measurable_snd))).eNorm
  have ht : (0:ℝ) < 2 := by norm_num
  apply (minkowski_power (P := P) (μ := μ) (by norm_num : (1:ℝ) ≤ 2) hf).trans
  have hm : Measurable (fun y => ‖κ (w-y)‖ₑ) :=
    (hk.comp (measurable_const.sub measurable_id)).eNorm
  have hu : (C ^ (2:ℝ)⁻¹) ^ (2:ℝ) = C := ENNReal.rpow_inv_rpow ht.ne' _
  have e : C * (∫⁻ y, ‖κ (w-y)‖ₑ ∂μ) ^ (2:ℝ) =
      (∫⁻ y, C ^ (2:ℝ)⁻¹ * ‖κ (w-y)‖ₑ ∂μ) ^ (2:ℝ) := by
    rw [lintegral_const_mul _ hm,ENNReal.mul_rpow_of_nonneg _ _ ht.le,hu]
  rw [e]
  apply ENNReal.rpow_le_rpow _ ht.le
  refine lintegral_mono fun y => ?_
  have hy : Measurable (Z y) := hz.comp measurable_prodMk_left
  simp only [F,eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ ht.le]
  rw [lintegral_mul_const _ (hy.eNorm.pow_const _),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ (2:ℝ)⁻¹),ENNReal.rpow_rpow_inv ht.ne']
  exact mul_le_mul_left (ENNReal.rpow_le_rpow (he y) (by positivity)) _

theorem sliceMass_energy (hk : Measurable κ) (hz : Measurable (Function.uncurry Z))
    {C : ℝ≥0∞} (he : ∀ y, moment P 2 (Z y) ≤ C) :
    (∫⁻ p, sliceMass μ κ Z p ^ (2:ℝ) ∂volume.prod P) ≤ C * slicePower μ κ := by
  have hm : Measurable (fun w => ∫⁻ y, ‖κ (w-y)‖ₑ ∂μ) :=
    (hk.comp (measurable_fst.sub measurable_snd)).eNorm.lintegral_prod_right'
  rw [lintegral_prod _ ((sliceMass_meas hk hz).pow_const _).aemeasurable,slicePower,
    ← lintegral_const_mul _ (hm.pow_const _)]
  exact lintegral_mono (sliceMass_le hk hz he)

structure SlicePlus (P : Measure Ω) (μ : Measure (Space d)) (κ : Space d → ℝ)
    (Z : Space d → Ω → ℝ) : Prop where
  kernel : Measurable κ
  meas : Measurable (Function.uncurry Z)
  finite : (∫⁻ p, sliceMass μ κ Z p ^ (2:ℝ) ∂volume.prod P) ≠ ∞

theorem SlicePlus.of_bound (hk : Measurable κ) (hz : Measurable (Function.uncurry Z))
    {C : ℝ≥0∞} (he : ∀ y, moment P 2 (Z y) ≤ C) (hc : C ≠ ∞)
    (hs : slicePower μ κ ≠ ∞) : SlicePlus P μ κ Z :=
  ⟨hk,hz,ne_top_of_le_ne_top (ENNReal.mul_ne_top hc hs) (sliceMass_energy hk hz he)⟩

omit [IsProbabilityMeasure P] in
theorem SlicePlus.absolute (a : SlicePlus P μ κ Z) :
    ∀ᵐ p ∂volume.prod P, Integrable (sliceIntegrand κ Z p) μ := by
  filter_upwards [ae_lt_top ((sliceMass_meas a.kernel a.meas).pow_const _) a.finite] with p hp
  refine ⟨((sliceIntegrand_meas a.kernel a.meas).comp
    measurable_prodMk_left).aestronglyMeasurable,(hasFiniteIntegral_def _ _).mpr ?_⟩
  change sliceMass μ κ Z p < ∞
  exact lt_top_iff_ne_top.mpr fun e =>
    hp.ne (by rw [e,ENNReal.top_rpow_of_pos (by norm_num : (0:ℝ) < 2)])

omit [IsProbabilityMeasure P] in
theorem SlicePlus.sq (a : SlicePlus P μ κ Z) : MemLp (sliceLift μ κ Z) 2 (volume.prod P) := by
  have hm : Measurable (sliceLift μ κ Z) :=
    (sliceIntegrand_meas a.kernel a.meas).stronglyMeasurable.integral_prod_right'.measurable
  apply (moment_two_iff hm.aemeasurable).mp
  exact ne_top_of_le_ne_top a.finite (lintegral_mono fun p =>
    ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) (by norm_num : (0:ℝ) ≤ 2))

def SlicePlus.vec (a : SlicePlus P μ κ Z) := a.sq.toLp _

theorem SlicePlus.dual (a : SlicePlus P μ κ Z) (hm : Measurable (Function.uncurry Y))
    (hy : MemLp (Function.uncurry Y) 2 (volume.prod P)) :
    ⟪a.vec,hy.toLp _⟫ = ∫ y, sliceDual P κ Z Y y ∂μ := by
  let F (p : Space d × Ω) (y : Space d) := sliceIntegrand κ Z p y * Y p.1 p.2
  have hF : Measurable (Function.uncurry F) :=
    (sliceIntegrand_meas a.kernel a.meas).mul (hm.comp measurable_fst)
  have hi : Integrable (Function.uncurry F) ((volume.prod P).prod μ) := by
    refine ⟨hF.aestronglyMeasurable,(hasFiniteIntegral_def _ _).mpr ?_⟩
    have he := (moment_two_iff hm.aemeasurable).mpr hy
    have ht := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.prod P) Real.HolderConjugate.two_two
      (sliceMass_meas (μ := μ) a.kernel a.meas).aemeasurable hm.eNorm.aemeasurable
    rw [lintegral_prod _ hF.eNorm.aemeasurable]
    refine lt_of_eq_of_lt ?_ (ht.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) a.finite)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) he)))
    refine lintegral_congr fun p => ?_
    have hmp : Measurable (sliceIntegrand κ Z p) :=
      (sliceIntegrand_meas a.kernel a.meas).comp measurable_prodMk_left
    simp only [Function.uncurry_apply_pair,F,eNorm_mul,Pi.mul_apply]
    rw [lintegral_mul_const _ hmp.eNorm]
    rfl
  rw [vec,inner_toLp]
  refine Eq.trans ?_ (integral_integral_swap hi)
  simp only [sliceLift,integral_mul_const]
  rfl

end BJ2026
