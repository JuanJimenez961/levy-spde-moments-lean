module

public import BJ2026.WeightTest
public import BJ2026.Isometry

/-!
# Dual tests for completion of the colored integral

We use the image in white L² as a concrete realization of the seminorm
quotient. Absolute integrability is proved before pulling back a dual test.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {Z H : LevyIntegration.Field d Ω} {κ : Space d → ℝ}
    {S : Kernel ℝ (Space d)} [IsSFiniteKernel S]

abbrev WhiteL2 (d : ℕ) (P : Measure Ω) := Lp ℝ 2 ((base d).prod P)

structure Plus (P : Measure Ω) (S : Kernel ℝ (Space d)) (κ : Space d → ℝ)
    (H : LevyIntegration.Field d Ω) : Prop where
  kernel : Measurable κ
  meas : Measurable H
  finite : (∫⁻ z, liftMass S κ H z ^ (2:ℝ) ∂(base d).prod P) ≠ ∞

theorem Plus.ofEnergy [SFinite P] (hk : Measurable κ) (hm : Measurable H)
    (he : plusEnergy P S κ H ≠ ∞) : Plus P S κ H :=
  ⟨hk,hm,by rwa [← plusEnergy_eq S hk hm]⟩

theorem lift_meas (S : Kernel ℝ (Space d)) [IsSFiniteKernel S]
    (hk : Measurable κ) (hz : Measurable Z) : Measurable (lift S κ Z) :=
  ((liftIntegrand_meas hk hz).stronglyMeasurable.integral_kernel_prod_right'
    (κ := S.comap (fun z : ST d × Ω => z.1.1) measurable_fst.fst)).measurable

theorem Plus.dom (a : Plus P S κ H) (hp : ξ.Predictable H) : LiftDomain ξ S κ H := by
  let _ := ξ.isProbability
  exact (liftDomain_of_plus a.kernel hp (by rw [plusEnergy_eq S a.kernel hp.measurable]
                                            exact a.finite)).1

theorem Plus.memLp (a : Plus P S κ H) : MemLp (lift S κ H) 2 ((base d).prod P) := by
  apply (power2_finite (lift_meas S a.kernel a.meas).aestronglyMeasurable).mp
  exact ne_top_of_le_ne_top a.finite (lintegral_mono fun z =>
    ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) (by norm_num : (0:ℝ) ≤ 2))

def Plus.vec (a : Plus P S κ H) : WhiteL2 d P := a.memLp.toLp _

theorem Plus.inner (a : Plus P S κ H) (Y : WhiteL2 d P) :
    ⟪a.vec,Y⟫ = ∫ z, lift S κ H z * Y z ∂(base d).prod P := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [a.memLp.coeFn_toLp] with z hz
  simp [Plus.vec,hz,mul_comm]

theorem Plus.dual (a : Plus P S κ H) (Y : WhiteL2 d P) :
    (∫⁻ z, liftMass S κ H z * ‖Y z‖ₑ ∂(base d).prod P) ≠ ∞ := by
  have hy := (Lp.stronglyMeasurable Y).measurable
  have hh := (power2_finite (Lp.stronglyMeasurable Y).aestronglyMeasurable).mpr (Lp.memLp Y)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2) a.finite)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2) hh))
    (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
      (liftMass_meas S a.kernel a.meas).aemeasurable hy.eNorm.aemeasurable)

abbrev TestPoint (d : ℕ) (Ω : Type*) := (ST d × Ω) × Space d

def source (p : TestPoint d Ω) : ST d × Ω := ((p.1.1.1,p.2),p.1.2)
def testVolume (d : ℕ) (P : Measure Ω) := ((base d).prod P).prod (volume : Measure (Space d))

def dualForm (κ : Space d → ℝ) (Z Y : LevyIntegration.Field d Ω) (p : TestPoint d Ω) :=
  liftIntegrand κ Z p.1 p.2 * Y p.1

theorem dualForm_int (a : Plus P (spaceVolume d) κ Z) (Y : WhiteL2 d P) :
    Integrable (dualForm κ Z Y) (testVolume d P) := by
  have h : Measurable (dualForm κ Z Y) := (liftIntegrand_meas a.kernel a.meas).mul
    ((Lp.stronglyMeasurable Y).measurable.comp measurable_fst)
  refine ⟨h.aestronglyMeasurable,(hasFiniteIntegral_def _ _).mpr ?_⟩
  rw [testVolume,lintegral_prod _ h.eNorm.aemeasurable]
  refine lt_of_eq_of_lt ?_ (lt_top_iff_ne_top.mpr (a.dual Y))
  refine lintegral_congr fun z => ?_
  simp only [dualForm,eNorm_mul]
  have hm : Measurable (fun y => liftIntegrand κ Z z y) :=
    (liftIntegrand_meas a.kernel a.meas).comp measurable_prodMk_left
  rw [lintegral_mul_const _ hm.eNorm]
  rfl

theorem dualForm_eq [SFinite P] (a : Plus P (spaceVolume d) κ Z) (Y : WhiteL2 d P) :
    (∫ p, dualForm κ Z Y p ∂testVolume d P) = ⟪a.vec,Y⟫ := by
  rw [testVolume,integral_prod _ (dualForm_int a Y),a.inner]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [dualForm,integral_mul_const]
  rfl

end BJ2026
