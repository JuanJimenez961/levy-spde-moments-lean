module

public import BJ2026.MeasureIntegral

/-!
# Autocorrelation and spatial energy

Here f is the specified representative of the autocorrelation, with
values in [0,∞]. In particular the value at the origin is retained.
Under A2 the norm on κ is just κ. Tonelli is used before any assertion
of integrability, including for spatial measures singular to volume.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {κ : Space d → ℝ} {μ ν : Measure (Space d)} [SFinite μ] [SFinite ν]
    {F G : Space d → ℝ≥0∞}

def auto (κ : Space d → ℝ) (r : Space d) :=
  ∫⁻ w, ‖κ w‖ₑ * ‖κ (w+r)‖ₑ

def positiveConv (κ : Space d → ℝ) (μ : Measure (Space d))
    (F : Space d → ℝ≥0∞) (w : Space d) :=
  ∫⁻ y, F y * ‖κ (w-y)‖ₑ ∂μ

theorem auto_meas (hk : Measurable κ) : Measurable (auto κ) :=
  ((hk.comp measurable_snd).eNorm.mul
    (hk.comp (measurable_snd.add measurable_fst)).eNorm).lintegral_prod_right'

theorem auto_sub (κ : Space d → ℝ) (y z : Space d) :
    (∫⁻ w, ‖κ (w-y)‖ₑ * ‖κ (w-z)‖ₑ) = auto κ (y-z) := by
  unfold auto
  rw [← lintegral_sub_right_eq_self (fun w => ‖κ w‖ₑ * ‖κ (w + (y-z))‖ₑ) y]
  simp only [sub_add_sub_cancel]

theorem auto_even (κ : Space d → ℝ) (r : Space d) : auto κ (-r) = auto κ r := by
  rw [← zero_sub r,← auto_sub,show auto κ r = _ from (by
    simpa only [sub_zero] using (auto_sub κ r 0).symm :
      auto κ r = ∫⁻ w, ‖κ (w-r)‖ₑ * ‖κ w‖ₑ)]
  simp only [sub_zero]
  exact lintegral_congr fun _ => mul_comm _ _

theorem positiveConv_meas (μ : Measure (Space d)) [SFinite μ] (hk : Measurable κ)
    (hf : Measurable F) : Measurable (positiveConv κ μ F) :=
  ((hf.comp measurable_snd).mul
    (hk.comp (measurable_fst.sub measurable_snd)).eNorm).lintegral_prod_right'

/-- The two-test energy identity for positive spatial measures. -/
theorem auto_pair (hk : Measurable κ) (hf : Measurable F) (hg : Measurable G)
    (μ ν : Measure (Space d)) [SFinite μ] [SFinite ν] :
    (∫⁻ w, positiveConv κ μ F w * positiveConv κ ν G w) =
      ∫⁻ y, ∫⁻ z, F y * G z * auto κ (y-z) ∂ν ∂μ := by
  let H (w : Space d) (a : Space d × Space d) :=
    (F a.1 * ‖κ (w-a.1)‖ₑ) * (G a.2 * ‖κ (w-a.2)‖ₑ)
  have hm : Measurable (Function.uncurry H) :=
    ((hf.comp measurable_snd.fst).mul
      (hk.comp (measurable_fst.sub measurable_snd.fst)).eNorm).mul
    ((hg.comp measurable_snd.snd).mul
      (hk.comp (measurable_fst.sub measurable_snd.snd)).eNorm)
  have ht (w) : positiveConv κ μ F w * positiveConv κ ν G w = ∫⁻ a, H w a ∂μ.prod ν := by
    have ha : Measurable (fun y => ‖κ (w-y)‖ₑ) :=
      (hk.comp (measurable_const.sub measurable_id)).eNorm
    exact (lintegral_prod_mul (hf.mul ha).aemeasurable (hg.mul ha).aemeasurable).symm
  simp_rw [ht]
  have hm' : Measurable (fun a => ∫⁻ w, H w a) := hm.lintegral_prod_left'
  rw [lintegral_lintegral_swap hm.aemeasurable,
    lintegral_prod _ hm'.aemeasurable]
  refine lintegral_congr fun y => lintegral_congr fun z => ?_
  have ha : Measurable (fun w => ‖κ (w-y)‖ₑ * ‖κ (w-z)‖ₑ) :=
    (hk.comp (measurable_id.sub measurable_const)).eNorm.mul
      (hk.comp (measurable_id.sub measurable_const)).eNorm
  dsimp only [H]
  rw [← auto_sub,← lintegral_const_mul _ ha]
  exact lintegral_congr fun _ => mul_mul_mul_comm _ _ _ _

theorem auto_energy (hk : Measurable κ) (hf : Measurable F) (μ : Measure (Space d))
    [SFinite μ] :
    (∫⁻ w, positiveConv κ μ F w ^ (2:ℝ)) =
      ∫⁻ y, ∫⁻ z, F y * F z * auto κ (y-z) ∂μ ∂μ := by
  simp_rw [ENNReal.rpow_two,sq]
  exact auto_pair hk hf hf μ μ

/-- The physical-space equality in the formula for k₂. -/
theorem kPower_two (hk : Measurable κ) (S : Kernel ℝ (Space d)) [IsSFiniteKernel S] (s : ℝ) :
    kPower S κ 2 s = ∫⁻ y, ∫⁻ z, auto κ (y-z) ∂S s ∂S s := by
  simpa only [kPower,profile,positiveConv,one_mul] using
    auto_energy hk (measurable_const (a := (1:ℝ≥0∞))) (S s)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : LevyIntegration.Field d Ω} {S : Kernel ℝ (Space d)} [IsSFiniteKernel S]

/-- The squared plus seminorm before multiplication by m₂. -/
def plusEnergy (P : Measure Ω) (S : Kernel ℝ (Space d)) (κ : Space d → ℝ)
    (Z : LevyIntegration.Field d Ω) :=
  ∫⁻ ω, ∫⁻ s, ∫⁻ y, ∫⁻ z, ‖Z ((s,y),ω)‖ₑ * ‖Z ((s,z),ω)‖ₑ * auto κ (y-z)
    ∂S s ∂S s ∂dt ∂P

theorem plusEnergy_eq [SFinite P] (S : Kernel ℝ (Space d)) [IsSFiniteKernel S]
    (hk : Measurable κ) (hz : Measurable Z) :
    plusEnergy P S κ Z = ∫⁻ z, liftMass S κ Z z ^ (2:ℝ) ∂(base d).prod P := by
  have hm := (liftMass_meas S hk hz).pow_const (2:ℝ)
  rw [lintegral_prod_symm _ hm.aemeasurable]
  apply lintegral_congr
  intro ω
  have hm' : Measurable (fun z => liftMass S κ Z (z,ω) ^ (2:ℝ)) :=
    hm.comp measurable_prodMk_right
  rw [base, lintegral_prod _ hm'.aemeasurable]
  apply lintegral_congr
  intro s
  have hf : Measurable (fun y => ‖Z ((s,y),ω)‖ₑ) :=
    (hz.comp (measurable_prodMk_left.prodMk measurable_const)).eNorm
  simpa only [liftMass,liftIntegrand,eNorm_mul,positiveConv] using (auto_energy hk hf (S s)).symm

end BJ2026
