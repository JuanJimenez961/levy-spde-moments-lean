module

public import BJ2026.Minkowski
public import BJ2026.Rosenthal
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Kernel.Composition.MapComap

/-!
# Spatial measures in Sections 3 and 5

The inner integral is taken on a field representative. The kernel S
may be singular, and the measure is allowed to vary measurably in time.
The profile uses the absolute value of κ, equal to κ under A2. We give
the domain proof separately so that no totalized integral stands in for
a divergent convolution.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {Z Y : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {S : Kernel ℝ (Space d)}
    {p : ℝ} {M : ℝ → ℝ≥0∞}

/-- Time on (0,∞). Intervals are encoded by setting the kernel to zero
outside the time window. -/
def dt : Measure ℝ := volume.restrict (Ioi 0)
instance : SigmaFinite dt := by unfold dt; infer_instance

/-- Spatial convolution against the positive measure S_s. -/
def profile (S : Kernel ℝ (Space d)) (κ : Space d → ℝ) (z : ST d) :=
  ∫⁻ y, ‖κ (z.2 - y)‖ₑ ∂S z.1

/-- The k_p of Section 3, equal to J_p^(p/2) for a lag kernel. -/
def kPower (S : Kernel ℝ (Space d)) (κ : Space d → ℝ) (p s : ℝ) :=
  ∫⁻ w, profile S κ (s,w) ^ p

def liftIntegrand (κ : Space d → ℝ) (Z : LevyIntegration.Field d Ω)
    (z : ST d × Ω) (y : Space d) := Z ((z.1.1,y),z.2) * κ (z.1.2-y)

def lift (S : Kernel ℝ (Space d)) (κ : Space d → ℝ) (Z : LevyIntegration.Field d Ω) :
    LevyIntegration.Field d Ω := fun z => ∫ y, liftIntegrand κ Z z y ∂S z.1.1

def liftMass (S : Kernel ℝ (Space d)) (κ : Space d → ℝ) (Z : LevyIntegration.Field d Ω)
    (z : ST d × Ω) := ∫⁻ y, ‖liftIntegrand κ Z z y‖ₑ ∂S z.1.1

/-- An envelope for pointwise moments. The quantifier over space comes
after time and before almost-sure assertions in the sample variable. -/
def Envelope (P : Measure Ω) (p : ℝ) (Z : LevyIntegration.Field d Ω) (M : ℝ → ℝ≥0∞) :=
  ∀ᵐ s ∂dt, ∀ y, moment P p (fun ω => Z ((s,y),ω)) ≤ M s ^ p

/-- Domain of the spatial integral, with absolute convergence recorded. -/
structure LiftDomain (ξ : Noise d P) (S : Kernel ℝ (Space d))
    (κ : Space d → ℝ) (Z : LevyIntegration.Field d Ω) : Prop where
  predictable : ξ.Predictable (lift S κ Z)
  absolute : ∀ᵐ z ∂(base d).prod P, Integrable (liftIntegrand κ Z z) (S z.1.1)
  energy : fieldEnergy (lift S κ Z) P ≠ ∞

theorem liftIntegrand_meas (hk : Measurable κ) (hz : Measurable Z) :
    Measurable (Function.uncurry (liftIntegrand κ Z)) :=
  (hz.comp ((measurable_fst.fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)).mul
    (hk.comp (measurable_fst.fst.snd.sub measurable_snd))

variable [IsSFiniteKernel S]

theorem profile_meas (S : Kernel ℝ (Space d)) [IsSFiniteKernel S] (hk : Measurable κ) :
    Measurable (profile S κ) := by
  have h : Measurable (fun z : ST d × Space d => ‖κ (z.1.2-z.2)‖ₑ) :=
    (hk.comp (measurable_fst.snd.sub measurable_snd)).eNorm
  exact h.lintegral_kernel_prod_right' (κ := S.comap Prod.fst measurable_fst)

theorem kPower_meas (S : Kernel ℝ (Space d)) [IsSFiniteKernel S]
    (hk : Measurable κ) (p : ℝ) : Measurable (kPower S κ p) :=
  ((profile_meas S hk).pow_const p).lintegral_prod_right'

theorem liftMass_meas (S : Kernel ℝ (Space d)) [IsSFiniteKernel S]
    (hk : Measurable κ) (hz : Measurable Z) : Measurable (liftMass S κ Z) :=
  (liftIntegrand_meas hk hz).eNorm.lintegral_kernel_prod_right'
    (κ := S.comap (fun z : ST d × Ω => z.1.1) measurable_fst.fst)

theorem lift_predictable (S : Kernel ℝ (Space d)) [IsSFiniteKernel S]
    (hk : Measurable κ) (hz : ξ.Predictable Z) :
    ξ.Predictable (lift S κ Z) := by
  constructor
  · exact ((liftIntegrand_meas hk hz.measurable).stronglyMeasurable.integral_kernel_prod_right'
      (κ := S.comap (fun z : ST d × Ω => z.1.1) measurable_fst.fst)).measurable
  · have hp := hz.predictable
    rw [← BorelSpace.measurable_eq] at hp ⊢
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
    have ht : Measurable (fun z : (ℝ≥0 × Ω) × Space d => (z.1.1:ℝ)) :=
      measurable_coe_nnreal_real.comp (ξ.predictable_time.comp measurable_fst)
    have h : Measurable (fun z : ((ℝ≥0 × Ω) × Space d) × Space d =>
        Z ((((z.1.1.1:ℝ),z.2)),z.1.1.2) * κ (z.1.2-z.2)) :=
      (hp.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hk.comp (measurable_fst.snd.sub measurable_snd))
    exact (h.stronglyMeasurable.integral_kernel_prod_right' (κ := S.comap _ ht)).measurable

/-- The pointwise Minkowski step. Its left-hand side controls absolute
convergence before one passes to the signed spatial integral. -/
theorem liftMass_moment [SigmaFinite P] (S : Kernel ℝ (Space d)) [IsSFiniteKernel S]
    (hk : Measurable κ) (hz : Measurable Z) (hp : 1 ≤ p) (hM : Envelope P p Z M) :
    ∀ᵐ z ∂base d, (∫⁻ ω, liftMass S κ Z (z,ω) ^ p ∂P) ≤
      (M z.1 * profile S κ z) ^ p := by
  have h0 := zero_lt_one.trans_le hp
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hM] with z he
  let F (u : Ω × Space d) := ‖Z ((z.1,u.2),u.1) * κ (z.2-u.2)‖ₑ
  have hf : Measurable F := ((hz.comp ((measurable_const.prodMk measurable_snd).prodMk
    measurable_fst)).mul (hk.comp (measurable_const.sub measurable_snd))).eNorm
  apply (minkowski_power (P := P) (μ := S z.1) hp hf).trans
  apply ENNReal.rpow_le_rpow _ h0.le
  unfold profile
  have hm : Measurable (fun y => ‖κ (z.2-y)‖ₑ) :=
    (hk.comp (measurable_const.sub measurable_id)).eNorm
  rw [← lintegral_const_mul _ hm]
  refine lintegral_mono fun y => ?_
  have hy : Measurable (fun ω => Z ((z.1,y),ω)) := hz.comp measurable_prodMk_left
  have e : (∫⁻ ω, F (ω,y)^p ∂P) ≤ (M z.1 * ‖κ (z.2-y)‖ₑ)^p := by
    simp only [F,eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ h0.le]
    rw [lintegral_mul_const _ (hy.eNorm.pow_const p)]
    exact mul_le_mul_left (he y) _
  exact (ENNReal.rpow_le_rpow e (by positivity : 0 ≤ p⁻¹)).trans_eq
    (ENNReal.rpow_rpow_inv h0.ne' _)

theorem lift_moment [SigmaFinite P] (S : Kernel ℝ (Space d)) [IsSFiniteKernel S]
    (hk : Measurable κ) (hz : Measurable Z) (hp : 1 ≤ p) (hM : Envelope P p Z M) :
    ∀ᵐ z ∂base d, moment P p (fun ω => lift S κ Z (z,ω)) ≤
      (M z.1 * profile S κ z) ^ p := by
  filter_upwards [liftMass_moment S hk hz hp hM] with z he
  exact le_trans (lintegral_mono fun _ =>
    ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) (zero_le_one.trans hp)) he

end BJ2026
