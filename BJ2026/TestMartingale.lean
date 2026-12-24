module

public import BJ2026.SpectralProcess

/-!
# The polarized variance process for deterministic spatial tests
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {f g κ : Space d → ℝ} {u v h : Space d → ℂ} {X Y : ℝ≥0 → Ω → ℝ}
  {Z W : ℝ≥0 → Ω → ℂ} {φ ψ : 𝓢(Space d,ℂ)}

theorem TestIntegral.add (hx : TestIntegral ξ f X) (hy : TestIntegral ξ g Y) :
    TestIntegral ξ (f + g) (X + Y) := by
  refine ⟨hx.meas.add hy.meas,hx.mem.add hy.mem,fun t => ?_⟩
  have e : upTo t (testField (f+g) : LevyIntegration.Field d Ω) =
      upTo t (testField f) + upTo t (testField g) := by
    funext z
    simp only [upTo,testField,Pi.add_apply,indicator]
    split <;> simp
  rw [e]
  exact (hx.proc t).add (hy.proc t) ((ξ.testField_predictable hx.meas).upTo t)
    ((ξ.testField_predictable hy.meas).upTo t)

theorem TestIntegral.martingale (hx : TestIntegral ξ f X) (hw : ξ.White) :
    Martingale X ξ.F P :=
  hw.martingale (ξ.testField_predictable hx.meas) (ξ.testField_energy hx.meas hx.mem) hx.proc

theorem test_varianceProcess (ξ : Noise d P) (f : Space d → ℝ) (t : ℝ≥0) (ω : Ω) :
    ξ.varianceProcess (testField f) t ω =
      ξ.variance.toReal * (t:ℝ) * ∫ x, f x ^ 2 := by
  let U := (Ioc 0 (t:ℝ)).indicator (fun _ => (1:ℝ))
  have hU : (∫ s, U s ∂dt) = (t:ℝ) := by
    rw [dt,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Ioi_self,setIntegral_const,smul_eq_mul,mul_one]
    simp [measureReal_def,Real.volume_Ioc]
  have he (z : ST d) :
      (upTo t (testField f : LevyIntegration.Field d Ω) (z,ω)) ^ 2 = U z.1 * (f z.2)^2 := by
    simp only [testField,U,upTo,indicator,mem_Ioc,mem_ofPred_eq]
    split <;> simp
  rw [varianceProcess,base,mul_assoc]
  simp_rw [he]
  rw [integral_prod_mul U (fun x => f x ^ 2)]
  exact congrArg (fun s => ξ.variance.toReal * (s * ∫ x, f x^2)) hU

theorem TestIntegral.square_martingale (hx : TestIntegral ξ f X) (hw : ξ.White) :
    Martingale (fun t ω => X t ω ^ 2 - ξ.variance.toReal * (t:ℝ) * ∫ x, f x ^ 2) ξ.F P := by
  simpa only [test_varianceProcess] using
    hw.square_martingale (ξ.testField_predictable hx.meas) (ξ.testField_energy hx.meas hx.mem) hx.proc

/-- A deterministic continuous compensator of the product, including at t = 0. -/
theorem TestIntegral.cross_martingale (hx : TestIntegral ξ f X) (hy : TestIntegral ξ g Y)
    (hw : ξ.White) :
    Martingale (fun t ω => X t ω * Y t ω - ξ.variance.toReal * (t:ℝ) * ∫ x, f x * g x) ξ.F P := by
  have e : (∫ x, (f+g) x ^ 2) =
      (∫ x, f x ^ 2) + (∫ x, g x ^ 2) + 2 * ∫ x, f x * g x := by
    have hfg : Integrable (fun x => f x * g x) := hx.mem.integrable_mul hy.mem
    have h₁ : Integrable (fun x => f x ^ 2 + g x ^ 2) volume :=
      hx.mem.integrable_sq.add hy.mem.integrable_sq
    have h₂ : Integrable (fun x => 2 * (f x * g x)) volume := hfg.const_mul (2:ℝ)
    rw [← integral_const_mul,← integral_add hx.mem.integrable_sq hy.mem.integrable_sq,
      ← integral_add h₁ h₂]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply]
    ring
  have m := (((hx.add hy).square_martingale hw).sub ((hx.square_martingale hw).add
    (hy.square_martingale hw))).smul (1/2)
  convert m using 1
  ext t ω
  simp only [e]
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end BJ2026
