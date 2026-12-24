module

public import BJ2026.TestIncrements

/-!
# The law of a white-noise time increment depends only on its length
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {f g : Space d → ℝ} {X Y : ℝ≥0 → Ω → ℝ} {s t u v : ℝ≥0} {r : ℝ}

def testExponent (ξ : Noise d P) (f : Space d → ℝ) (r : ℝ) :=
  ∫ x, ∫ z, compensatedTerm r (f x * z) ∂ξ.ν

theorem TestIntegral.char_increment (hx : TestIntegral ξ f X) (hw : ξ.White)
    (hst : s ≤ t) (r : ℝ) :
    charFun (P.map (fun ω => X t ω - X s ω)) r =
      Complex.exp (((t:ℝ)-(s:ℝ)) • testExponent ξ f r) := by
  let _ := ξ.sigmaFinite
  have hi := hx.increment hst
  have h := compensatedTerm_integrable (measurable_marked hi.meas) (hi.marked_square hw) r
  rw [intensity,base] at h
  rw [hi.charFun hw,intensity,base,integral_prod _ h,integral_prod _ h.integral_prod_left]
  have he (a : ℝ) :
      (∫ x, ∫ z, compensatedTerm r (marked (intervalTest s t f) ((a,x),z)) ∂ξ.ν) =
        (Ioc (s:ℝ) (t:ℝ)).indicator (fun _ => testExponent ξ f r) a := by
    by_cases ha : a ∈ Ioc (s:ℝ) (t:ℝ)
    · simp only [marked,intervalTest,indicator_of_mem ha,testExponent]
    simp [marked,intervalTest,indicator_of_notMem ha,compensatedTerm]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (show Ioc (s:ℝ) (t:ℝ) ⊆ Ioi 0 from fun _ ha =>
      s.coe_nonneg.trans_lt ha.1),setIntegral_const,measureReal_def,Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (show (s:ℝ) ≤ (t:ℝ) from hst))]

theorem TestIntegral.stationary (hx : TestIntegral ξ f X) (hw : ξ.White)
    (hst : s ≤ t) (huv : u ≤ v) (he : (t:ℝ)-s = (v:ℝ)-u) :
    IdentDistrib (fun ω => X t ω - X s ω) (fun ω => X v ω - X u ω) P P := by
  let _ := ξ.isProbability
  refine ⟨((hx.increment hst).square hw).aemeasurable,((hx.increment huv).square hw).aemeasurable,
    Measure.ext_of_charFun (funext fun r => ?_)⟩
  rw [hx.char_increment hw hst,hx.char_increment hw huv,he]

theorem TestIntegral.zero (hx : TestIntegral ξ f X) : X 0 =ᵐ[P] 0 := by
  have e : intervalTest 0 0 f = 0 := by ext z; simp [intervalTest]
  have h := (hx.atTimeTest 0).eval
  rw [e] at h
  exact tendstoInMeasure_ae_unique h.2 ξ.isIntegral_zero.2

theorem TestIntegral.stationary_add (hx : TestIntegral ξ f X) (hw : ξ.White) (s t : ℝ≥0) :
    IdentDistrib (fun ω => X (s+t) ω - X s ω) (X t) P P := by
  have h := hx.stationary hw (show s ≤ s+t by simp) (show (0:ℝ≥0) ≤ t by simp)
    (by simp)
  exact h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd (hx.zero.mono fun ω hω => by simp [hω]))

theorem TestIntegral.mean_square_continuous (hx : TestIntegral ξ f X) (hw : ξ.White) :
    Continuous (fun t => (hx.square hw t).toLp (X t)) := by
  let U (t) := (hx.square hw t).toLp (X t)
  have he (s t) : inner ℝ (U s) (U t) =
      ξ.variance.toReal * min (s:ℝ) (t:ℝ) * ∫ x, f x * f x :=
    (inner_toLp _ _).trans (hx.pair hx hw s t)
  refine continuous_iff_continuousAt.mpr fun t => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hc : Continuous (fun s => ‖U s - U t‖ ^ 2) := by
    simp_rw [norm_sub_sq_real,← real_inner_self_eq_norm_sq,he]
    fun_prop
  simpa only [Real.sqrt_sq (norm_nonneg _),sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),Real.sqrt_zero] using! (hc.tendsto t).sqrt

theorem TestIntegral.stochastic_continuous (hx : TestIntegral ξ f X) (hw : ξ.White) (t : ℝ≥0) :
    TendstoInMeasure P X (𝓝 t) (X t) :=
  TendstoInMeasure.congr (fun s => (hx.square hw s).coeFn_toLp) (hx.square hw t).coeFn_toLp
    (tendstoInMeasure_of_tendsto_Lp ((hx.mean_square_continuous hw).tendsto t))

/-- The process L_t(f) is a centered square-integrable Lévy process.
This is the càdlàg representative of the integral, with increments
identified in law at every pair of deterministic times. -/
theorem white_test_levy (hw : ξ.White) (hm : Measurable f) (hf : MemLp f 2 volume) :
    ∃ X, TestIntegral ξ f X ∧ X 0 =ᵐ[P] 0 ∧ Martingale X ξ.F P ∧
      (∀ ω, IsCadlag fun t => X t ω) ∧ HasIndepIncrements X P ∧
      (∀ s t, IdentDistrib (fun ω => X (s+t) ω - X s ω) (X t) P P) ∧
      ∀ t, TendstoInMeasure P X (𝓝 t) (X t) := by
  obtain ⟨X,hX,hM,_,hC⟩ := hw.test_cadlag hm hf
  have h : TestIntegral ξ f X := ⟨hm,hf,hX⟩
  exact ⟨X,h,h.zero,hM,hC,h.independent,h.stationary_add hw,h.stochastic_continuous hw⟩

end BJ2026
