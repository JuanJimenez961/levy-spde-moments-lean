module

public import BJ2026.LinearSymbol

/-!
# Fourier inversion and the interpolation estimate in Example 12, without a sign assumption
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {Z Y U : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)}
    {p q t T β η : ℝ} {C : ℝ≥0∞} {a : ST d}

variable {ν : Measure ℝ} {μ μ' : Measure ℝ} {α : ℝ}

variable {e : Equation} {V : LevyIntegration.Field d Ω} {L : ℝ≥0} {f : ℝ → ℝ} {D : ℝ≥0∞}


variable {x : Space d} {h : Space d → ℂ} {l : ℝ}

variable {D₀ : ST d → ℝ} {g : ℝ → Space d → ℂ} {z : ST d} {v : Space d}

open FourierTransform SchwartzMap
open scoped ComplexConjugate

def waveH (d : ℕ) (t : ℝ) (u : Space d) : ℂ := waveFactor t (angular u)

theorem waveFactor_bound (ht : 0 ≤ t) (w : ℝ) : |waveFactor t w| ≤ t := by
  rw [waveFactor_sinc,abs_mul,abs_of_nonneg ht]
  exact mul_le_of_le_one_right ht (Real.abs_sinc_le_one _)

theorem waveH_bound (ht : 0 ≤ t) (x : Space d) : ‖waveH d t x‖ ≤ t := by
  rw [waveH,Complex.norm_real,Real.norm_eq_abs]
  exact waveFactor_bound ht _

theorem waveH_joint (d : ℕ) : Continuous (Function.uncurry (waveH d)) := by
  change Continuous (fun z : ST d => (waveFactor z.1 (angular z.2) : ℂ))
  simp only [waveFactor_sinc]
  exact Complex.continuous_ofReal.comp (continuous_fst.mul
    (Real.continuous_sinc.comp (continuous_fst.mul (angular_continuous.comp continuous_snd))))

theorem waveH_continuous (d : ℕ) (t : ℝ) : Continuous (waveH d t) := by
  simpa only [Function.comp_def,Function.uncurry_apply_pair] using
    (waveH_joint d).comp (show Continuous (fun x : Space d => (t,x)) by fun_prop)

theorem WeakTransform.invert_even {u f : Space d → ℂ} (h : WeakTransform u f)
    (hi : Integrable f) (he : Function.Even f) : u =ᵐ[volume] 𝓕 f := by
  refine schwartz_unique h.left (ft_weak hi).right (fun φ => ?_)
  rw [h.inverse,← (ft_weak hi).test,← integral_neg_eq_self]
  simp only [he _,fourierInv_coe,fourier_coe,Real.fourierInv_eq_fourier_neg,neg_neg]

theorem waveH_energy (_ha : 0 < α) (ht : 0 < t) :
    (∫⁻ u, ‖waveH d t u‖ₑ ^ (2:ℝ) * ‖heatH d α u‖ₑ ^ (2:ℝ)) ≤
      power2 volume (heatH d α) * timePower 2 t := by
  rw [power2,timePower,mul_comm,← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono
  intro u
  refine mul_le_mul_left (ENNReal.rpow_le_rpow ?_ zero_lt_two.le) _
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (waveH_bound ht.le _)

theorem waveH_linear (d : ℕ) (ha : 0 < α) :
    LinearSymbol (waveH d) (heatH d α) := by
  refine ⟨(waveH_joint d).measurable,(heatH_continuous _ _).measurable,
    ae_of_all _ (fun t => ae_of_all _ (fun u => ?_)),fun T ht => ?_⟩
  · simp [waveH,heatH,angular]
  let F (t : ℝ) := ∫⁻ u, ‖waveH d t u‖ₑ ^ (2:ℝ) * ‖heatH d α u‖ₑ ^ (2:ℝ)
  have hp : PowerEstimate F (1+2) :=
    PowerEstimate.from_bound (by norm_num) (heatH_energy d ha) (fun _ => waveH_energy ha)
  obtain ⟨A,hA,h⟩ := hp.integral
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hA (timePower_finite _ ht)) (h T ht)

theorem waveH_integrable (ha : 0 < α) (ht : 0 < t) :
    Integrable (fun u => waveH d t u * heatH d α u) ∧
    (∫ u, ‖waveH d t u * heatH d α u‖) ≤ t * ∫ u : Space d, heatFactor α (angular u) := by
  have hb (u : Space d) : ‖waveH d t u * heatH d α u‖ ≤ t * heatFactor α (angular u) := by
    rw [norm_mul,heatH,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ heatFactor α (angular u) from (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (waveH_bound ht.le _) (Real.exp_pos _).le
  have hm : AEStronglyMeasurable (fun u => waveH d t u * heatH d α u) volume :=
    ((waveH_continuous d t).mul (heatH_continuous d α)).aestronglyMeasurable
  have hi := (heatH_integrable d ha).const_mul t
  have h := hi.mono' hm (ae_of_all _ hb)
  rw [← integral_const_mul]
  exact ⟨h,integral_mono h.norm hi hb⟩

theorem waveH_infinity (ha : 0 < α) (ht : 0 < t) {u : Space d → ℂ}
    (h : WeakTransform u (fun x => waveH d t x * heatH d α x)) :
    ∀ᵐ x ∂volume, ‖u x‖ₑ ≤ ENNReal.ofReal (∫ y : Space d, heatFactor α (angular y)) *
      ENNReal.ofReal t := by
  obtain ⟨hi,he⟩ := waveH_integrable (d := d) ha ht
  filter_upwards [h.invert_even hi (fun x => by simp [waveH,heatH,angular])] with x hx
  rw [hx,← ofReal_norm,mul_comm,← ENNReal.ofReal_mul ht.le]
  exact ENNReal.ofReal_le_ofReal ((Real.norm_fourier_le_integral_norm _ x).trans he)

theorem interpolate_power {u : Space d → ℂ} (hp : 2 ≤ p)
    (h : ∀ᵐ x ∂volume, ‖u x‖ₑ ≤ C) (hc : C ≠ ∞) :
    (∫⁻ x, ‖u x‖ₑ ^ p) ≤ C ^ (p-2) * power2 volume u := by
  rw [power2,← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hc)]
  refine lintegral_mono_ae ?_
  filter_upwards [h] with x hx
  nth_rw 1 [← sub_add_cancel p 2,ENNReal.rpow_add_of_nonneg (p-2) 2 (by linarith) (by norm_num)]
  exact mul_le_mul_left (ENNReal.rpow_le_rpow hx (by linarith)) _

theorem waveH_uniform_power (d : ℕ) (ha : 0 < α) (hp : 2 ≤ p) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (D₀ : ST d → ℝ) t, 0 < t →
      WeakTransform (fun x => (D₀ (t,x) : ℂ)) (fun x => waveH d t x * heatH d α x) →
      columnPower D₀ p t ≤ C * timePower p t := by
  let A := ENNReal.ofReal (∫ y : Space d, heatFactor α (angular y))
  let B := power2 volume (heatH d α)
  have ha' : A ≠ ∞ := ENNReal.ofReal_ne_top
  have hp' : 0 ≤ p-2 := by linarith
  refine ⟨A^(p-2)*B,ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp' ha')
    (heatH_energy _ ha),?_⟩
  intro D₀ t ht' ht
  have h₁ := interpolate_power hp (waveH_infinity ha ht' ht)
    (ENNReal.mul_ne_top ha' ENNReal.ofReal_ne_top)
  rw [linear_two (g := waveH d t) (h := heatH d α) ht] at h₁
  simp only [eNorm_complex_ofReal] at h₁
  refine h₁.trans ((mul_le_mul_right (waveH_energy ha ht') _).trans_eq ?_)
  change (A*ENNReal.ofReal t)^(p-2) * (B * timePower 2 t) = _
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp',timePower,timePower,
    mul_mul_mul_comm,← ENNReal.rpow_add_of_nonneg _ _ hp' zero_lt_two.le,sub_add_cancel]

theorem waveH_power (ha : 0 < α) (hp : 2 ≤ p)
    (b : FourierColumn (waveH d) (heatH d α) D₀) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᵐ t ∂dt, columnPower D₀ p t ≤ C * timePower p t := by
  obtain ⟨C,hC,h⟩ := waveH_uniform_power d ha hp
  refine ⟨C,hC,?_⟩
  filter_upwards [b.transform,show ∀ᵐ t ∂dt, 0 < t from
    ae_restrict_mem measurableSet_Ioi] with t ht ht' using h D₀ t ht' ht

theorem waveH_moment (ha : 0 < α) (hp : 2 ≤ p)
    (b : FourierColumn (waveH d) (heatH d α) D₀) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ t, 0 < t → columnMoment D₀ p t ≤ C * timePower (p+1) t := by
  obtain ⟨C,hC,h⟩ := waveH_power ha hp b
  have hp' : 0 < p+1 := by linarith
  refine ⟨C*(ENNReal.ofReal (p+1))⁻¹,ENNReal.mul_ne_top hC
    (ENNReal.inv_ne_top.mpr (by positivity)),fun t ht => ?_⟩
  rw [mul_assoc,← timePower_integral hp' ht,add_sub_cancel_right,← lintegral_const_mul' _ _ hC]
  exact lintegral_mono_ae (ae_mono (during_le t) h)

/-- Example 12, in arbitrary dimension. The initial data are zero. -/
theorem wave_heat_linear (hw : ξ.White) (ha : 0 < α) (hp : 2 ≤ p)
    (hm : markMoment ξ.ν p ≠ ∞) (b : FourierColumn (waveH d) (heatH d (α/2)) D₀)
    (s : LinearSolution ξ D₀ V) :
    TwoPowers (maxMoment P p V) (3*p/2) (p+1) := by
  have ha' : 0 < α/2 := by positivity
  obtain ⟨A,hA,h⟩ := waveH_moment ha' le_rfl b
  obtain ⟨B,hB,h'⟩ := waveH_moment ha' hp b
  rw [show 3*p/2 = p/2*(2+1) by ring]
  exact twoPowers_of_le (H := columnMoment D₀ 2) (J := columnMoment D₀ p)
    (rosConstant_finite hw hp hm) hA hB (by linarith) (fun _ _ => s.bound hw b.local hp _) h h'

end BJ2026
