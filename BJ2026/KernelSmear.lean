module

public import BJ2026.PowerKernel
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Lower semicontinuity of the power kernel and positive regularization
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ} {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
    {μ τ : Measure (Space d)} {x y r ζ : Space d}
variable {p q : ℝ}

open scoped Topology

/-- Fatou's lemma retains the prescribed point values even on the diagonal. -/
theorem powerKernel_lsc (hk : Measurable κ) (hc : ∀ᵐ x ∂volume, ContinuousAt κ x)
    (hp : 0 ≤ p) : LowerSemicontinuous (powerKernel κ p) := by
  let F (r w : Space d) := (‖κ w‖ₑ * ‖κ (w+r)‖ₑ) ^ (p/2)
  have hm (r) : Measurable (F r) :=
    (hk.eNorm.mul (hk.comp (measurable_id.add measurable_const)).eNorm).pow_const _
  have hl : LowerSemicontinuous (fun r => ∫⁻ w, F r w) := by
    refine lowerSemicontinuous_iff_le_liminf.mpr fun r =>
      le_trans ?_ (lintegral_liminf_le (u := 𝓝 r) hm)
    apply lintegral_mono_ae
    filter_upwards [(measurePreserving_add_right volume r).quasiMeasurePreserving.ae hc] with w hw
    have h : Tendsto (fun i => κ (w+i)) (𝓝 r) (𝓝 (κ (w+r))) :=
      hw.tendsto.comp (continuous_const.add continuous_id).continuousAt
    have h' : Tendsto (fun i => F i w) (𝓝 r) (𝓝 (F r w)) :=
      ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
        (ENNReal.Tendsto.const_mul h.eNorm (Or.inr eNorm_ne_top))
    exact h'.liminf_eq.symm.le
  exact ENNReal.continuous_rpow_const.comp_lowerSemicontinuous hl
    (fun _ _ e => ENNReal.rpow_le_rpow e (by positivity))

variable {K : Space d → ℝ≥0∞}

def pairMass (μ : Measure (Space d)) (K : Space d → ℝ≥0∞) (w : Space d) :=
  ∫⁻ b, K (w - (b.1 - b.2)) ∂μ.prod μ

theorem pairMass_lsc (μ : Measure (Space d)) (hl : LowerSemicontinuous K) :
    LowerSemicontinuous (pairMass μ K) := by
  let F (w : Space d) (b : Space d × Space d) := K (w - (b.1-b.2))
  have hm (w) : Measurable (F w) :=
    hl.measurable.comp (measurable_const.sub (measurable_fst.sub measurable_snd))
  refine lowerSemicontinuous_iff_le_liminf.mpr fun w =>
    le_trans ?_ (lintegral_liminf_le (μ := μ.prod μ) (u := 𝓝 w) hm)
  apply lintegral_mono
  intro b
  exact lowerSemicontinuousAt_iff_le_liminf.mp
    (hl.comp (continuous_id.sub (continuous_const (y := b.1-b.2))) w)

theorem pairMass_zero (μ : Measure (Space d)) [SFinite μ] (hm : Measurable K) :
    pairMass μ K 0 = ∫⁻ y, ∫⁻ z, K (y-z) ∂μ ∂μ := by
  have hb : Measurable (fun b : Space d × Space d => K (0-(b.1-b.2))) :=
    hm.comp (measurable_const.sub (measurable_fst.sub measurable_snd))
  rw [pairMass,lintegral_prod_symm _ hb.aemeasurable]
  simp only [zero_sub,neg_sub]

/-- A nonnegative smooth test of total mass one, with arbitrarily small support. -/
theorem smallBump {U : Set (Space d)} (hu : U ∈ 𝓝 (0 : Space d)) :
    ∃ φ : 𝓢(Space d, ℂ), (∀ w, φ w = (‖φ w‖ : ℂ)) ∧
      (∫ w, ‖φ w‖) = 1 ∧ Function.support φ ⊆ U := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hu
  let b : ContDiffBump (0 : Space d) := ⟨ε/2,ε,by positivity,by linarith⟩
  let φ := ((b.hasCompactSupport_normed (μ := volume)).comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (b.contDiff_normed (n := ⊤)))
  have heq (x) : φ x = (b.normed volume x : ℂ) := rfl
  have hn (x) : ‖φ x‖ = b.normed volume x := by
    rw [heq,Complex.norm_real,Real.norm_of_nonneg (b.nonneg_normed _)]
  refine ⟨φ,fun w => by rw [hn,heq],?_,?_⟩
  · simp_rw [hn]
    exact b.integral_normed
  · intro x hx
    apply he
    change x ∈ Metric.ball 0 b.rOut
    rw [← b.support_normed_eq (μ := volume)]
    exact fun h => hx (by rw [heq,h,Complex.ofReal_zero])

theorem smallBump_bound {φ : 𝓢(Space d, ℂ)} (hφ : (∫ w, ‖φ w‖) = 1) (ξ : Space d) :
    ‖𝓕⁻ φ ξ‖ ≤ 1 := by
  rw [fourierInv_coe,Real.fourierInv_eq_fourier_neg,← massFT_volume]
  exact (massFT_norm_le _ _ _).trans_eq hφ

end BJ2026
