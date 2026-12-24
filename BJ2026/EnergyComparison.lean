module

public import BJ2026.EnergySmoothing

/-!
# Comparison of energies at zero displacement by shrinking the smoothing kernel
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open Metric
open scoped Topology
variable {d : ℕ} {m : Measure (Space d)} {W : Space d → Space d → ℝ≥0∞}
  {F H U V : Space d → ℝ≥0∞} {x y : Space d} {c b M ε : ℝ≥0∞} {R S : ℝ}

open FourierTransform SchwartzMap
open scoped ComplexConjugate Real
variable {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
  {α a t s β : ℝ} {μ : Measure (Space d)}

variable {δ u v r q γ T : ℝ} {C : ℝ≥0∞}

open scoped RealInnerProductSpace
variable {f k : Space d → ℝ} {φ ψ g j : Space d → ℂ}

variable {Q : Space d → ℝ} {u₀ : 𝓢(Space d,ℂ)}
  {uSeq : ℕ → 𝓢(Space d,ℂ)}

theorem DoubleBump.average_limit (B : DoubleBump uSeq) (hF : ContinuousAt F 0) :
    Tendsto (fun n => ∫⁻ w, ‖uSeq n w‖ₑ * F w) atTop (𝓝 (F 0)) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨b,hb,hb'⟩ := exists_between hc
    filter_upwards [B.support {w | b < F w} (hF (Ioi_mem_nhds hb'))] with n hn
    refine hb.trans_le ?_
    have he : (∫⁻ w, ‖uSeq n w‖ₑ * b) = b := by
      rw [lintegral_mul_const _ (uSeq n).continuous.measurable.eNorm,B.enorm,one_mul]
    exact he.ge.trans (lintegral_mono fun w => by
      by_cases h : uSeq n w = 0
      · simp [h]
      exact mul_le_mul_right (le_of_lt (hn h)) _)
  · intro c hc
    obtain ⟨b,hb,hb'⟩ := exists_between hc
    filter_upwards [B.support {w | F w < b} (hF (Iio_mem_nhds hb))] with n hn
    refine lt_of_le_of_lt ?_ hb'
    have he : (∫⁻ w, ‖uSeq n w‖ₑ * b) = b := by
      rw [lintegral_mul_const _ (uSeq n).continuous.measurable.eNorm,B.enorm,one_mul]
    exact (lintegral_mono fun w => by
      by_cases h : uSeq n w = 0
      · simp [h]
      exact mul_le_mul_right (le_of_lt (hn h)) _).trans_eq he

theorem PositiveSpectrum.spectral_le (A : PositiveSpectrum k Q) [IsFiniteMeasure μ]
    (hc : ContinuousAt (kernelPair k μ) 0) :
    power2 (testLaw Q) (measureFT μ) ≤ kernelPair k μ 0 := by
  obtain ⟨u,B⟩ := doubleBump d
  have he n := A.smoothing μ (B.axis n) (B.freq n)
  have hl := B.average_limit hc
  simp only [he] at hl
  refine le_trans ?_ hl.liminf_eq.le
  have hm (n : ℕ) : Measurable (fun ξ => ‖measureFT μ ξ‖ₑ ^ (2:ℝ) * ‖𝓕⁻ (u n) ξ‖ₑ) :=
    (measureFT_meas.eNorm.pow_const _).mul (𝓕⁻ (u n) : 𝓢(Space d,ℂ)).continuous.measurable.eNorm
  refine le_trans (lintegral_mono ?_) (lintegral_liminf_le hm)
  intro ξ
  have ht := ENNReal.Tendsto.const_mul (B.limit ξ).eNorm
    (Or.inl (by simp) : ‖(1:ℂ)‖ₑ ≠ 0 ∨ ‖measureFT μ ξ‖ₑ ^ (2:ℝ) ≠ ∞)
  simpa only [eNorm_one,mul_one] using ht.liminf_eq.ge

theorem PositiveSpectrum.spatial_le (A : PositiveSpectrum k Q) [IsFiniteMeasure μ]
    (hc : LowerSemicontinuousAt (kernelPair k μ) 0) :
    kernelPair k μ 0 ≤ power2 (testLaw Q) (measureFT μ) := by
  obtain ⟨u,B⟩ := doubleBump d
  apply le_of_forall_lt
  intro c h
  obtain ⟨b,hb,hb'⟩ := exists_between h
  obtain ⟨n,hn⟩ := (B.support {w | b < kernelPair k μ w}
    (lowerSemicontinuousAt_iff.mp hc b hb')).exists
  have he : (∫⁻ w, ‖u n w‖ₑ * b) = b := by
    rw [lintegral_mul_const _ (u n).continuous.measurable.eNorm,B.enorm,one_mul]
  refine hb.trans_le (le_trans he.ge ?_)
  calc
    _ ≤ ∫⁻ w, ‖u n w‖ₑ * kernelPair k μ w := lintegral_mono fun w => by
      by_cases h' : u n w = 0
      · simp [h']
      exact mul_le_mul_right (le_of_lt (hn h')) _
    _ ≤ _ := by
      rw [A.smoothing μ (B.axis n) (B.freq n)]
      exact lintegral_mono fun ξ => mul_le_of_le_one_right' (by
        rw [← ofReal_norm,← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (smallBump_bound (B.mass n) ξ))

theorem kernelPair_density (hk : Measurable k) (hf : Measurable f) (w : Space d) :
    kernelPair k (testLaw f) w = ∫⁻ x, auto f x * ‖k (w+x)‖ₑ := by
  have hm : Measurable (fun x => ‖k (w+x)‖ₑ) := hk.eNorm.comp (measurable_const.add measurable_id)
  have he := lintegral_withDensity_eq_lintegral_mul volume (auto_meas hf) hm
  simp only [Pi.mul_apply] at he
  rw [← he,← gap_density hf,
    lintegral_map hm (gap_meas _)]
  refine lintegral_congr fun p => ?_
  rw [show w - (p.1-p.2) = w + gap 0 p by unfold gap; abel]

theorem kernelPair_lower (hk : Measurable k) (hf : Measurable f)
    (hc : ∀ᵐ x ∂volume, ContinuousAt k x) :
    LowerSemicontinuousAt (kernelPair k (testLaw f)) 0 := by
  simp only [funext (kernelPair_density hk hf)]
  have hm (w : Space d) : Measurable (fun x => auto f x * ‖k (w+x)‖ₑ) :=
    (auto_meas hf).mul (hk.eNorm.comp (measurable_const.add measurable_id))
  refine lowerSemicontinuousAt_iff_le_liminf.mpr
    (le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le hm))
  filter_upwards [hc] with x hx
  have ht : Tendsto (fun w => ‖k (w+x)‖ₑ) (𝓝 (0:Space d)) (𝓝 ‖k x‖ₑ) :=
    hx.eNorm.tendsto.comp (by simpa using! (continuous_id.add
      (continuous_const (y := x))).tendsto (0:Space d))
  by_cases h : ‖k x‖ₑ = 0
  · simp only [zero_add,h,mul_zero,zero_le]
  simpa only [zero_add] using
    (ENNReal.Tendsto.const_mul ht (Or.inl h : _ ∨ auto f x ≠ ∞)).liminf_eq.ge

end BJ2026
