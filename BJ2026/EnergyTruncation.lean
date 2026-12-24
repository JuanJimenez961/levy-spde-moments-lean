module

public import BJ2026.EnergyCompact

/-!
# Passage to general nonnegative L¹ functions, without assuming finite covariance energy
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

def compactPart (f : Space d → ℝ) (n : ℕ) (x : Space d) :=
  (truncateTrial (fun y => ‖f y‖ₑ) n x).toReal

theorem compactPart_nonneg (f : Space d → ℝ) (n : ℕ) (x) : 0 ≤ compactPart f n x :=
  ENNReal.toReal_nonneg

theorem compactPart_meas (hm : Measurable f) (n) : Measurable (compactPart f n) :=
  (truncateTrial_valid hm.eNorm n).meas.ennreal_toReal

theorem compactPart_norm (f : Space d → ℝ) (n : ℕ) (x) :
    ‖compactPart f n x‖ₑ = truncateTrial (fun y => ‖f y‖ₑ) n x := by
  rw [Real.eNorm_of_nonneg (compactPart_nonneg f n x),compactPart,ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top eNorm_ne_top (truncateTrial_le (fun y => ‖f y‖ₑ) n x))]

theorem compactPart_le (f : Space d → ℝ) (n : ℕ) (x) : compactPart f n x ≤ ‖f x‖ := by
  simpa only [toReal_eNorm] using! ENNReal.toReal_mono (eNorm_ne_top (x := f x))
    (truncateTrial_le (fun y => ‖f y‖ₑ) n x)

theorem compactPart_cut (f : Space d → ℝ) (n : ℕ) (x : Space d)
    (hx : (n:ℝ) ≤ ‖x‖) : compactPart f n x = 0 := by
  simp [compactPart,truncateTrial,indicator_of_notMem (mt mem_ball_zero_iff.mp hx.not_gt)]

theorem compactPart_integrable (hm : Measurable f) (n) : Integrable (compactPart f n) := by
  refine ⟨(compactPart_meas hm n).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_def]
  simp only [compactPart_norm]
  exact ((truncateTrial_valid hm.eNorm n).integrable volume).lt_top

theorem compactPart_square (hm : Measurable f) (n) : MemLp (compactPart f n) 2 volume := by
  apply (moment_two_iff (compactPart_meas hm n).aemeasurable).mp
  simp only [moment,compactPart_norm,ENNReal.rpow_two,sq]
  exact (truncateTrial_valid hm.eNorm n).square volume

theorem compactPart_limit (f : Space d → ℝ) (x : Space d) :
    Tendsto (fun n => compactPart f n x) atTop (𝓝 ‖f x‖) := by
  have ht := tendsto_atTop_iSup (f := fun n => truncateTrial (fun y => ‖f y‖ₑ) n x)
    (fun _ _ h => truncateTrial_mono _ h _)
  rw [truncateTrial_sup] at ht
  simpa only [toReal_eNorm] using!
    (ENNReal.tendsto_toReal (eNorm_ne_top (x := f x))).comp ht

theorem compactPart_ft (hm : Measurable f) (hi : Integrable f) (hn : ∀ x, 0 ≤ f x) (x) :
    Tendsto (fun n => measureFT (testLaw (compactPart f n)) x) atTop
      (𝓝 (measureFT (testLaw f) x)) := by
  have he (n) := measureFT_density (compactPart_meas hm n) (compactPart_nonneg f n)
  simp only [testLaw,he,measureFT_density hm hn,← massFT_volume,massFT,complexify]
  refine tendsto_integral_of_dominated_convergence (fun y => ‖f y‖) (fun n => ?_)
    hi.norm (fun n => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
  · exact ((phase_meas₂ measurable_id measurable_const).mul
      (Complex.continuous_ofReal.measurable.comp (compactPart_meas hm n))).aestronglyMeasurable
  · rw [norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_of_nonneg (compactPart_nonneg _ _ _)]
    exact compactPart_le _ _ _
  · have h := compactPart_limit f y
    rw [Real.norm_of_nonneg (hn y)] at h
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp h).const_mul _

theorem kernelPair_prod (hk : Measurable k) (hf : Measurable f) (w : Space d) :
    kernelPair k (testLaw f) w = ∫⁻ p : Space d × Space d,
      ‖f p.1‖ₑ * ‖f p.2‖ₑ * ‖k (w-(p.1-p.2))‖ₑ ∂volume.prod volume := by
  rw [kernelPair,pairMass,testLaw,spatialLaw,prod_withDensity hf.eNorm hf.eNorm]
  exact lintegral_withDensity_eq_lintegral_mul _
    ((hf.eNorm.comp measurable_fst).mul (hf.eNorm.comp measurable_snd))
    (hk.eNorm.comp (measurable_const.sub (measurable_fst.sub measurable_snd)))

theorem compactPart_pair (hk : Measurable k) (hf : Measurable f) (w : Space d) :
    kernelPair k (testLaw f) w = ⨆ n, kernelPair k (testLaw (compactPart f n)) w := by
  have he n := kernelPair_prod hk (compactPart_meas hf n) w
  simp only [kernelPair_prod hk hf,he,compactPart_norm]
  let U := fun n => truncateTrial (fun y => ‖f y‖ₑ) n
  have hm (n) : Measurable (U n) := (truncateTrial_valid hf.eNorm n).meas
  have hj (n : ℕ) : Measurable (fun p : Space d × Space d =>
      U n p.1 * U n p.2 * ‖k (w-(p.1-p.2))‖ₑ) :=
    (((hm n).comp measurable_fst).mul ((hm n).comp measurable_snd)).mul
      (hk.eNorm.comp (measurable_const.sub (measurable_fst.sub measurable_snd)))
  have ht : Monotone U := truncateTrial_mono _
  rw [← lintegral_iSup hj (fun _ _ h p => mul_le_mul_left (mul_le_mul' (ht h _) (ht h _)) _)]
  refine lintegral_congr fun p => ?_
  have h₁ (x : Space d) : Tendsto (fun n => U n x) atTop (𝓝 ‖f x‖ₑ) := by
    simpa only [U,truncateTrial_sup] using
      tendsto_atTop_iSup (f := fun n => U n x) (fun _ _ h => ht h _)
  have hl := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.mul (h₁ p.1)
    (Or.inr eNorm_ne_top) (h₁ p.2) (Or.inr eNorm_ne_top))
    (Or.inr (eNorm_ne_top (x := k (w-(p.1-p.2)))))
  exact tendsto_nhds_unique hl (tendsto_atTop_iSup
    (fun _ _ h => mul_le_mul_left (mul_le_mul' (ht h _) (ht h _)) _))

theorem PositiveSpectrum.kernelPair_lsc (A : PositiveSpectrum k Q) (hf : Measurable f) :
    LowerSemicontinuous (kernelPair k (testLaw f)) := by
  intro w
  apply lowerSemicontinuousAt_iff.mpr
  intro c hc
  rw [compactPart_pair A.pair.kernel.1 hf,lt_iSup_iff] at hc
  obtain ⟨n,hn⟩ := hc
  have he := kernelPair_continuous A (compactPart_meas hf n) (compactPart_square hf n)
    (compactPart_nonneg f n) (compactPart_cut f n)
  filter_upwards [he.continuousAt (Ioi_mem_nhds hn)] with x hx
  rw [compactPart_pair A.pair.kernel.1 hf]
  exact lt_of_lt_of_le hx (le_iSup (fun i => kernelPair k (testLaw (compactPart f i)) x) n)

theorem PositiveSpectrum.positive_energy (A : PositiveSpectrum k Q)
    (hf : Measurable f) (hi : Integrable f) (hn : ∀ x, 0 ≤ f x) :
    kernelPair k (testLaw f) 0 = power2 (testLaw Q) (measureFT (testLaw f)) := by
  have := testLaw_finite_measure hi
  refine le_antisymm (A.spatial_le (A.kernelPair_lsc hf 0)) ?_
  have hm (n) : Measurable (fun ξ => ‖measureFT (testLaw (compactPart f n)) ξ‖ₑ ^ (2:ℝ)) := by
    have := testLaw_finite_measure (compactPart_integrable hf n)
    exact measureFT_meas.eNorm.pow_const _
  refine le_trans (le_trans (lintegral_mono ?_) (lintegral_liminf_le (μ := testLaw Q) (u := atTop) hm)) ?_
  · intro ξ
    exact ((compactPart_ft hf hi hn ξ).eNorm.ennrpow_const (2:ℝ)).liminf_eq.ge
  · refine liminf_le_of_le (h := ?_)
    intro b hb
    obtain ⟨n,hn⟩ := hb.exists
    rw [compactPart_pair A.pair.kernel.1 hf]
    refine le_iSup_of_le n ?_
    rw [A.compact_energy (compactPart_meas hf n) (compactPart_square hf n)
      (compactPart_nonneg f n) (compactPart_cut f n) (compactPart_integrable hf n)]
    exact hn

end BJ2026
