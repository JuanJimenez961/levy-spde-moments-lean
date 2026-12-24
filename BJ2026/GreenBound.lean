module

public import BJ2026.GreenUniqueness
public import BJ2026.DilationNorm

/-!
# The two branches of Theorem 4.1(a) for the distributional convolution
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace Topology Real
variable {d : ℕ} {g h : Space d → ℂ} {κ : Space d → ℝ}
    {G S : 𝓢'(Space d,ℂ)} {φ ψ : 𝓢(Space d,ℂ)} {x y : Space d} {s t : ℝ}

variable {μ : Measure (Space d)} {F : ℝ → Space d → ℂ} {U : ℝ → 𝓢'(Space d,ℂ)}

variable {τ : Measure (Space d)} {p : ℝ} {f v : Space d → ℝ}

theorem lpSquare_column {D : ST d → ℝ} (hm : Measurable D) (hp : 0 < p) (t : ℝ) :
    lpSquare p (complexify fun x => D (t,x)) = columnJ D p t := by
  have h : Measurable (fun x => D (t,x)) := hm.comp measurable_prodMk_left
  unfold complexify
  rw [lpSquare_eq hp h.complex_ofReal,columnJ,columnPower,moment]
  simp only [eNorm_complex_ofReal,inv_div]

theorem GreenSymbol.convolution_positive (H : GreenSymbol G g) (hG : RealDistribution G)
    (hn : PositiveOnTests (realRestriction G)) (A : SpectralPair κ h)
    (hc : ∀ᵐ x ∂volume, ContinuousAt κ x) (B : A3 κ p τ) (hp : 2 ≤ p) :
    ∃ v : Space d → ℝ, Measurable v ∧
      WeakTransform (complexify v) (fun u => g u * h u) ∧
      lpSquare p (complexify v) ≤ power2 τ g := by
  obtain ⟨μ,_,hr,he⟩ := H.rapid.measure hG hn
  let _ := hr.finite
  let K := Kernel.const ℝ μ
  have hk : RapidMeasure (K 0) := hr
  let _ : IsFiniteMeasure (K 0) := hr.finite
  have hm := detProfile_meas K A.kernel.1
  rw [← H.measureFT_eq he]
  refine ⟨fun x => detProfile K κ (0,x),hm.comp measurable_prodMk_left,
    detProfile_fourier A hk,?_⟩
  rw [lpSquare_column hm (zero_lt_two.trans_le hp)]
  exact columnJ_spectral (G := K) B A.kernel.1 hc hp

theorem GreenSymbol.convolution_two (H : GreenSymbol G g) (hG : RealDistribution G)
    (A : SpectralPair κ h) (hf : power2 (spectralLaw h) g ≠ ∞) :
    ∃ v : Space d → ℝ, Measurable v ∧
      WeakTransform (complexify v) (fun u => g u * h u) ∧
      lpSquare 2 (complexify v) = power2 (spectralLaw h) g := by
  have hg := H.choose.1.continuous.measurable
  have hgh : Measurable (fun u => g u * h u) := hg.mul A.symbol.1
  have hi := (energy_iff hgh).mp ((spectral_product_energy A.symbol.1 hg).trans_ne hf)
  obtain ⟨D,hm,he⟩ := inverse_family (F := fun _ u => g u * h u) (hgh.comp measurable_snd)
  have ht := he 0 hi (by
    filter_upwards [A.hermitian] with u hu
    rw [H.real_iff.mp hG u,hu,map_mul])
  have hD : Measurable (fun x => D (0,x)) := hm.comp measurable_prodMk_left
  refine ⟨_,hD,ht,?_⟩
  unfold complexify
  rw [lpSquare_two hD.complex_ofReal,ht.energy,spectral_product_energy A.symbol.1 hg]

theorem GreenSymbol.convolution_lp (H : GreenSymbol G g) (A : SpectralPair κ h)
    (ht : WeakTransform (complexify v) (fun u => g u * h u)) {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hi : MemLp (complexify v) q volume) :
    TransposedConvolution G A.kernel.ofReal.distribution
      (Lp.toTemperedDistribution (hi.toLp (complexify v))) := by
  have hb := H.transpose A.kernel.ofReal.distribution
  suffices e : TemperedDistribution.fourierMultiplierCLM ℂ g A.kernel.ofReal.distribution =
      Lp.toTemperedDistribution (hi.toLp (complexify v)) from e ▸ hb
  apply (fourierEquiv ℂ 𝓢'(Space d,ℂ)).injective
  ext1 φ
  change 𝓕 (TemperedDistribution.fourierMultiplierCLM ℂ g A.kernel.ofReal.distribution) φ =
    𝓕 (Lp.toTemperedDistribution (hi.toLp (complexify v))) φ
  rw [H.color_test A hb,← ht.test φ,TemperedDistribution.fourier_apply,
    Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [hi.coeFn_toLp] with u hu
  rw [hu,smul_eq_mul]

/-- Theorem 4.1(a). At the endpoint the sign condition drops out and the
bound is an equality. The Lᵖ function represents the actual transposed convolution. -/
theorem green_convolution_bound [NeZero d] (H : GreenSymbol G g) (hG : RealDistribution G)
    (A : A1 κ h f) (B : SpatialA2 κ h f) (C : A3 κ p τ) (hp : 2 ≤ p)
    (hn : 2 < p → PositiveOnTests (realRestriction G)) (hf : power2 τ g ≠ ∞) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
    ∃ (v : Space d → ℝ) (hi : MemLp (complexify v) (ENNReal.ofReal p) volume),
      Measurable v ∧ TransposedConvolution G A.a.kernel.ofReal.distribution
        (Lp.toTemperedDistribution (hi.toLp (complexify v))) ∧
      lpSquare p (complexify v) ≤ power2 τ g ∧
      (p = 2 → lpSquare p (complexify v) = power2 τ g) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  have e : ∃ v : Space d → ℝ, Measurable v ∧
      WeakTransform (complexify v) (fun u => g u * h u) ∧
      lpSquare p (complexify v) ≤ power2 τ g ∧
      (p = 2 → lpSquare p (complexify v) = power2 τ g) := by
    rcases hp.eq_or_lt with he|hl
    · subst p
      rw [C.two A B.nonneg] at hf ⊢
      obtain ⟨v,hm,ht,heq⟩ := H.convolution_two hG A.a hf
      exact ⟨v,hm,ht,heq.le,fun _ => heq⟩
    obtain ⟨v,hm,ht,hle⟩ := H.convolution_positive hG (hn hl) A.a B.continuity.1 C hp
    exact ⟨v,hm,ht,hle,fun he => (hl.ne' he).elim⟩
  obtain ⟨v,hm,ht,hle,he⟩ := e
  have hi : MemLp (complexify v) (ENNReal.ofReal p) volume := by
    refine lt_top_iff_ne_top.mpr fun htop => ?_
    apply ne_top_of_le_ne_top hf hle
    rw [lpSquare,htop,ENNReal.top_rpow_of_pos zero_lt_two]
  exact ⟨v,hi,hm,H.convolution_lp A.a ht hi,hle,he⟩

end BJ2026
