module

public import BJ2026.Indicators

/-!
# Lemma 2.6. The spatial transform of a space-time test

The bound uses the covariance pairing and one smooth spatial cutoff for
all time sections. The proof only uses A1.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ}


open scoped ContDiff
variable {κ f : Space d → ℝ} {h : Space d → ℂ} {Φ : ST d → ℂ}

theorem space_envelope (hs : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) :
    ∃ b : Space d → ℝ, ∃ ψ : 𝓢(Space d,ℂ), (⇑ψ = complexify b) ∧
      (∀ y, 0 ≤ b y) ∧ ∀ s y, ‖Φ (s,y)‖ ≤ b y := by
  have hb : IsCompact (tsupport Φ) := hc
  obtain ⟨u,hu,hcu,hp,he⟩ := nonneg_cutoff (hb.image continuous_snd).isBounded
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hs.continuous
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let b (y) := C * u y
  have hk : HasCompactSupport b := hcu.mul_left
  have hs' : ContDiff ℝ ∞ b := contDiff_const.mul hu
  have hn (y) : 0 ≤ b y := mul_nonneg h0 (hp y)
  refine ⟨b,postcompCLM Complex.ofRealCLM (hk.toSchwartzMap hs'),rfl,hn,fun s y => ?_⟩
  by_cases hy : Φ (s,y) = 0
  · simpa [hy] using hn y
  have h1 := he y ⟨(s,y),subset_tsupport Φ hy,rfl⟩
  simpa [b,h1] using hC (s,y)

theorem slice_schwartz (hs : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) (s : ℝ) :
    ∃ φ : 𝓢(Space d,ℂ), ⇑φ = fun y => Φ (s,y) := by
  have hb : IsCompact (tsupport Φ) := hc
  have hk : HasCompactSupport (fun y => Φ (s,y)) :=
    .of_support_subset_isCompact (hb.image continuous_snd)
      (fun y hy => ⟨(s,y),subset_tsupport Φ hy,rfl⟩)
  exact ⟨hk.toSchwartzMap (hs.comp (contDiff_const.prodMk contDiff_id)),rfl⟩

def sectionConv (κ : Space d → ℝ) (Φ : ST d → ℂ) (z : ST d) :=
  cConv volume (fun y => Φ (z.1,y)) (complexify κ) z.2

theorem sectionConv_meas (hk : Measurable κ) (hm : Measurable Φ) :
    Measurable (sectionConv κ Φ) :=
  (((hm.comp (measurable_fst.fst.prodMk measurable_snd)).mul
    ((Complex.continuous_ofReal.measurable.comp hk).comp
      (measurable_fst.snd.sub measurable_snd))).stronglyMeasurable.integral_prod_right').measurable

theorem section_bound (A : A1 κ h f) (hs : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) :
    ∃ C : ℝ, ∀ s, power2 volume (fun y => sectionConv κ Φ (s,y)) ≤ ENNReal.ofReal C := by
  obtain ⟨b,ψ,hψ,hn,hb⟩ := space_envelope hs hc
  have hb' := rapid_schwartz ψ
  rw [hψ] at hb'
  let U (x) := ψ x * cConv volume ψ (complexify f) x
  have hi : Integrable U := by
    have hu := (cConv_test (rapid_schwartz ψ) A.c.kernel.ofReal ψ).integral_prod_left
    simp only [integral_const_mul] at hu
    exact hu
  refine ⟨∫ x, ‖U x‖, fun s => ?_⟩
  obtain ⟨φ,hφ⟩ := slice_schwartz hs hc s
  change power2 _ (cConv volume (fun y => Φ (s,y)) (complexify κ)) ≤ _
  rw [← hφ,schwartz_cov_energy A]
  apply ENNReal.ofReal_le_ofReal
  refine (Complex.re_le_norm _).trans (norm_integral_le_of_norm_le hi.norm ?_)
  have hle (y) : ‖φ y‖ ≤ b y := by rw [hφ]; exact hb s y
  filter_upwards [cConv_dominate hb' hn A.c.kernel A.pos hle] with x hx
  simp only [U,norm_mul,Complex.norm_conj,hψ,complexify,Complex.norm_real,
    Real.norm_of_nonneg (hn _)]
  exact mul_le_mul (hle x) hx (norm_nonneg _) (hn x)

theorem spacetimeTest (A : A1 κ h f) (hs : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) :
    MemLp (sectionConv κ Φ) 2 (base d) ∧
    power2 (base d) (sectionConv κ Φ) =
      ∫⁻ s, power2 volume (fun ξ => 𝓕 (fun y => Φ (s,y)) ξ * h ξ) ∂dt := by
  have hm := sectionConv_meas A.a.kernel.1 hs.continuous.measurable
  have he : power2 (base d) (sectionConv κ Φ) =
      ∫⁻ s, power2 volume (fun y => sectionConv κ Φ (s,y)) ∂dt :=
    lintegral_prod _ (hm.eNorm.pow_const _).aemeasurable
  refine ⟨(power2_finite hm.aestronglyMeasurable).mp ?_,he.trans ?_⟩
  · obtain ⟨C,hC⟩ := section_bound A hs hc
    have hb : IsCompact (tsupport Φ) := hc
    have ht := hb.image continuous_fst
    have ht' : dt (Prod.fst '' tsupport Φ) < ⊤ := by
      exact (Measure.restrict_le_self _).trans_lt ht.measure_lt_top
    rw [he]
    refine ne_top_of_le_ne_top (b := ∫⁻ s, (Prod.fst '' tsupport Φ).indicator
      (fun _ => ENNReal.ofReal C) s ∂dt) ?_ (lintegral_mono fun s => ?_)
    · rw [lintegral_indicator ht.measurableSet, setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht'.ne
    by_cases hx : s ∈ Prod.fst '' tsupport Φ
    · rw [indicator_of_mem hx]; exact hC s
    have hz (y) : Φ (s,y) = 0 := by
      by_contra hy
      exact hx ⟨(s,y),subset_tsupport Φ hy,rfl⟩
    simp [sectionConv,cConv,hz,power2]
  · refine lintegral_congr fun s => ?_
    obtain ⟨φ,hφ⟩ := slice_schwartz hs hc s
    have e := (A.a.test φ).energy
    rw [fourier_coe,hφ] at e
    exact e

end BJ2026
