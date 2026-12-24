module

public import BJ2026.SpectralEnergy

/-!
# Lemma 2.5. Bounded Borel sets

A nonnegative smooth cutoff dominates the indicator and provides an
integrable L² majorant without any boundary regularity of the set.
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
variable {κ : Space d → ℝ} {h F G : Space d → ℂ}

theorem Rapid.mono {μ : Measure (Space d)} (hf : Rapid μ F) (hg : Measurable G)
    (h : ∀ x, ‖G x‖ ≤ ‖F x‖) : Rapid μ G := by
  refine ⟨hg,fun n => (hf.weight n).mono'
    ((wt_continuous _).measurable.mul hg.norm).aestronglyMeasurable ?_⟩
  filter_upwards with x
  change ‖wt n x * ‖G x‖‖ ≤ wt n x * ‖F x‖
  rw [Real.norm_of_nonneg (mul_nonneg (wt_pos _ _).le (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (h x) (wt_pos n x).le

theorem nonneg_cutoff {D : Set (Space d)} (hD : Bornology.IsBounded D) :
    ∃ b : Space d → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      (∀ y, 0 ≤ b y) ∧ ∀ y ∈ D, b y = 1 := by
  obtain ⟨R,hR⟩ := hD.subset_closedBall 0
  let b : ContDiffBump (0 : Space d) :=
    ⟨max R 1,max R 1 + 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),lt_add_one _⟩
  exact ⟨b,b.contDiff,b.hasCompactSupport,fun _ => b.nonneg,fun y hy =>
    b.one_of_mem_closedBall (Metric.closedBall_subset_closedBall (le_max_left _ _) (hR hy))⟩

theorem real_cutoff {D : Set (Space d)} (hD : Bornology.IsBounded D) :
    ∃ b : Space d → ℝ, ∃ φ : 𝓢(Space d,ℂ), (⇑φ = complexify b) ∧
      (∀ y, 0 ≤ b y) ∧ ∀ y ∈ D, b y = 1 := by
  obtain ⟨b,hb,hc,hp,he⟩ := nonneg_cutoff hD
  exact ⟨b,postcompCLM Complex.ofRealCLM (hc.toSchwartzMap hb),rfl,hp,he⟩

theorem cConv_dominate {μ : Measure (Space d)} [SFinite μ]
    {b : Space d → ℝ} (hb : Rapid μ (complexify b)) (hn : ∀ y, 0 ≤ b y)
    (hk : tempered κ) (hp : ∀ y, 0 ≤ κ y)
    (hu : ∀ y, ‖F y‖ ≤ b y) :
    ∀ᵐ w ∂volume, ‖cConv μ F (complexify κ) w‖ ≤ ‖cConv μ (complexify b) (complexify κ) w‖ := by
  filter_upwards [cConv_ae hb hk.ofReal] with w hw
  have ha : Integrable (fun y => b y * κ (w-y)) μ := by
    simpa [complexify, Real.norm_of_nonneg (hn _),Real.norm_of_nonneg (hp _)] using hw.norm
  rw [cConv_real,complexify,Complex.norm_real,Real.norm_of_nonneg
    (show 0 ≤ spConv κ μ b w from integral_nonneg fun y => mul_nonneg (hn _) (hp _))]
  refine norm_integral_le_of_norm_le ha ?_
  filter_upwards with y
  simp only [norm_mul,complexify,Complex.norm_real,Real.norm_of_nonneg (hp _)]
  exact mul_le_mul_of_nonneg_right (hu y) (hp _)

/-- Lemma 2.5. No continuity of the boundary of D is assumed. -/
theorem indicatorConvolution (a : SpectralPair κ h) (b : tempered (fun ξ => ‖h ξ‖ ^ 2))
    (hp : ∀ y, 0 ≤ κ y) {D : Set (Space d)} (hm : MeasurableSet D) (hd : Bornology.IsBounded D) :
    let F := D.indicator (fun _ => (1:ℂ))
    ∃ (hf : MemLp (cConv volume F (complexify κ)) 2)
      (hg : MemLp (fun ξ => 𝓕 F ξ * h ξ) 2), 𝓕 (hf.toLp _) = hg.toLp _ := by
  intro F
  obtain ⟨u,φ,hφ,hn,he⟩ := real_cutoff hd
  have hu := rapid_schwartz φ
  obtain ⟨hs,-⟩ := schwartzConvolution a b φ
  rw [hφ] at hu hs
  have hf : Measurable F := measurable_const.indicator hm
  have hb (y) : ‖F y‖ ≤ u y := by
    by_cases hy : y ∈ D
    · simp [F,hy,he y hy]
    simpa [F,hy] using hn y
  have hr := hu.mono hf (fun y => by
    simpa [complexify,Real.norm_of_nonneg (hn _)] using hb y)
  have e := a.eq.conv a.kernel.ofReal a.symbol hr
  rw [massFT_volume] at e
  have hi := hs.mono e.left.aestronglyMeasurable (cConv_dominate hu hn a.kernel hp hb)
  exact ⟨hi,e.memLp.mp hi,e.plancherel _ _⟩

end BJ2026
