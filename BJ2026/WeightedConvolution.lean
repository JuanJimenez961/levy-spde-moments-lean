module

public import BJ2026.Rapid

/-!
# Absolute convergence of distributional convolutions

The polynomial moments transfer the decay of the Schwartz test from w
to w − y. This gives the Fubini hypothesis even for singular measures.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ}


variable {μ : Measure (Space d)} [SFinite μ] {F k h : Space d → ℂ}

theorem cConv_weight (hF : Rapid μ F) (hk : tempered k) :
    ∃ n, Integrable (fun p : Space d × Space d => ‖F p.2 * k (p.1-p.2)‖ / wt n p.1)
      (volume.prod μ) := by
  obtain ⟨n,hi⟩ := hk.weight
  have hwm := (wt_continuous (d := d) n).measurable
  have hmf := hF.meas
  have hu := integrable_roll (hk.1.norm.div hwm) (hwm.mul hmf.norm) hi (hF.weight n)
  have hm : Measurable (fun p : Space d × Space d => ‖F p.2 * k (p.1-p.2)‖ / wt n p.1) :=
    ((hmf.comp measurable_snd).mul (hk.1.comp (measurable_fst.sub
      measurable_snd))).norm.div (hwm.comp measurable_fst)
  refine ⟨n,hu.mono' hm.aestronglyMeasurable ?_⟩
  filter_upwards with ⟨w,y⟩
  change ‖‖F y * k (w-y)‖ / wt n w‖ ≤ ‖k (w-y)‖ / wt n (w-y) * (wt n y * ‖F y‖)
  rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (wt_pos _ _).le),norm_mul,
    div_mul_eq_mul_div,div_le_div_iff₀ (wt_pos _ _) (wt_pos _ _)]
  convert mul_le_mul_of_nonneg_left (wt_sub n w y)
    (mul_nonneg (norm_nonneg (F y)) (norm_nonneg (k (w-y)))) using 1
  ring

theorem cConv_local (hF : Rapid μ F) (hk : tempered k) :
    LocallyIntegrable (cConv μ F k) volume := by
  obtain ⟨n,hi⟩ := cConv_weight hF hk
  have hl := hi.integral_prod_left.locallyIntegrable.mul_continuous (wt_continuous n)
  apply hl.mono (cConv_meas hF.meas hk.1).aestronglyMeasurable
  filter_upwards with w
  change ‖∫ y, F y * k (w-y) ∂μ‖ ≤ ‖(∫ y, ‖F y * k (w-y)‖ / wt n w ∂μ) * wt n w‖
  rw [integral_div,div_mul_cancel₀ _ (wt_pos _ _).ne']
  exact (norm_integral_le_integral_norm _).trans (Real.le_norm_self _)

theorem cConv_ae (hF : Rapid μ F) (hk : tempered k) :
    ∀ᵐ w ∂volume, Integrable (fun y => F y * k (w-y)) μ := by
  obtain ⟨n,hi⟩ := cConv_weight hF hk
  filter_upwards [hi.prod_right_ae] with w hw
  refine (hw.mul_const (wt n w)).mono' (hF.meas.mul (hk.1.comp
    (measurable_const.sub measurable_id))).aestronglyMeasurable ?_
  filter_upwards with y
  simp [div_mul_cancel₀ _ (wt_pos n w).ne']

theorem cConv_test (hF : Rapid μ F) (hk : tempered k) (φ : 𝓢(Space d,ℂ)) :
    Integrable (fun p : Space d × Space d => φ p.1 * (F p.2 * k (p.1-p.2)))
      (volume.prod μ) := by
  obtain ⟨n,hi⟩ := cConv_weight hF hk
  obtain ⟨C,_,hc⟩ := schwartz_weight φ n
  have hm : Measurable (fun p : Space d × Space d => φ p.1 * (F p.2 * k (p.1-p.2))) :=
    (φ.continuous.measurable.comp measurable_fst).mul ((hF.meas.comp measurable_snd).mul
      (hk.1.comp (measurable_fst.sub measurable_snd)))
  apply (hi.mul_const C).mono' hm.aestronglyMeasurable
  filter_upwards with ⟨w,y⟩
  change ‖φ w * (F y * k (w-y))‖ ≤ ‖F y * k (w-y)‖ / wt n w * C
  rw [norm_mul,div_mul_eq_mul_div,le_div_iff₀ (wt_pos _ _)]
  convert mul_le_mul_of_nonneg_left (hc w) (norm_nonneg (F y * k (w-y))) using 1
  ring

omit [SFinite μ] in
theorem massFT_test (hF : Rapid μ F) (hh : tempered h) (φ : 𝓢(Space d,ℂ)) :
    Integrable (fun p : Space d × Space d => F p.1 * (phase p.1 p.2 * φ p.2 * h p.2))
      (μ.prod volume) := by
  have hm : Measurable (fun p : Space d × Space d =>
      F p.1 * (phase p.1 p.2 * φ p.2 * h p.2)) :=
    (hF.meas.comp measurable_fst).mul ((phase_continuous.measurable.mul
      (φ.continuous.measurable.comp measurable_snd)).mul (hh.1.comp measurable_snd))
  apply (hF.integrable.mul_prod (hh.mul_test φ)).mono hm.aestronglyMeasurable
  filter_upwards with p
  simp [mul_comm]

theorem massFT_local (hF : Rapid μ F) (hh : tempered h) :
    LocallyIntegrable (fun ξ => massFT μ F ξ * h ξ) volume := by
  let C := ∫ y, ‖F y‖ ∂μ
  have hi := hh.local.mul_continuous (continuous_const (y := (C : ℂ)))
  apply hi.mono ((massFT_meas hF.meas).mul hh.1).aestronglyMeasurable
  filter_upwards with ξ
  change ‖massFT μ F ξ * h ξ‖ ≤ ‖h ξ * (C : ℂ)‖
  rw [norm_mul,norm_mul,Complex.norm_real,mul_comm]
  exact mul_le_mul_of_nonneg_left ((massFT_norm_le μ F ξ).trans (Real.le_norm_self _))
    (norm_nonneg _)

/-- The distributional convolution identity, including measures without densities. -/
theorem WeakTransform.conv (e : WeakTransform k h) (hk : tempered k) (hh : tempered h)
    (hF : Rapid μ F) :
    WeakTransform (cConv μ F k) (fun ξ => massFT μ F ξ * h ξ) := by
  refine ⟨cConv_local hF hk,massFT_local hF hh,fun φ => ?_⟩
  calc
    _ = ∫ y, ∫ w, 𝓕 φ w * (F y * k (w-y)) ∂volume ∂μ := by
      simp only [cConv,← integral_const_mul]
      exact integral_integral_swap (f := fun w y => 𝓕 φ w * (F y * k (w-y)))
        (cConv_test hF hk (𝓕 φ))
    _ = ∫ y, ∫ ξ, F y * (phase y ξ * φ ξ * h ξ) ∂volume ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [mul_left_comm (𝓕 φ _) (F y),integral_const_mul,e.shift]
    _ = ∫ ξ, ∫ y, F y * (phase y ξ * φ ξ * h ξ) ∂μ ∂volume :=
      integral_integral_swap (f := fun y ξ => F y * (phase y ξ * φ ξ * h ξ))
        (massFT_test hF hh φ)
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      simp only [massFT,← integral_mul_const,← integral_const_mul]
      congr 1
      ext1
      ring

end BJ2026
