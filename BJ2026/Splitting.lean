module

public import BJ2026.OneAtom
public import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Splitting off a finite-intensity window

A characteristic-function proof of the convolution identity required
by Theorem 2.2. Only equality of the laws of the sums is used below.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal Topology
noncomputable section
namespace BJ2026

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ξ : Noise d P) {A W : Set (Marks d)} {f : Marks d → ℝ}

theorem rawOn_phase (hW : MeasurableSet W) (hw : ξ.intensity W ≠ ∞)
    (hf : Measurable f) (hi : ∀ᵐ ω ∂P, IntegrableOn f W (ξ.N ω)) (u : ℝ) :
    (∫ ω, phase u (rawOn ξ W f ω) ∂P) =
      Complex.exp (∫ z in W, phase u (f z) - 1 ∂ξ.intensity) := by
  have he := positivePart_intensity ξ W
  rw [← setIntegral_congr_set he, ← ξ.phase_window (positivePart_meas hW)
    (fun _ h => h.2) ((measure_congr he).trans_ne hw) hf
    (hi.mono fun _ h => h.mono_set inter_subset_left)]
  apply integral_congr_ae
  filter_upwards [positivePart_sample ξ W] with ω h
  rw [setIntegral_congr_set h]
  rfl

theorem rawOn_split_phase (hW : MeasurableSet W) (hw : ξ.intensity W ≠ ∞)
    (hA : MeasurableSet A) (hs : A ⊆ W) (hf : Measurable f)
    (hi : ∀ᵐ ω ∂P, IntegrableOn f W (ξ.N ω)) (u c : ℝ) :
    (∫ ω, phase u (rawOn ξ W f ω - c) ∂P) =
      (∫ ω, phase u (rawOn ξ W f ω - c - rawOn ξ A f ω) ∂P) *
        ∫ ω, phase u (rawOn ξ A f ω) ∂P := by
  have hx : (∫ ω, phase u (rawOn ξ W f ω - c - rawOn ξ A f ω) ∂P) =
      ∫ ω, phase u (rawOn ξ (W \ A) f ω - c) ∂P := by
    apply integral_congr_ae
    filter_upwards [hi] with ω h
    unfold rawOn
    rw [setIntegral_sdiff hA h hs, sub_right_comm]
  have hg : IntegrableOn (fun z => phase u (f z) - 1) W ξ.intensity := by
    let _ : IsFiniteMeasure (ξ.intensity.restrict W) :=
      ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
    apply (integrable_const (μ := ξ.intensity.restrict W) (2 : ℝ)).mono'
      (((phase_continuous u).measurable.comp hf).sub measurable_const).aestronglyMeasurable
    refine ae_of_all _ fun z => (norm_sub_le _ _).trans ?_
    norm_num
  rw [hx]
  simp only [phase_sub]
  rw [integral_mul_const, integral_mul_const,
    rawOn_phase ξ hW hw hf hi,
    rawOn_phase ξ (hW.diff hA) (ne_top_of_le_ne_top hw (measure_mono sdiff_subset))
      hf (hi.mono fun _ h => h.mono_set sdiff_subset),
    rawOn_phase ξ hA (ne_top_of_le_ne_top hw (measure_mono hs))
      hf (hi.mono fun _ h => h.mono_set hs),
    setIntegral_sdiff hA hg hs, mul_right_comm _ (Complex.exp (-_)), ← Complex.exp_add (_ - _),
    sub_add_cancel]

theorem active_large {α : Type*} (g : α → ℝ) : activeMarks g 0 = large g := by
  ext z
  simp [activeMarks, large, Real.eNorm_eq_ofReal_abs, ENNReal.one_lt_ofReal]

theorem active_inclusion {α : Type*} (g : α → ℝ) (n : ℕ) :
    large g ⊆ activeMarks g n := by
  rw [← active_large]
  intro z hz
  change 1 / ((n : ℝ) + 1) < |g z|
  have h : 1 < |g z| := by simpa [activeMarks] using hz
  exact lt_of_le_of_lt (div_le_self (by norm_num) (by simp)) h

theorem charFun_phase {X : Ω → ℝ} (hX : AEMeasurable X P) (u : ℝ) :
    charFun (P.map X) u = ∫ ω, phase u (X ω) ∂P := by
  rw [charFun_apply_real, integral_map hX (by fun_prop)]
  simp only [phase, Complex.ofReal_mul, mul_comm (u : ℂ)]

/-- Pass from the truncated laws to the law of the integral. -/
theorem conv_of_split {X : ℕ → Ω → ℝ} {I Y : Ω → ℝ} [IsProbabilityMeasure P]
    (hm : ∀ n, AEMeasurable (X n) P) (hi : AEMeasurable I P) (hy : AEMeasurable Y P)
    (hl : TendstoInMeasure P X atTop I)
    (hsplit : ∀ n u, (∫ ω, phase u (X n ω) ∂P) =
      (∫ ω, phase u (X n ω - Y ω) ∂P) * ∫ ω, phase u (Y ω) ∂P) :
    P.map I = P.map (I - Y) ∗ P.map Y := by
  obtain ⟨v, _, hv⟩ := hl.exists_seq_tendsto_ae
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_conv, charFun_phase hi, charFun_phase (hi.sub hy), charFun_phase hy]
  have ht := phase_limit (X := fun n => X (v n)) (fun n => hm (v n)) hv u
  have hs := phase_limit (X := fun n ω => X (v n) ω - Y ω) (Y := I - Y)
    (fun n => (hm (v n)).sub hy)
    (hv.mono fun ω h => h.sub tendsto_const_nhds) u
  exact tendsto_nhds_unique (ht.congr' (Eventually.of_forall fun n => hsplit (v n) u))
    (hs.mul tendsto_const_nhds)


/-- In the deterministic case the raw large jumps split off as a
convolution factor. The left factor includes the full compensator. -/
theorem splitLargeJumps {I : Ω → ℝ} (hf : Measurable f)
    (h₂ : moment ξ.intensity 2 f ≠ ∞)
    (hp : ξ.RealPredictable (fun _ => f))
    (hi : ξ.CompensatedL2 (fun _ => f) I) :
    AEMeasurable (rawOn ξ (large f) f) P ∧
      P.map I = P.map (I - rawOn ξ (large f) f) ∗ P.map (rawOn ξ (large f) f) := by
  let _ := ξ.isProbability
  let R : MarkField d Ω := fun _ => f
  have hfin : (∫⁻ ω, ∫⁻ z, ‖R ω z‖ₑ ^ (2 : ℝ) ∂ξ.intensity ∂P) ≠ ∞ := by
    simpa only [R,lintegral_const,measure_univ,mul_one] using
      (show (∫⁻ z, ‖f z‖ₑ ^ (2:ℝ) ∂ξ.intensity) ≠ ∞ from h₂)
  have hj (n : ℕ) := retain_first_finite (by norm_num : (1:ℝ) ≤ 2) n hfin
  have hab (n : ℕ) (ω : Ω) : retain R n ω = (activeMarks f n).indicator f := by
    funext z
    simp [activeMarks, indicator, retain, R, above]
  have ha (n : ℕ) : ∀ᵐ ω ∂P, IntegrableOn f (activeMarks f n) (ξ.N ω) := by
    filter_upwards [(hp.truncate n).integrable_sample (hj n)] with ω hw
    rw [← integrable_indicator_iff (activeMarks_measurable hf n), ← hab n ω]
    exact hw
  have hy : AEMeasurable (rawOn ξ (large f) f) P := by
    refine ((hp.truncate 0).sample_meas ((hp.truncate 0).integrable_sample (hj 0))).congr ?_
    filter_upwards with ω
    change (∫ a, retain R 0 ω a ∂ξ.N ω) = _
    rw [hab, integral_indicator (activeMarks_measurable hf _), active_large]
    rfl
  have hm (n : ℕ) := ξ.centered_aemeasurable (hp.truncate n) (hj n)
  refine ⟨hy, conv_of_split hm hi.1 hy (hi.converges hp hfin) ?_⟩
  intro n u
  have hn : ξ.intensity (activeMarks f n) ≠ ∞ := by
    refine activeMarks_finite hf (ne_top_of_le_ne_top h₂ ?_) n
    exact lintegral_mono fun _ =>
      ENNReal.rpow_le_rpow (min_le_right _ _) (by norm_num)
  have hc (ω : Ω) : ξ.centered (retain (fun _ => f) n) ω =
      rawOn ξ (activeMarks f n) f ω - ∫ z in activeMarks f n, f z ∂ξ.intensity := by
    change ξ.centered (retain R n) ω = _
    rw [centered, hab, integral_indicator (activeMarks_measurable hf n),
      integral_indicator (activeMarks_measurable hf n)]
    rfl
  simp_rw [hc]
  exact rawOn_split_phase ξ (activeMarks_measurable hf n) hn (measurable_large hf)
    (active_inclusion f n) hf (ha n) _ _

end BJ2026
