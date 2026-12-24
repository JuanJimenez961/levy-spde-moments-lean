module

public import BJ2026.DualSlice
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Continuity of translations in L²

The second coordinate only needs a measurable space. In particular we
do not give the sample space any auxiliary topology.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology RealInnerProductSpace
variable {X A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    {μ : Measure A} {u : A → ℝ}

theorem moment_norm (hu : MemLp u 2 μ) :
    moment μ 2 u = ENNReal.ofReal (‖hu.toLp u‖^2) := by
  rw [norm_toLp_sq,ENNReal.ofReal_toReal
    ((moment_two_iff hu.aestronglyMeasurable.aemeasurable).mpr hu)]

theorem tendsto_toLp {ι : Type*} {l : Filter ι} {F : ι → A → ℝ} {f : A → ℝ}
    (hF : ∀ i, MemLp (F i) 2 μ) (hf : MemLp f 2 μ)
    (ht : Tendsto (fun i => moment μ 2 (F i - f)) l (𝓝 0)) :
    Tendsto (fun i => (hF i).toLp _) l (𝓝 (hf.toLp _)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ∞)).comp ht
  simpa only [Function.comp_def,ENNReal.toReal_zero,Real.sqrt_zero,← norm_toLp_sq
    ((hF _).sub hf),fun i => MemLp.toLp_sub (hF i) hf,Real.sqrt_sq (norm_nonneg _)] using he.sqrt

variable [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} [ν.IsAddRightInvariant]

def shiftLp (f : Lp ℝ 2 ν) (v : X) :=
  Lp.compMeasurePreserving _ (measurePreserving_add_right ν v) f

theorem shiftLp_continuous [ν.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ν]
    (f : Lp ℝ 2 ν) : Continuous (shiftLp f) := by
  let T : X → C(X,X) := fun v => ⟨fun x => x + v,continuous_id.add continuous_const⟩
  have ht : Continuous T := ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_snd.add continuous_fst)
  exact (continuous_const (y := f)).compMeasurePreservingLp ht
    (fun v => measurePreserving_add_right ν v) (by simp)

theorem shiftLp_zero (f : Lp ℝ 2 ν) : shiftLp f 0 = f := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right ν 0)).trans ?_
  exact ae_of_all _ fun x => by simp

theorem shiftLp_apply {f : X → ℝ} (hf : MemLp f 2 ν) (v : X) :
    ⇑(shiftLp (hf.toLp _) v) =ᵐ[ν] fun x => f (x+v) :=
  (Lp.coeFn_compMeasurePreserving _ (measurePreserving_add_right ν v)).trans
    ((measurePreserving_add_right ν v).quasiMeasurePreserving.ae hf.coeFn_toLp)

theorem shift_moment {f : X → ℝ} (hf : MemLp f 2 ν) (v : X) :
    moment ν 2 (fun x => f (x+v) - f x) =
      ENNReal.ofReal (‖shiftLp (hf.toLp _) v - hf.toLp _‖^2) := by
  have hv : MemLp (fun x => f (x+v)) 2 ν :=
    hf.comp_measurePreserving (measurePreserving_add_right ν v)
  have he : hv.toLp _ = shiftLp (hf.toLp _) v := Lp.ext
    (hv.coeFn_toLp.trans (shiftLp_apply hf v).symm)
  rw [← he,← MemLp.toLp_sub,← moment_norm]
  rfl

theorem shift_moment_zero [ν.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ν]
    {f : X → ℝ} (hf : MemLp f 2 ν) :
    Tendsto (fun v => moment ν 2 (fun x => f (x+v) - f x)) (𝓝 0) (𝓝 0) := by
  simp_rw [shift_moment hf]
  have e := ENNReal.tendsto_ofReal (((shiftLp_continuous (hf.toLp _)).continuousAt.sub
    (continuousAt_const (y := hf.toLp _) (x := (0:X)))).norm.pow 2)
  simpa [shiftLp_zero] using e

theorem shift_moment_le {f : X → ℝ} (hf : MemLp f 2 ν) (v : X) :
    moment ν 2 (fun x => f (x+v) - f x) ≤ 4 * moment ν 2 f := by
  rw [shift_moment hf,moment_norm hf]
  have he := norm_sub_le (shiftLp (hf.toLp _) v) (hf.toLp _)
  have h : ‖shiftLp (hf.toLp _) v‖ = ‖hf.toLp _‖ := Lp.norm_compMeasurePreserving _ _
  rw [h] at he
  have ht := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [show (‖hf.toLp _‖ + ‖hf.toLp _‖)^2 = 4 * ‖hf.toLp _‖^2 by ring] at ht
  simpa [ENNReal.ofReal_mul] using ENNReal.ofReal_le_ofReal ht

variable [ν.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ν] [SFinite ν]
    {P : Measure Ω} [SFinite P] {G : X × Ω → ℝ}

def shiftFirst (v : X) (p : X × Ω) := (p.1+v,p.2)

omit [ν.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ν] in
theorem shiftFirst_preserving (ν : Measure X) [ν.IsAddRightInvariant] [SFinite ν]
    (P : Measure Ω) [SFinite P] (v : X) : MeasurePreserving (shiftFirst v) (ν.prod P) (ν.prod P) :=
  (measurePreserving_add_right ν v).prod (MeasurePreserving.id P)

omit [ν.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ν]
    [NormedAddCommGroup X] [BorelSpace X] [ν.IsAddRightInvariant] in
theorem moment_omega (hm : Measurable G) :
    moment (ν.prod P) 2 G = ∫⁻ ω, moment ν 2 (fun x => G (x,ω)) ∂P :=
  lintegral_prod_symm _ (hm.eNorm.pow_const _).aemeasurable

omit [ν.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ν]
    [NormedAddCommGroup X] [BorelSpace X] in
theorem moment_omega_meas (hm : Measurable G) (ν : Measure X) [SFinite ν] :
    Measurable (fun ω => moment ν 2 (fun x => G (x,ω))) :=
  (hm.eNorm.pow_const (2:ℝ)).lintegral_prod_left'

theorem shift_first_zero (hm : Measurable G) (hg : MemLp G 2 (ν.prod P)) :
    Tendsto (fun v : X => moment (ν.prod P) 2 (G ∘ shiftFirst v - G)) (𝓝 0) (𝓝 0) := by
  have hf (v : X) : Measurable (G ∘ shiftFirst v - G) :=
    (hm.comp (shiftFirst_preserving ν P v).measurable).sub hm
  have hi : ∀ᵐ ω ∂P, MemLp (fun x => G (x,ω)) 2 ν := by
    filter_upwards [hg.integrable_sq.prod_left_ae] with ω hω
    have hu : Measurable (fun x => G (x,ω)) := hm.comp measurable_prodMk_right
    exact (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr hω
  have hM : (∫⁻ ω, 4 * moment ν 2 (fun x => G (x,ω)) ∂P) ≠ ∞ := by
    rw [lintegral_const_mul' _ _ (by norm_num),← moment_omega hm]
    exact ENNReal.mul_ne_top (by norm_num) ((moment_two_iff hm.aemeasurable).mpr hg)
  simp_rw [fun v => moment_omega (ν := ν) (P := P) (hf v)]
  rw [show (𝓝 (0:ℝ≥0∞)) = 𝓝 (∫⁻ _ : Ω, (0:ℝ≥0∞) ∂P) by simp]
  refine tendsto_lintegral_filter_of_dominated_convergence _ ?_ ?_ hM ?_
  · exact Eventually.of_forall fun v => moment_omega_meas (hf v) ν
  · filter_upwards with v
    filter_upwards [hi] with ω hω
    simp only [Pi.sub_apply,Function.comp_apply,shiftFirst]
    exact shift_moment_le hω v
  · filter_upwards [hi] with ω hω
    simp only [Pi.sub_apply,Function.comp_apply,shiftFirst]
    simpa only using shift_moment_zero hω

theorem shift_first_L2 (hm : Measurable G) (hg : MemLp G 2 (ν.prod P)) :
    Tendsto (fun v : X => (hg.comp_measurePreserving (shiftFirst_preserving ν P v)).toLp _)
      (𝓝 0) (𝓝 (hg.toLp G)) :=
  tendsto_toLp _ hg (shift_first_zero hm hg)

end BJ2026
