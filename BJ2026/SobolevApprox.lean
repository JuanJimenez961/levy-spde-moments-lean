module

public import BJ2026.SchwartzPotential

/-!
# Smooth approximation in a weighted frequency space and convergence of inverse transforms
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

theorem smooth_weighted {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞) {v : Space d → E}
    (hv : MemLp v p (sobolevMeasure d)) :
    ∃ u : ℕ → 𝓢(Space d,E), (∀ n, MemLp ⇑(u n) p (sobolevMeasure d)) ∧
      Tendsto (fun n => eLpNorm (⇑(u n) - v) p volume) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm ⇑(u n) p (sobolevMeasure d)) atTop
        (𝓝 (eLpNorm v p (sobolevMeasure d))) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  choose w hc hs he using fun n : ℕ => hv.exist_eLpNorm_sub_le ht hp
    (show 0 < 1 / ((n:ℝ)+1) by positivity)
  have hm (n) : MemLp (w n) p (sobolevMeasure d) :=
    (hs n).continuous.memLp_of_hasCompactSupport (hc n)
  have hl : Tendsto (fun n => eLpNorm (w n - v) p (sobolevMeasure d)) atTop (𝓝 0) := by
    have h₀ := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [ENNReal.ofReal_zero] at h₀
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₀
      (fun _ => zero_le) fun n => (eLpNorm_sub_comm _ _ _ _).trans_le (he n)
  have ht' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' w hm v hv).mpr hl
  refine ⟨fun n => (hc n).toSchwartzMap (hs n),hm,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => zero_le) fun n => eLpNorm_mono_measure (w n - v) (le_sobolevMeasure d)
  · simpa only [Lp.eNorm_toLp] using! ht'.eNorm

theorem schwartz_inverse_weak (u : 𝓢(Space d,ℂ)) :
    WeakTransform ⇑(𝓕⁻ u : 𝓢(Space d,ℂ)) u := by
  have he := ft_weak ((𝓕⁻ u : 𝓢(Space d,ℂ)).integrable (μ := volume))
  rwa [← fourier_coe,fourier_fourierInv_eq] at he

theorem inverse_convergence (T : SobolevTest k ψ) (u : ℕ → 𝓢(Space d,ℂ))
    (hl : Tendsto (fun n => eLpNorm (⇑(u n) - ψ) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (⇑(𝓕⁻ (u n) : 𝓢(Space d,ℂ)) - complexify k) 2 volume)
      atTop (𝓝 0) := by
  have hm (n) := (u n).memLp 2 (volume : Measure (Space d))
  have hv := T.freqLp.mono_measure (le_sobolevMeasure d)
  have hp (n) := (𝓕⁻ (u n) : 𝓢(Space d,ℂ)).memLp 2 (volume : Measure (Space d))
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hm ψ hv).mpr hl
  have hs := (Lp.fourierTransformₗᵢ (Space d) ℂ).symm.continuous.continuousAt.tendsto.comp ht
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hp _ T.physLp).mp
  have he n : (hm n).toLp _ = 𝓕 ((hp n).toLp _) :=
    ((schwartz_inverse_weak (u n)).plancherel (hp n) (hm n)).symm
  change Tendsto (fun n => 𝓕⁻ ((hm n).toLp _) : ℕ → L2Space d) atTop
    (𝓝 (𝓕⁻ (hv.toLp _) : L2Space d)) at hs
  simpa only [he,← T.transform.plancherel T.physLp hv,fourierInv_fourier_eq] using hs

theorem potential_fatou (hf : Measurable f) (u : ℕ → Space d → ℂ) (hm : ∀ n, Measurable (u n))
    (ht : ∀ᵐ x ∂volume, Tendsto (fun n => u n x) atTop (𝓝 (φ x))) :
    potentialEnergy f φ ≤ liminf (fun n => potentialEnergy f (u n)) atTop := by
  unfold potentialEnergy
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le
    (f := fun n x => ENNReal.ofReal (f x) * ‖u n x‖ₑ ^ (2:ℝ))
    (fun n => hf.ennreal_ofReal.mul ((hm n).eNorm.pow_const (2:ℝ))))
  filter_upwards [ht] with x hx
  exact (ENNReal.Tendsto.const_mul (hx.eNorm.ennrpow_const (2:ℝ))
    (Or.inr ENNReal.ofReal_ne_top)).liminf_eq.ge

theorem SobolevTest.potential_bound (T : SobolevTest k ψ) (A : A1 κ h f)
    (S : SymmetricStep (greenMeasure d) (greenJump h)) :
    potentialEnergy f (complexify k) ≤ rho h * sobolevEnergy ψ := by
  obtain ⟨u,hu,hl,hv⟩ := smooth_weighted (by norm_num) (by simp) T.freqLp
  obtain ⟨j,hj,hx⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
    (inverse_convergence T u hl)).exists_seq_tendsto_ae
  refine (potential_fatou A.c.kernel.1 (fun n => ⇑(𝓕⁻ (u (j n)) : 𝓢(Space d,ℂ)))
    (fun n => (𝓕⁻ (u (j n)) : 𝓢(Space d,ℂ)).continuous.measurable) hx).trans ?_
  have ht : Tendsto (fun n => sobolevEnergy (u n)) atTop (𝓝 (sobolevEnergy ψ)) := by
    have he (n) := power2_eq (hu n).aestronglyMeasurable
    simp only [sobolevEnergy,power2_eq T.freq.aestronglyMeasurable,he]
    exact hv.ennrpow_const _
  have hr : rho h ≠ ∞ := S.rayleigh_finite
  refine (liminf_le_liminf (Eventually.of_forall fun n =>
    potential_schwartz_bound A S (u (j n)) ((power2_finite
      (hu (j n)).aestronglyMeasurable).mpr (hu (j n))))).trans_eq ?_
  exact (ENNReal.Tendsto.const_mul (ht.comp hj.tendsto_atTop) (Or.inr hr)).liminf_eq

theorem SobolevTest.potential_finite (T : SobolevTest k ψ) (A : A1 κ h f)
    (S : SymmetricStep (greenMeasure d) (greenJump h)) :
    potentialEnergy f (complexify k) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top S.rayleigh_finite T.finite) (T.potential_bound A S)

end BJ2026
