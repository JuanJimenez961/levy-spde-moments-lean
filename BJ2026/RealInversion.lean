module

public import BJ2026.LinearVersion
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# A real measurable representative of a family of inverse spatial transforms
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open TopologicalSpace FourierTransform SchwartzMap
open scoped Topology ComplexConjugate
variable {d : ℕ} {F : ℝ → Space d → ℂ} {f g : Space d → ℂ}
local instance factTwo : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩

theorem WeakTransform.real_of_hermitian (h : WeakTransform f g) (hf : MemLp f 2)
    (hg : ∀ᵐ u ∂volume, g (-u) = conj (g u)) :
    ∀ᵐ x ∂volume, (↑(f x).re : ℂ) = f x := by
  have hi : MemLp (fun x => conj (f x)) 2 volume :=
    hf.mono (by exact (Complex.continuous_conj.comp_aestronglyMeasurable
      hf.aestronglyMeasurable)) (ae_of_all _ (fun x => by simp))
  suffices h' : (fun x => conj (f x)) =ᵐ[volume] f from
    h'.mono fun _ hx => Complex.conj_eq_iff_re.mp hx
  refine schwartz_unique (hi.locallyIntegrable (by norm_num)) h.left (fun φ => ?_)
  have e := congrArg (conj : ℂ → ℂ) (h.pair φ)
  simp only [← integral_conj,map_mul,starRingEnd_self_apply] at e
  rw [e,h.inverse,← integral_neg_eq_self]
  refine integral_congr_ae ?_
  filter_upwards [hg] with x hx
  rw [fourierInv_coe,fourier_coe,Real.fourierInv_eq_fourier_neg,hx,
    show conj (conj (g x)) = g x by simp]

theorem energy_iff (hm : Measurable f) : power2 volume f ≠ ∞ ↔ MemLp f 2 volume := by
  rw [power2_eq hm.aestronglyMeasurable,ENNReal.rpow_two]
  constructor
  · intro h
    exact lt_top_iff_ne_top.mpr (fun e => h (by rw [e]; simp))
  · intro h
    exact ENNReal.pow_ne_top (ne_of_lt h.eLpNorm_lt_top)

def freqDist (f : Space d → ℂ) (u : L2Space d) :=
  power2 volume (f - (u : Space d → ℂ))

theorem freqDist_eq (hf : MemLp f 2) (u : L2Space d) :
    freqDist f u = edist (hf.toLp _) u ^ 2 := by
  rw [freqDist,power2_eq (hf.sub (Lp.memLp _)).aestronglyMeasurable,ENNReal.rpow_two,Lp.edist_def,
    eLpNorm_congr_ae (hf.coeFn_toLp.sub EventuallyEq.rfl)]

theorem freqDist_meas (hm : Measurable (Function.uncurry F)) (u : L2Space d) :
    Measurable (fun t => freqDist (F t) u) := by
  exact Measurable.lintegral_prod_right' ((hm.sub
    ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)).eNorm.pow_const (2:ℝ))

theorem power2_meas (hm : Measurable (Function.uncurry F)) :
    Measurable (fun t => power2 volume (F t)) :=
  Measurable.lintegral_prod_right' (hm.eNorm.pow_const (2:ℝ))

def invTolerance (n : ℕ) := ((2:ℝ≥0∞)⁻¹)^n

theorem approx_freq (hm : Measurable (Function.uncurry F)) (n : ℕ) :
    ∃ j : ℝ → ℕ, Measurable j ∧ ∀ t, MemLp (F t) 2 →
      freqDist (F t) (denseSeq (L2Space d) (j t)) ≤ invTolerance n := by
  classical
  let Q (t : ℝ) (k : ℕ) := power2 volume (F t) ≠ ∞ →
    freqDist (F t) (denseSeq (L2Space d) k) ≤ invTolerance n
  have hQ (t : ℝ) : ∃ k, Q t k := by
    by_cases he : power2 volume (F t) ≠ ∞
    · have hf := (energy_iff (show Measurable (F t) from hm.comp measurable_prodMk_left)).mp he
      obtain ⟨k,hk⟩ := (denseRange_denseSeq (L2Space d)).exists_dist_lt (hf.toLp _)
        (show 0 < ((2:ℝ)⁻¹)^n by positivity)
      refine ⟨k,fun _ => ?_⟩
      rw [freqDist_eq hf,edist_dist]
      have h := ENNReal.ofReal_le_ofReal hk.le
      rw [ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat] at h
      have h1 : invTolerance n ≤ 1 := pow_le_one₀ zero_le (by norm_num)
      exact (pow_le_pow_left₀ zero_le h 2).trans (by rw [sq]; exact mul_le_of_le_one_right' h1)
    exact ⟨0,fun h => (he h).elim⟩
  refine ⟨fun t => Nat.find (hQ t),measurable_find hQ (fun k => ?_),fun t ht =>
    Nat.find_spec (hQ t) ((energy_iff (hm.comp measurable_prodMk_left)).mpr ht)⟩
  exact MeasurableSet.imp (measurableSet_eq_fun (power2_meas hm) measurable_const).compl
    (measurableSet_le (freqDist_meas hm _) measurable_const)

theorem WeakTransform.congr {u v : Space d → ℂ} (h : WeakTransform f g)
    (hf : f =ᵐ[volume] u) (hg : g =ᵐ[volume] v) : WeakTransform u v := by
  refine ⟨h.left.congr hf,h.right.congr hg,fun φ => ?_⟩
  exact (integral_congr_ae (EventuallyEq.rfl.mul hf.symm)).trans
    ((h.test φ).trans (integral_congr_ae (EventuallyEq.rfl.mul hg)))

theorem inverse_edist (u v : L2Space d) :
    power2 volume (⇑(𝓕⁻ u : L2Space d) - ⇑(𝓕⁻ v : L2Space d)) = edist u v ^ 2 := by
  rw [power2_eq ((Lp.memLp _).sub (Lp.memLp _)).aestronglyMeasurable,ENNReal.rpow_two,
    ← Lp.edist_def]
  exact congrArg (· ^ 2) ((Lp.fourierTransformₗᵢ (Space d) ℂ).symm.isometry.edist_eq _ _)

theorem tendsto_of_sq {u : ℕ → ℂ} {v : ℂ}
    (h : (∑' n, ‖v-u n‖ₑ ^ (2:ℝ)) ≠ ∞) : Tendsto u atTop (𝓝 v) := by
  have he := (ENNReal.tendsto_atTop_zero_of_tsum_ne_top h).ennrpow_const ((2:ℝ)⁻¹)
  simp only [← ENNReal.rpow_mul,mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0),ENNReal.rpow_one,
    ENNReal.zero_rpow_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)] at he
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Function.comp_def,← ofReal_norm,ENNReal.toReal_ofReal dist_nonneg,
    ENNReal.toReal_zero,← dist_eq_norm,dist_comm v] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp he

theorem inverse_approx_ae (u : L2Space d) (v : ℕ → L2Space d)
    (h : ∀ n, edist u (v n) ^ 2 ≤ invTolerance n) :
    ∀ᵐ x ∂volume, Tendsto (fun n => (𝓕⁻ (v n) : L2Space d) x) atTop
      (𝓝 ((𝓕⁻ u : L2Space d) x)) := by
  let F (n : ℕ) (x : Space d) :=
    ‖(𝓕⁻ u : L2Space d) x - (𝓕⁻ (v n) : L2Space d) x‖ₑ ^ (2:ℝ)
  have hm (n : ℕ) : Measurable (F n) := ((Lp.stronglyMeasurable _).measurable.sub
    (Lp.stronglyMeasurable _).measurable).eNorm.pow_const _
  have hi : (∫⁻ x, ∑' n, F n x) ≠ ∞ := by
    rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
    exact ne_top_of_le_ne_top (ENNReal.tsum_geometric_two.trans_ne (by norm_num))
      (tsum_le_tsum (fun n => (inverse_edist u (v n)).trans_le (h n)))
  filter_upwards [ae_lt_top (Measurable.tsum hm) hi] with x hx
  exact tendsto_of_sq hx.ne

/-- A single jointly measurable function represents all Hermitian L² sections.
Only those sections are used. The convergence on the product is never assumed. -/
theorem inverse_family (hm : Measurable (Function.uncurry F)) :
    ∃ D : ST d → ℝ, Measurable D ∧ ∀ t, MemLp (F t) 2 →
      (∀ᵐ u ∂volume, F t (-u) = conj (F t u)) →
      WeakTransform (fun x => (D (t,x) : ℂ)) (F t) := by
  choose j hj ha using approx_freq hm
  let v (t : ℝ) (n : ℕ) := denseSeq (L2Space d) (j n t)
  let D (n : ℕ) (z : ST d) := ((𝓕⁻ (v z.1 n) : L2Space d) z.2).re
  have hd (n : ℕ) : Measurable (D n) := by
    let Y (z : ℕ × Space d) := ((𝓕⁻ (denseSeq (L2Space d) z.1) : L2Space d) z.2).re
    have hy : Measurable Y := measurable_from_prod_countable_right fun i =>
      Complex.continuous_re.measurable.comp (Lp.stronglyMeasurable
        (𝓕⁻ (denseSeq (L2Space d) i) : L2Space d)).measurable
    exact hy.comp (((hj n).comp measurable_fst).prodMk measurable_snd)
  refine ⟨_,Measurable.limsup hd,fun t ht he => ?_⟩
  let u := ht.toLp (F t)
  have hi := WeakTransform.fromLp (𝓕⁻ u)
  rw [fourier_fourierInv_eq] at hi
  have hu := hi.congr EventuallyEq.rfl ht.coeFn_toLp
  refine hu.congr ?_ EventuallyEq.rfl
  have hdist (n : ℕ) : edist u (v t n) ^ 2 ≤ invTolerance n :=
    (freqDist_eq ht _).symm.trans_le (ha n t ht)
  filter_upwards [inverse_approx_ae u (v t) hdist, hu.real_of_hermitian (Lp.memLp _) he]
    with x hx he'
  have hl := (Complex.continuous_re.continuousAt.tendsto.comp hx).limsup_eq
  exact he'.symm.trans (congrArg Complex.ofReal hl.symm)

end BJ2026
