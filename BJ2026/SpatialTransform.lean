module

public import BJ2026.ComplexWhite

/-!
# Jointly measurable inverse spatial transforms for general complex L² data
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped ComplexConjugate
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {f g : ST d → ℝ} {u v : ST d → ℂ} {X Y : Ω → ℝ} {Z W : Ω → ℂ}
open TopologicalSpace FourierTransform SchwartzMap
open scoped Topology ContDiff
variable {a b : ST d → ℂ} {κ k : Space d → ℝ} {h : Space d → ℂ}
  {F : ℝ → Space d → ℂ}

/-- Partial Fourier transform, in the sense of distributions on the spatial sections. -/
def SpatialTransform (u v : ST d → ℂ) :=
  ∀ᵐ t ∂dt, WeakTransform (fun y => u (t,y)) (fun x => v (t,x))

theorem spatial_square (hm : Measurable u) :
    power2 (base d) u = ∫⁻ s, power2 volume (fun x => u (s,x)) ∂dt :=
  lintegral_prod _ (hm.eNorm.pow_const _).aemeasurable

theorem spatial_square_ae (hm : Measurable u) (hu : MemLp u 2 (base d)) :
    ∀ᵐ t ∂dt, MemLp (fun x => u (t,x)) 2 volume := by
  have hi := (power2_finite hm.aestronglyMeasurable).mpr hu
  rw [spatial_square hm] at hi
  filter_upwards [ae_lt_top (hm.eNorm.pow_const (2:ℝ)).lintegral_prod_right' hi] with t ht
  exact (power2_finite (hm.comp measurable_prodMk_left).aestronglyMeasurable).mp ht.ne

theorem SpatialTransform.energy (H : SpatialTransform u a) (hu : Measurable u) (ha : Measurable a) :
    power2 (base d) u = power2 (base d) a := by
  rw [spatial_square hu,spatial_square ha]
  exact lintegral_congr_ae (H.mono fun _ h => h.energy)

theorem SpatialTransform.memLp (H : SpatialTransform u a) (hu : Measurable u) (ha : Measurable a) :
    MemLp u 2 (base d) ↔ MemLp a 2 (base d) := by
  rw [← power2_finite hu.aestronglyMeasurable,← power2_finite ha.aestronglyMeasurable,
    H.energy hu ha]

theorem SpatialTransform.unique (H : SpatialTransform u a) (G : SpatialTransform v b)
    (hu : Measurable u) (hv : Measurable v) (he : a =ᵐ[base d] b) : u =ᵐ[base d] v := by
  change u =ᵐ[dt.prod volume] v
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hu hv)).mpr ?_
  filter_upwards [H,G,Measure.ae_ae_of_ae_prod (show a =ᵐ[dt.prod volume] b from he)]
    with t h g e
  exact h.unique_left g e

theorem SpatialTransform.pair (H : SpatialTransform u a) (G : SpatialTransform v b)
    (hu : Measurable u) (hv : Measurable v) (iu : MemLp u 2 (base d)) (iv : MemLp v 2 (base d)) :
    (∫ z, u z * conj (v z) ∂base d) = ∫ t, ∫ x, a (t,x) * conj (b (t,x)) ∂volume ∂dt := by
  rw [base,integral_prod _ (complex_pair_integrable iu iv)]
  refine integral_congr_ae ?_
  filter_upwards [H,G,spatial_square_ae hu iu,spatial_square_ae hv iv] with t h g p q
  exact g.inner h q p

theorem complex_inverse_family (hm : Measurable (Function.uncurry F)) :
    ∃ D : ST d → ℂ, Measurable D ∧ ∀ t, MemLp (F t) 2 →
      WeakTransform (fun x => D (t,x)) (F t) := by
  let _ : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  choose j hj ha using approx_freq hm
  let v (t : ℝ) (n : ℕ) := denseSeq (L2Space d) (j n t)
  let D (n : ℕ) (z : ST d) := (𝓕⁻ (v z.1 n) : L2Space d) z.2
  have hd (n : ℕ) : Measurable (D n) := by
    let U (z : ℕ × Space d) := (𝓕⁻ (denseSeq (L2Space d) z.1) : L2Space d) z.2
    have hy : Measurable U := measurable_from_prod_countable_right fun i =>
      (Lp.stronglyMeasurable (𝓕⁻ (denseSeq (L2Space d) i) : L2Space d)).measurable
    exact hy.comp (((hj n).comp measurable_fst).prodMk measurable_snd)
  let r (z : ST d) := limsup (fun n => (D n z).re) atTop
  let i (z : ST d) := limsup (fun n => (D n z).im) atTop
  have hr : Measurable r := Measurable.limsup (fun n => Complex.continuous_re.measurable.comp (hd n))
  have hi : Measurable i := Measurable.limsup (fun n => Complex.continuous_im.measurable.comp (hd n))
  refine ⟨fun z => (r z:ℂ) + i z * Complex.I,(Complex.continuous_ofReal.measurable.comp hr).add
    ((Complex.continuous_ofReal.measurable.comp hi).mul measurable_const),fun t ht => ?_⟩
  let u := ht.toLp (F t)
  have hh := WeakTransform.fromLp (𝓕⁻ u)
  rw [fourier_fourierInv_eq] at hh
  refine hh.congr ?_ ht.coeFn_toLp
  have hdist (n : ℕ) : edist u (v t n) ^ 2 ≤ invTolerance n :=
    (freqDist_eq ht _).symm.trans_le (ha n t ht)
  filter_upwards [inverse_approx_ae u (v t) hdist] with x hx
  have h₁ : r (t,x) = ((𝓕⁻ u : L2Space d) x).re :=
    (Complex.continuous_re.continuousAt.tendsto.comp hx).limsup_eq
  have h₂ : i (t,x) = ((𝓕⁻ u : L2Space d) x).im :=
    (Complex.continuous_im.continuousAt.tendsto.comp hx).limsup_eq
  rw [h₁,h₂,Complex.re_add_im]

theorem spatial_inverse (hm : Measurable a) (ha : MemLp a 2 (base d)) :
    ∃ u, Measurable u ∧ MemLp u 2 (base d) ∧ SpatialTransform u a := by
  obtain ⟨u,hu,ht⟩ := complex_inverse_family (F := Function.curry a) hm
  have h : SpatialTransform u a := (spatial_square_ae hm ha).mono fun t h => ht t h
  exact ⟨u,hu,(h.memLp hu hm).mpr ha,h⟩

end BJ2026
