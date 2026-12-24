module

public import BJ2026.ProductSeparation

/-!
# Elementary predictable fields in spectral coordinates
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace Topology
variable {d : ℕ} {κ f : Space d → ℝ} {h : Space d → ℂ}
    {I : Type*} [mI : MeasurableSpace I] {ν : Measure I} {μ : Measure (Space d)}
    {U V : Lp ℂ 2 (ν.prod μ)} {F : I × Space d → ℂ}

open Metric
variable {D : Set (Space d)} {x u : Space d} {g : Space d → ℂ}

open MeasurableSpace
variable {C : Set (Set I)} {A : Set I}

def freqBlock (A : Set I) (D : Set (Space d)) (z : I × Space d) : ℂ :=
  (A ×ˢ univ).indicator (fun w => indicatorFT D w.2) z

theorem freqBlock_meas (ha : MeasurableSet A) (D : Set (Space d)) : Measurable (freqBlock A D) :=
  ((indicatorFT_meas D).comp measurable_snd).indicator (ha.prod MeasurableSet.univ)

theorem indicatorFT_power (hm : Measurable h) (D : Set (Space d)) :
    power2 (spectralLaw h) (indicatorFT D) = spectralPower (volume.restrict D) h := by
  rw [power2,spectralLaw,lintegral_withDensity_eq_lintegral_mul _
    (symbolDensity_meas hm) ((indicatorFT_meas D).eNorm.pow_const _),spectralPower_eq]
  exact lintegral_congr fun x => mul_comm _ _

theorem indicatorFT_finite (B : A1 κ h f) (hn : ∀ x, 0 ≤ κ x) (hD : D ∈ boundedBorel d) :
    power2 (spectralLaw h) (indicatorFT D) ≠ ∞ := by
  rw [indicatorFT_power B.a.symbol.1,← spatial_power (rapid_restrict hD.2) B.a hn]
  exact spectral_local B.a B.b hn D hD.1 hD.2

variable [SFinite ν]

theorem freqBlock_mem (b : FiniteCells ν C) (B : A1 κ h f) (hn : ∀ x, 0 ≤ κ x)
    (ha : A ∈ C) (hD : D ∈ boundedBorel d) :
    MemLp (freqBlock A D) 2 (ν.prod (spectralLaw h)) := by
  rw [← power2_finite (freqBlock_meas (b.meas ha) D).aestronglyMeasurable,power2]
  have he : (fun z => ‖freqBlock A D z‖ₑ ^ (2:ℝ)) =
      (A ×ˢ univ).indicator (fun z => ‖indicatorFT D z.2‖ₑ ^ (2:ℝ)) := by
    funext z
    by_cases hz : z ∈ A ×ˢ (univ : Set (Space d)) <;>
      simp only [freqBlock] <;> simp [hz]
  rw [he,lintegral_indicator ((b.meas ha).prod MeasurableSet.univ),
    ← Measure.restrict_prod_eq_prod_univ,
    lintegral_prod _ (show Measurable (fun z : I × Space d => ‖indicatorFT D z.2‖ₑ ^ (2:ℝ))
      from ((indicatorFT_meas D).comp measurable_snd).eNorm.pow_const _).aemeasurable]
  dsimp only
  rw [lintegral_const,Measure.restrict_apply_univ]
  exact ENNReal.mul_ne_top (indicatorFT_finite B hn hD) (b.finite _ ha)

abbrev SpecCell (C : Set (Set I)) (d : ℕ) := ↥C × ↥(boundedBorel d)

def specVector (b : FiniteCells ν C) (B : A1 κ h f) (hn : ∀ x, 0 ≤ κ x)
    (i : SpecCell C d) : Lp ℂ 2 (ν.prod (spectralLaw h)) :=
  (freqBlock_mem b B hn i.1.property i.2.property).toLp _

theorem specVector_apply (b : FiniteCells ν C) (B : A1 κ h f) (hn : ∀ x, 0 ≤ κ x)
    (i : SpecCell C d) :
    ⇑(specVector b B hn i) =ᵐ[ν.prod (spectralLaw h)] freqBlock i.1.val i.2.val :=
  (freqBlock_mem b B hn i.1.property i.2.property).coeFn_toLp

theorem specVector_symmetry (b : FiniteCells ν C) (B : A1 κ h f) (hn : ∀ x, 0 ≤ κ x)
    (i : SpecCell C d) : HermitianRep ν (spectralLaw h) (specVector b B hn i) := by
  have := B.neg_spectral
  refine HermitianRep.congr ?_ (specVector_apply b B hn i).symm
  filter_upwards with z
  by_cases h : z.1 ∈ i.1.val <;> simp [reflectFreq,freqBlock,h,indicatorFT_neg]

theorem specVector_pair (b : FiniteCells ν C) (B : A1 κ h f) (hn : ∀ x, 0 ≤ κ x)
    (i : SpecCell C d) (Y : Lp ℂ 2 (ν.prod (spectralLaw h))) :
    let F := fun z : I × Space d => indicatorFT i.2.val z.2 * conj (Y z)
    let ρ := (ν.restrict i.1.val).prod (spectralLaw h)
    Integrable F ρ ∧ (∫ z, F z ∂ρ) = inner ℂ Y (specVector b B hn i) := by
  intro F ρ
  have hm : MeasurableSet (i.1.val ×ˢ (univ : Set (Space d))) :=
    (b.meas i.1.property).prod MeasurableSet.univ
  have he : (fun z => inner ℂ (Y z) (specVector b B hn i z)) =ᵐ[ν.prod (spectralLaw h)]
      (i.1.val ×ˢ univ).indicator F := by
    filter_upwards [specVector_apply b B hn i] with z hz
    rw [hz,RCLike.inner_apply,freqBlock,indicator_mul_left]
  have hi := (L2.integrable_inner (𝕜 := ℂ) Y (specVector b B hn i)).congr he
  dsimp only [ρ]
  rw [Measure.restrict_prod_eq_prod_univ,L2.inner_def,integral_congr_ae he,
    integral_indicator hm]
  exact ⟨(integrable_indicator_iff hm).mp hi,rfl⟩

theorem specVector_total (b : FiniteCells ν C) (B : A1 κ h f) (hn : ∀ x, 0 ≤ κ x)
    (Y : Lp ℂ 2 (ν.prod (spectralLaw h))) (hy : HermitianRep ν (spectralLaw h) Y)
    (hz : ∀ i, ⟪specVector b B hn i,Y⟫ = 0) : Y = 0 := by
  have := B.neg_spectral
  refine b.average_zero fun A hA => ?_
  have e := time_average_zero (ν := ν.restrict A) (F := fun z => conj (Y z)) B.a.symbol.1
    (fun D hD => (specVector_pair b B hn (⟨A,hA⟩,⟨D,hD⟩) Y).1)
    (fun D hD => (specVector_pair b B hn (⟨A,hA⟩,⟨D,hD⟩) Y).2.trans
      ((hermitian_inner hy (specVector_symmetry b B hn _)).trans
        (by rw [real_inner_comm,hz,Complex.ofReal_zero])))
  filter_upwards [e] with u hu
  simpa only [integral_conj,Pi.zero_apply,map_eq_zero] using hu

/-- Exact range of the real elementary completion in predictable
spectral coordinates, including measures with spectral null sets. -/
theorem spectral_span_iff (b : FiniteCells ν C) (B : A1 κ h f) (hn : ∀ x, 0 ≤ κ x)
    (Y : Lp ℂ 2 (ν.prod (spectralLaw h))) :
    Y ∈ closedSpan (specVector b B hn) ↔ HermitianRep ν (spectralLaw h) Y := by
  have := B.neg_spectral
  let K := closedSpan (specVector b B hn)
  have hg := specVector_symmetry b B hn
  refine ⟨hermitian_span hg,fun hy => ?_⟩
  have hk : K.starProjection Y ∈ K := (K.orthogonalProjectionOnto Y).property
  have hp := hermitian_span hg hk
  have he : HermitianRep ν (spectralLaw h) ⇑(Y-K.starProjection Y : Lp ℂ 2 (ν.prod (spectralLaw h))) := by
    rw [hermitian_iff] at hy hp ⊢
    rw [map_sub,map_sub,hy,hp]
  have e := specVector_total b B hn _ he (fun i => (Submodule.mem_orthogonal K _).mp
    (Submodule.sub_starProjection_mem_orthogonal Y) _ (generator_mem _ i))
  exact (sub_eq_zero.mp e).symm ▸ hk

end BJ2026
