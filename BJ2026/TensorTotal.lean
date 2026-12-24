module

public import BJ2026.TimeFrequencyTensor

/-!
# Separation of a complex L² field by real time tests and complex spatial tests
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace Topology
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {ν : Measure A} {μ : Measure B} {U : Lp ℂ 2 (ν.prod μ)}
    {a b : Lp ℝ 2 ν} {u v : Lp ℂ 2 μ}

open MeasurableSpace

theorem complexTensor_indicator {D : Set A} {E : Set B} (hd : MeasurableSet D)
    (he : MeasurableSet E) (hf : ν D ≠ ∞) (hg : μ E ≠ ∞) (hp : ν.prod μ (D ×ˢ E) ≠ ∞) :
    complexTensor (indicatorConstLp 2 hd hf (1:ℝ)) (indicatorConstLp 2 he hg (1:ℂ)) =
      indicatorConstLp 2 (hd.prod he) hp (1:ℂ) := by
  let a := indicatorConstLp 2 hd hf (1:ℝ)
  let v := indicatorConstLp 2 he hg (1:ℂ)
  have ha : ⇑a =ᵐ[ν] D.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have hv : ⇑v =ᵐ[μ] E.indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
  apply Lp.ext
  filter_upwards [complexTensor_ae a v,Measure.quasiMeasurePreserving_fst.ae ha,
    Measure.quasiMeasurePreserving_snd.ae hv,indicatorConstLp_coeFn
    (p := 2) (hs := hd.prod he) (hμs := hp) (c := (1:ℂ))] with z hz hu hw hr
  change complexTensor a v z = _
  rw [hz,hu,hw,hr]
  by_cases x : z.1 ∈ D <;> by_cases y : z.2 ∈ E <;> simp [x,y]

theorem complexTensor_rect [SFinite μ] (h : ∀ a v, inner ℂ (complexTensor a v) U = 0)
    {D : Set A} {E : Set B} (hd : MeasurableSet D) (he : MeasurableSet E)
    (hf : ν D ≠ ∞) (hg : μ E ≠ ∞) :
    (∫ z in D ×ˢ E, U z ∂ν.prod μ) = 0 := by
  have hp : ν.prod μ (D ×ˢ E) ≠ ∞ := by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hf hg
  rw [← L2.inner_indicatorConstLp_one (hd.prod he) hp,← complexTensor_indicator hd he hf hg hp]
  exact h _ _

theorem complexTensor_local [SFinite μ] (h : ∀ a v, inner ℂ (complexTensor a v) U = 0)
    {D : Set A} {E : Set B} (hd : MeasurableSet D) (he : MeasurableSet E)
    (hf : ν D ≠ ∞) (hg : μ E ≠ ∞) :
    ⇑U =ᵐ[(ν.prod μ).restrict (D ×ˢ E)] 0 := by
  have hi := integrableOn_Lp_of_measure_ne_top U (s := D ×ˢ E)
    (by norm_num) (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hf hg)
  refine complex_pi_zero generateFrom_prod.symm isPiSystem_prod hi
    (complexTensor_rect h hd he hf hg) ?_
  rintro _ ⟨D',hd',E',he',rfl⟩
  rw [Measure.restrict_restrict (hd'.prod he'),prod_inter_prod]
  exact complexTensor_rect h (hd'.inter hd) (he'.inter he)
    (ne_top_of_le_ne_top hf (measure_mono inter_subset_right))
    (ne_top_of_le_ne_top hg (measure_mono inter_subset_right))

theorem complexTensor_total [SigmaFinite ν] [SigmaFinite μ]
    (h : ∀ a v, inner ℂ (complexTensor a v) U = 0) : U = 0 := by
  have he (n k : ℕ) : ∀ᵐ z ∂ν.prod μ, z ∈ spanningSets ν n ×ˢ spanningSets μ k → U z = 0 :=
    (ae_restrict_iff' ((measurableSet_spanningSets ν n).prod (measurableSet_spanningSets μ k))).mp
      (complexTensor_local h (measurableSet_spanningSets ν n) (measurableSet_spanningSets μ k)
        (measure_spanningSets_lt_top ν n).ne (measure_spanningSets_lt_top μ k).ne)
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (he n)),
    Lp.coeFn_zero (μ := ν.prod μ) (p := 2) (E := ℂ)] with z hz h0
  exact (hz (spanningSetsIndex ν z.1) (spanningSetsIndex μ z.2)
    ⟨mem_spanningSetsIndex _ _,mem_spanningSetsIndex _ _⟩).trans h0.symm

end BJ2026
