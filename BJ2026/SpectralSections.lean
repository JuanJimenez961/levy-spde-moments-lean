module

public import BJ2026.RegularDistribution

/-!
# Choosing the same predictable representative on all spectral sections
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

def freqSymmetry (g : Space d → ℂ) (x : Space d) := ‖g (-x) - conj (g x)‖ₑ

def goodSections (μ : Measure (Space d)) (F : I × Space d → ℂ) :=
  {i | power2 μ (fun u => F (i,u)) ≠ ∞ ∧
    (∫⁻ u, freqSymmetry (fun x => F (i,x)) u ∂μ) = 0}

theorem freqSymmetry_meas (hg : Measurable g) : Measurable (freqSymmetry g) :=
  ((hg.comp measurable_neg).sub (Complex.continuous_conj.measurable.comp hg)).eNorm

theorem freqSymmetry_iff (hg : Measurable g) :
    (∫⁻ u, freqSymmetry g u ∂μ) = 0 ↔ ∀ᵐ u ∂μ, g (-u) = conj (g u) := by
  rw [lintegral_eq_zero_iff (freqSymmetry_meas hg)]
  exact eventually_congr (ae_of_all _ fun _ => by simp [freqSymmetry,sub_eq_zero])

theorem goodSections_meas [SFinite μ] (hm : Measurable F) :
    MeasurableSet (goodSections μ F) := by
  have ht : Measurable (fun i => power2 μ (fun u => F (i,u))) :=
    (hm.eNorm.pow_const (2:ℝ)).lintegral_prod_right'
  have hs : Measurable (fun z : I × Space d =>
      freqSymmetry (fun x => F (z.1,x)) z.2) :=
    ((hm.comp (measurable_fst.prodMk measurable_snd.neg)).sub
      (Complex.continuous_conj.measurable.comp hm)).eNorm
  exact (measurableSet_eq_fun ht measurable_const).compl.inter
    (measurableSet_eq_fun hs.lintegral_prod_right' measurable_const)

theorem goodSections_full [SFinite μ] (hm : Measurable F)
    (hf : power2 (ν.prod μ) F ≠ ∞) (hh : HermitianRep ν μ F) :
    ∀ᵐ i ∂ν, i ∈ goodSections μ F := by
  rw [power2,lintegral_prod _ (hm.eNorm.pow_const _).aemeasurable] at hf
  filter_upwards [ae_lt_top (hm.eNorm.pow_const (2:ℝ)).lintegral_prod_right' hf,
    Measure.ae_ae_of_ae_prod hh] with i h₁ h₂
  exact ⟨h₁.ne,(freqSymmetry_iff (hm.comp measurable_prodMk_left)).mpr h₂⟩

def cleanSection (h : Space d → ℂ) (F : I × Space d → ℂ) (z : I × Space d) :=
  (goodSections (spectralLaw h) F ×ˢ univ).indicator
    (fun p => offNull h (fun x => F (p.1,x)) p.2) z

theorem cleanSection_meas (hh : Measurable h) (hm : Measurable F) :
    Measurable (cleanSection h F) :=
  (Measurable.ite (measurableSet_eq_fun (hh.comp measurable_snd) measurable_const)
    measurable_const hm).indicator ((goodSections_meas hm).prod MeasurableSet.univ)

theorem cleanSection_eq (hh : Measurable h) (hm : Measurable F)
    (hf : power2 (ν.prod (spectralLaw h)) F ≠ ∞) (he : HermitianRep ν (spectralLaw h) F) :
    cleanSection h F =ᵐ[ν.prod (spectralLaw h)] F := by
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (cleanSection_meas hh hm) hm)).mpr ?_
  filter_upwards [goodSections_full hm hf he] with i hi
  filter_upwards [offNull_eq hh (fun u => F (i,u))] with u hu
  rw [cleanSection,indicator_of_mem (show (i,u) ∈ goodSections (spectralLaw h) F ×ˢ univ
    from ⟨hi,mem_univ _⟩)]
  exact hu

theorem cleanSection_tempered (hh : Measurable h) (hm : Measurable F)
    (hr : tempered (invDensity h)) (i : I) :
    tempered (fun u => cleanSection h F (i,u)) := by
  by_cases hi : i ∈ goodSections (spectralLaw h) F
  · simpa only [cleanSection,mem_prod,hi,mem_univ,true_and,indicator_of_mem] using!
      offNull_tempered hh (show Measurable (fun u => F (i,u)) from hm.comp measurable_prodMk_left)
        hi.1 hr
  simp only [cleanSection,indicator,mem_prod,hi,false_and,ite_false]
  exact ⟨measurable_const,1,zero_lt_one,by simp⟩

theorem cleanSection_hermitian (B : SpectralPair κ h) (hm : Measurable F) (i : I) :
    ∀ᵐ u ∂volume, cleanSection h F (i,-u) = conj (cleanSection h F (i,u)) := by
  by_cases hi : i ∈ goodSections (spectralLaw h) F
  · have he := (freqSymmetry_iff (show Measurable (fun u => F (i,u)) from
      hm.comp measurable_prodMk_left)).mp hi.2
    rw [spectralLaw,ae_withDensity_iff (symbolDensity_meas B.symbol.1)] at he
    filter_upwards [he,B.hermitian] with u hu hh
    by_cases hv : h u = 0
    · simp [cleanSection,indicator,hi,offNull,hh,hv]
    have h₀ := hu (by simp [symbolDensity,hv])
    simp [cleanSection,indicator,hi,offNull,hh,hv,h₀]
  simp [cleanSection,indicator,hi]

end BJ2026
