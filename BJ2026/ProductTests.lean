module

public import BJ2026.SectionTests

/-!
# Product tests and a weak derivative on almost every section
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

open LineDeriv
variable {D : Fin d → Space d → ℝ} {i : Fin d}

variable {K R U₁ U₂ : PairSpace d → ℝ} {A B : Fin d → PairSpace d → ℝ}
  {p p' : PairSpace d} {Φ : 𝓢(PairSpace d,ℂ)}

variable {u₀ : 𝓢(Space d,ℂ)} {v₀ : Space d → ℝ}

theorem productTest_support (hu : HasCompactSupport ⇑u₀) (hv : HasCompactSupport v₀) :
    HasCompactSupport (fun z : PairSpace d => (v₀ z.2 : ℂ) * u₀ z.1) := by
  apply HasCompactSupport.of_support_subset_isCompact (hu.isCompact.prod hv.isCompact)
  intro z hz
  have h := mul_ne_zero_iff.mp (Function.mem_support.mp hz)
  exact ⟨subset_closure h.2,subset_closure (fun he => h.1 (by simp [he]))⟩

def productTest (hu : HasCompactSupport ⇑u₀) (hv : HasCompactSupport v₀)
    (hd : ContDiff ℝ (↑(⊤ : ℕ∞)) v₀) : 𝓢(PairSpace d,ℂ) :=
  (productTest_support hu hv).toSchwartzMap
    ((Complex.ofRealCLM.contDiff.comp (hd.comp contDiff_snd)).mul
      ((u₀.smooth ⊤).comp contDiff_fst))

theorem productTest_partial (hu : HasCompactSupport ⇑u₀) (hv : HasCompactSupport v₀)
    (hd : ContDiff ℝ (↑(⊤ : ℕ∞)) v₀) (z : PairSpace d) (i : Fin d) :
    (∂_{(coordVec i,(0:Space d))} (productTest hu hv hd)) z =
      (v₀ z.2 : ℂ) * (∂_{coordVec i} u₀) z.1 := by
  rw [lineDerivOp_apply,lineDerivOp_apply]
  have hu' : DifferentiableAt ℝ (fun t : ℝ => u₀ (z.1 + t • coordVec i)) 0 :=
    u₀.differentiable.differentiableAt.comp _ (by fun_prop)
  unfold lineDeriv
  change deriv (fun t : ℝ => (v₀ (z.2 + t • (0:Space d)) : ℂ) *
      u₀ (z.1 + t • coordVec i)) 0 = _
  simp only [smul_zero,add_zero,deriv_const_mul _ hu']

def sectionPairing (K : PairSpace d → ℝ) (u₀ : 𝓢(Space d,ℂ)) (y : Space d) :=
  ∫ x, u₀ x * (K (x,y) : ℂ)

theorem sectionPairing_local (hk : MemLp K 2 volume) (u₀ : 𝓢(Space d,ℂ)) :
    LocallyIntegrable (sectionPairing K u₀) volume := by
  rw [locallyIntegrable_iff]
  intro s hs
  let ν := (volume : Measure (Space d)).restrict s
  have hu : MemLp (fun z : PairSpace d => u₀ z.1) 2 (volume.prod ν) := by
    have hi : Integrable (fun _ => (1:ℝ)) ν := integrableOn_const hs.measure_lt_top.ne
    apply (memLp_two_iff_integrable_sq_norm (u₀.continuous.measurable.comp
      measurable_fst).aestronglyMeasurable).mpr
    have hi' := (memLp_two_iff_integrable_sq_norm u₀.continuous.aestronglyMeasurable).mp
      (u₀.memLp 2 volume)
    simpa only [mul_one,Function.comp_apply] using! hi'.mul_prod hi
  have hh : MemLp K 2 (volume.prod ν) :=
    hk.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  exact (hu.integrable_mul (hh.ofReal (K := ℂ))).integral_prod_right

theorem WeakDir.section_test (h : WeakDir K (coordVec i,0) R)
    (hk : MemLp K 2 volume) (hr : MemLp R 2 volume) (hu : HasCompactSupport ⇑u₀) :
    ∀ᵐ y, sectionPairing R u₀ y = -sectionPairing K (∂_{coordVec i} u₀) y := by
  apply ae_eq_of_integral_contDiff_smul_eq (sectionPairing_local hr u₀)
    (sectionPairing_local hk (∂_{coordVec i} u₀)).neg
  intro v hv hc
  let Φ := productTest hu hc hv
  have e := h Φ
  rw [Measure.volume_eq_prod,integral_prod_symm _ (pair_test_integrable hr Φ),
    integral_prod_symm _ (pair_test_integrable hk (∂_{(coordVec i,(0:Space d))} Φ))] at e
  simp only [Φ,productTest_partial] at e
  change (∫ y, ∫ x, (v y : ℂ) * u₀ x * (R (x,y) : ℂ)) = _ at e
  simpa only [mul_assoc,integral_const_mul,sectionPairing,Pi.neg_apply,smul_neg,integral_neg,
    Complex.real_smul] using e

end BJ2026
