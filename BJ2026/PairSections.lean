module

public import BJ2026.ProductTests
public import BJ2026.PairRotation

/-!
# The section theorem for the real two-particle Sobolev space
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

def firstSection (K : PairSpace d → ℝ) (y x : Space d) := K (x,y)

theorem firstSection_meas (hk : Measurable K) (y : Space d) :
    Measurable (firstSection K y) := hk.comp (measurable_id.prodMk measurable_const)

theorem firstSection_mem (hk : Measurable K) (hl : MemLp K 2 volume) :
    ∀ᵐ y, MemLp (firstSection K y) 2 volume := by
  have h := hl.integrable_sq
  rw [Measure.volume_eq_prod] at h
  filter_upwards [h.prod_left_ae] with y hy
  exact (memLp_two_iff_integrable_sq (firstSection_meas hk y).aestronglyMeasurable).mpr hy

theorem PairH1.section_ae (H : PairH1 K A B) :
    ∀ᵐ y, RealH1 (firstSection K y) (fun i => firstSection (A i) y) := by
  have hu := firstSection_mem H.meas H.square
  have hv (i) := firstSection_mem (H.leftMeas i) (H.left i)
  have hw (i) : ∀ᵐ y, WeakPartial (firstSection K y) i (firstSection (A i) y) :=
    ae_weak_partial hu (hv i) (fun _ => (H.dx i).section_test H.square (H.left i))
  filter_upwards [hu,ae_all_iff.mpr hv,ae_all_iff.mpr hw] with y hy hy' he
  exact ⟨firstSection_meas H.meas _,hy,fun i => firstSection_meas (H.leftMeas i) _,hy',he⟩

theorem includeSection_growth (y : Space d) :
    Function.HasTemperateGrowth (fun x : Space d => (x,y)) := by
  have h := (ContinuousLinearMap.inl ℝ (Space d) (Space d)).hasTemperateGrowth.add
    (.const ((0:Space d),y))
  change Function.HasTemperateGrowth (fun x : Space d => (x,(0:Space d)) + (0,y)) at h
  simpa [Prod.mk_add_mk] using h

def sectionTest (Φ : 𝓢(PairSpace d,ℂ)) (y : Space d) : 𝓢(Space d,ℂ) :=
  compCLMOfAntilipschitz ℂ (includeSection_growth y) (K := 1)
    (antilipschitzWith_iff_le_mul_dist.mpr fun x z => by
      simp [Prod.dist_eq,dist_nonneg]) Φ

theorem sectionTest_partial (Φ : 𝓢(PairSpace d,ℂ)) (y x : Space d) (i : Fin d) :
    (∂_{coordVec i} (sectionTest Φ y)) x = (∂_{(coordVec i,(0:Space d))} Φ) (x,y) := by
  rw [lineDerivOp_apply,lineDerivOp_apply]
  unfold lineDeriv
  change deriv (fun t : ℝ => Φ (x + t • coordVec i,y)) 0 =
    deriv (fun t : ℝ => Φ (x + t • coordVec i,y + t • (0:Space d))) 0
  simp

theorem weakDir_of_sections (hk : MemLp K 2 volume) (hr : MemLp R 2 volume)
    (h : ∀ᵐ y, WeakPartial (firstSection K y) i (firstSection R y)) :
    WeakDir K (coordVec i,0) R := by
  intro Φ
  rw [Measure.volume_eq_prod,integral_prod_symm _ (pair_test_integrable hr Φ),
    integral_prod_symm _ (pair_test_integrable hk (∂_{(coordVec i,(0:Space d))} Φ)),← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  have he := hy (sectionTest Φ y)
  simp_rw [sectionTest_partial] at he
  exact he

theorem WeakDir.swap (h : WeakDir K p R) :
    WeakDir (K ∘ Prod.swap) p.swap (R ∘ Prod.swap) :=
  h.change (ContinuousLinearEquiv.prodComm ℝ (Space d) (Space d))
    (fun _ => rfl) Measure.measurePreserving_swap

end BJ2026
