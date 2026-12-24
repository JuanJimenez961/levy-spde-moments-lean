module

public import BJ2026.PairDirection

/-!
# A common exceptional set for the weak derivative of a section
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

def partialGraph (i : Fin d) (u : 𝓢(Space d,ℂ)) : L2Space d × L2Space d :=
  (u.toLp 2 volume,(∂_{coordVec i} u : 𝓢(Space d,ℂ)).toLp 2 volume)

theorem partialGraph_continuous (i : Fin d) : Continuous (partialGraph i) := by
  have hc := (toLpCLM ℂ ℂ 2 (volume : Measure (Space d))).continuous
  exact hc.prodMk (hc.comp (lineDerivOpCLM ℂ 𝓢(Space d,ℂ) (coordVec i)).continuous)

theorem partialGraph_countable (i : Fin d) :
    ∃ s : Set (L2Space d × L2Space d), s.Countable ∧
      (∀ z ∈ s, ∃ u : 𝓢(Space d,ℂ), HasCompactSupport ⇑u ∧ partialGraph i u = z) ∧
      ∀ u, partialGraph i u ∈ closure s := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let _ : SecondCountableTopology (L2Space d) := Lp.SecondCountableTopology
  let C := {u : 𝓢(Space d,ℂ) | HasCompactSupport ⇑u}
  obtain ⟨s,hs,hm,hc⟩ := TopologicalSpace.exists_countable_dense_subset (partialGraph i '' C)
  refine ⟨s,hs,fun _ hz => hm hz,fun u => ?_⟩
  exact (closure_minimal hc isClosed_closure)
    (image_closure_subset_closure_image (partialGraph_continuous i) ⟨u,dense_hasCompactSupport u,rfl⟩)

def testPairing (hk : MemLp k 2 volume) (v : L2Space d) : ℂ :=
  inner ℂ ((complexify_lp.mpr hk).toLp _) v

theorem testPairing_cont (hk : MemLp k 2 volume) : Continuous (testPairing hk) :=
  continuous_const.inner continuous_id

theorem testPairing_apply (hk : MemLp k 2 volume) (u : 𝓢(Space d,ℂ)) :
    testPairing hk (u.toLp 2 volume) = ∫ x, u x * complexify k x := by
  rw [testPairing,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(complexify_lp.mpr hk).coeFn_toLp,u.coeFn_toLp 2 volume] with x hx hu
  simp [hx,hu,complexify]

theorem ae_weak_partial {E : Type*} [MeasurableSpace E] {m : Measure E}
    {K R : E → Space d → ℝ}
    (hk : ∀ᵐ y ∂m, MemLp (K y) 2 volume) (hr : ∀ᵐ y ∂m, MemLp (R y) 2 volume)
    (h : ∀ u : 𝓢(Space d,ℂ), HasCompactSupport ⇑u → ∀ᵐ y ∂m,
      (∫ x, u x * complexify (R y) x) =
        -(∫ x, (∂_{coordVec i} u) x * complexify (K y) x)) :
    ∀ᵐ y ∂m, WeakPartial (K y) i (R y) := by
  obtain ⟨s,hs,he,hd⟩ := partialGraph_countable i
  let _ := hs.to_subtype
  choose u hu hu' using fun z : s => he z z.property
  filter_upwards [hk,hr,ae_all_iff.mpr (fun z => h (u z) (hu z))] with y hk' hr' hy
  have heq : EqOn (fun z => testPairing hr' z.1) (fun z => -testPairing hk' z.2) s := by
    intro z hz
    have eh : partialGraph i (u ⟨z,hz⟩) = z := hu' _
    rw [← eh]
    simpa only [partialGraph,testPairing_apply] using! hy ⟨z,hz⟩
  intro v
  have hv := heq.closure ((testPairing_cont hr').comp continuous_fst)
    ((testPairing_cont hk').comp continuous_snd).neg (hd v)
  simpa only [partialGraph,testPairing_apply] using! hv

end BJ2026
