module

public import BJ2026.TwoVersions

/-!
# A single predictable representative before and after translation
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {Z Y U : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)}
    {e : Equation} {a : ST d} {v : Space d} {I J : Ω → ℝ}


/-- Pointwise versions suffice, even for singular spatial measures. -/
def Represents (ξ : Noise d P) (N : Ω → Config d) (F : Functional d)
    (Z : LevyIntegration.Field d Ω) :=
  ξ.Predictable (fun z => F (z.1,N z.2)) ∧ ∀ a : ST d, 0 < a.1 →
    pt Z a =ᵐ[P] (fun ω => F (a,N ω))

theorem point_past (h : ξ.Predictable Z) (ha : 0 < a.1) :
    Measurable[ξ.F a.1.toNNReal] (pt Z a) := by
  have hu := h.measurable_upTo a.1.toNNReal
  let _ := ξ.F a.1.toNNReal
  have e : pt (Noise.upTo a.1.toNNReal Z) a = pt Z a := by
    funext ω
    simp [pt,Noise.upTo,Real.coe_toNNReal _ ha.le,ha]
  rw [← e]
  exact hu.comp measurable_prodMk_left

def delayedPoint (a : ST d) (I : Ω → ℝ) : LevyIntegration.Field d Ω :=
  fun z => if 0 < a.1 ∧ a.1 < z.1.1 then I z.2 else 0

theorem delayedPoint_pred (hz : ξ.Predictable Z) (hi : pt Z a =ᵐ[P] I) :
    ξ.Predictable (delayedPoint a I) := by
  by_cases h : 0 < a.1
  · let _ := ξ.complete
    have hm : Measurable[ξ.F a.1.toNNReal] I := fun _ he =>
      Filtration.IsComplete.measurableSet_of_ae_eq (μ := P)
        ((point_past hz h) he) (hi.symm.preimage _)
    unfold delayedPoint
    simpa only [h,true_and,Real.coe_toNNReal _ h.le] using
      WavePLC.predictable_after hm
  · have he : delayedPoint a I = 0 := by ext z; simp [delayedPoint,h]
    rw [he]
    exact ξ.simpleField_zero.1

def assemble (j : ℕ → ST d → ℕ) (H : ℕ → Config d → ℝ) : Functional d :=
  fun z => liminf (fun n => delayedPoint (densePoint d (j n z.1)) (H (j n z.1)) z) atTop

theorem assemble_meas {j : ℕ → ST d → ℕ} {H : ℕ → Config d → ℝ}
    (hj : ∀ n, Measurable (j n)) (hh : ∀ k, Measurable (H k)) : Measurable (assemble j H) := by
  have hm : Measurable (fun p : (ST d × Config d) × ℕ =>
      delayedPoint (densePoint d p.2) (H p.2) p.1) := by
    refine measurable_from_prod_countable_left fun k => ?_
    change Measurable (delayedPoint (densePoint d k) (H k))
    unfold delayedPoint
    exact Measurable.ite ((MeasurableSet.const (0 < (densePoint d k).1)).inter
      (measurableSet_lt (measurable_const (a := (densePoint d k).1)) measurable_fst.fst))
      ((hh k).comp measurable_snd) measurable_const
  exact Measurable.liminf fun n => hm.comp (measurable_id.prodMk ((hj n).comp measurable_fst))

theorem assemble_rep {j : ℕ → ST d → ℕ} {H : ℕ → Config d → ℝ} {N : Ω → Config d}
    (hz : ξ.Predictable Z) (hj : ∀ n, Measurable (j n))
    (he : ∀ k, pt Z (densePoint d k) =ᵐ[P] H k ∘ N)
    (ht : ∀ a : ST d, 0 < a.1 →
      (∀ n, (densePoint d (j n a)).1 ∈ Ioo 0 a.1) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n => Z (densePoint d (j n a),ω)) atTop (𝓝 (Z (a,ω))))) :
    Represents ξ N (assemble j H) Z := by
  let F (k) := delayedPoint (densePoint d k) (H k ∘ N)
  have hp (k) : ξ.Predictable (F k) := delayedPoint_pred hz (he k)
  have hv (n) := WavePLC.predictable_select hp (hj n)
  refine ⟨WavePLC.predictable_limit hv,fun a ha => ?_⟩
  obtain ⟨h1,h2⟩ := ht a ha
  filter_upwards [h2,ae_all_iff.mpr he] with ω hω hw
  refine (hω.congr' (Eventually.of_forall fun n => ?_)).liminf_eq.symm
  change Z (densePoint d (j n a),ω) = delayedPoint (densePoint d (j n a)) (H (j n a)) (a,N ω)
  rw [delayedPoint,ite_eq_left (show 0 < (densePoint d (j n a)).1 ∧
    (densePoint d (j n a)).1 < a.1 from h1 n)]
  exact hw (j n a)

theorem mean_shift (h : MeanContinuous P Z) (v : Space d) :
    MeanContinuous P (shiftField v Z) := by
  have hm : Continuous (move v) := continuous_fst.prodMk (continuous_snd.add continuous_const)
  exact fun a => (h (move v a)).comp (hm.tendsto a)

theorem joint_version (hz : ξ.Predictable Z) (hc : MeanContinuous P Z)
    (h : Equivariant ξ v Z) :
    ∃ F, Measurable F ∧ Represents ξ ξ.N F Z ∧
      Represents ξ (translated ξ v).N F (shiftField v Z) := by
  let _ := ξ.isProbability
  choose H hm h1 h2 using fun k => h (densePoint d k)
  have hy := shift_pred hz v
  obtain ⟨j,hj,hg⟩ := simultaneous_indices hz.measurable hy.measurable hc (mean_shift hc v)
  exact ⟨_,assemble_meas hj hm,assemble_rep hz hj h1 (fun a ha =>
    ⟨(hg a ha).1,(hg a ha).2.1⟩),assemble_rep hy hj h2 (fun a ha =>
    ⟨(hg a ha).1,(hg a ha).2.2⟩)⟩

end BJ2026
