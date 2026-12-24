module

public import BJ2026.ConfigLaw

/-!
# A measurable kernel for integration against the observed configuration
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


namespace Config

variable {A : Type*} [MeasurableSpace A] {W : Set A}

def bins (W : Set A) (n : ℕ) := {M : Measure A | M W ≤ (n:ℝ≥0∞)}

theorem bins_meas (hW : MeasurableSet W) (n : ℕ) :
    MeasurableSet (disjointed (bins W) n) :=
  MeasurableSet.disjointed (fun _ => measurableSet_le (Measure.measurable_coe hW)
    measurable_const) n

open scoped Classical in
def piece (hW : MeasurableSet W) (n : ℕ) : Kernel (Measure A) A where
  toFun M := if M ∈ disjointed (bins W) n then M.restrict W else 0
  measurable' := by
    apply Measurable.ite (bins_meas hW n) _ measurable_const
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [Measure.restrict_apply hs]
    exact Measure.measurable_coe (hs.inter hW)

instance (hW : MeasurableSet W) (n : ℕ) : IsFiniteKernel (piece hW n) := by
  classical
  refine ⟨n,ENNReal.natCast_lt_top _,fun M => ?_⟩
  change (if M ∈ disjointed (bins W) n then M.restrict W else 0) univ ≤ _
  split
  · next h =>
    rw [Measure.restrict_apply_univ]
    exact disjointed_subset _ _ h
  · simp

theorem pieces_eq (hW : MeasurableSet W) {M : Measure A} (hf : M W ≠ ∞) :
    Kernel.sum (piece hW) M = M.restrict W := by
  classical
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hf
  have hh : M ∈ ⋃ k, disjointed (bins W) k := by
    rw [iUnion_disjointed]
    exact mem_iUnion.mpr ⟨n,hn.le⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp hh
  ext s hs
  rw [Kernel.sum_apply' _ _ hs,tsum_eq_single k]
  · change (if M ∈ disjointed (bins W) k then M.restrict W else 0) s = _
    rw [ite_eq_left hk]
  · intro j hj
    have h : M ∉ disjointed (bins W) j := fun he =>
      Set.disjoint_left.mp (disjoint_disjointed (bins W) hj) he hk
    change (if M ∈ disjointed (bins W) j then M.restrict W else 0) s = 0
    rw [ite_eq_right h]; rfl

def observe (μ : Measure A) [SigmaFinite μ] : Kernel (Measure A) A :=
  Kernel.sum (fun j => Kernel.sum (piece (MeasurableSet.disjointed (measurableSet_spanningSets μ) j)))

instance (μ : Measure A) [SigmaFinite μ] : IsSFiniteKernel (observe μ) := by
  unfold observe; infer_instance

theorem observe_eq (μ : Measure A) [SigmaFinite μ] {M : Measure A}
    (h : ∀ j, M (spanningSets μ j) ≠ ∞) : observe μ M = M := by
  have hm := MeasurableSet.disjointed (measurableSet_spanningSets μ)
  have hf (j : ℕ) : M (disjointed (spanningSets μ) j) ≠ ∞ :=
    ne_top_of_le_ne_top (h j) (measure_mono (disjointed_subset _ _))
  rw [observe,Kernel.sum_apply]
  simp_rw [fun j => pieces_eq (hm j) (hf j)]
  rw [← Measure.restrict_iUnion (disjoint_disjointed _) hm,
    iUnion_disjointed,iUnion_spanningSets,Measure.restrict_univ]

end Config

theorem count_finite_ae (ξ : Noise d P) {A : Set (Mark d)}
    (ha : MeasurableSet A) (hf : ξ.intensity A ≠ ∞) : ∀ᵐ ω ∂P, ξ.N ω A ≠ ∞ := by
  let _ := ξ.isProbability
  let B := {x : Mark d | 0 < x.1.1}
  have hb : MeasurableSet B := measurableSet_lt measurable_const measurable_fst.fst
  have he : (∫⁻ ω, ξ.N ω (A ∩ B) ∂P) = ξ.intensity (A ∩ B) := by
    simpa using ξ.mean_count 0 (A := univ) MeasurableSet.univ (ha.inter hb)
      (fun x h => h.2) (ne_top_of_le_ne_top hf (measure_mono inter_subset_left))
  have hh := he.trans_ne (ne_top_of_le_ne_top hf (measure_mono inter_subset_left))
  filter_upwards [ae_lt_top ((Measure.measurable_coe (ha.inter hb)).comp ξ.measurable) hh,
    ξ.positiveTimes] with ω h h'
  have hz : ξ.N ω (A \ B) = 0 :=
    measure_mono_null (fun x he => show x.1.1 ≤ (0:ℝ) from le_of_not_gt he.2) h'
  rw [← measure_inter_add_sdiff A hb,hz,add_zero]
  exact h.ne

theorem observe_ae (ξ : Noise d P) : ∀ᵐ ω ∂P, Config.observe ξ.intensity (ξ.N ω) = ξ.N ω := by
  have hf := ae_all_iff.mpr fun j => count_finite_ae ξ (measurableSet_spanningSets _ j)
    (measure_spanningSets_lt_top _ _).ne
  exact hf.mono fun _ h => Config.observe_eq ξ.intensity h

end BJ2026
