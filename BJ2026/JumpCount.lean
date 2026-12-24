module

public import BJ2026.PathJump

/-!
# Counting jumps of the basis on a Borel set separated from zero
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {f g : Space d → ℝ} {X Y : ℝ≥0 → Ω → ℝ} {s t u v : ℝ≥0} {r : ℝ}
  {D E : NoiseSet d} {N : Measure (Mark d)} {U V : Set ℝ} {k n T j : ℕ}
  {x : ℝ≥0 → ℝ} {ε δ c : ℝ} {L : NoiseSet d → ℝ≥0 → Ω → ℝ}

def atStamp (d : ℕ) (s : ℝ≥0) := {z : Mark d | (stamp z).toNNReal = s}

theorem atStamp_meas (d : ℕ) (s : ℝ≥0) : MeasurableSet (atStamp d s) :=
  measurableSet_eq_fun stamp_meas.real_toNNReal measurable_const

theorem sum_one_fiber {A : Set (Mark d)} (hg : ∀ S, N S < 1 → N S = 0)
    (ha : N A ≤ 1) : (∑' s, N (atStamp d s ∩ A)) = N A := by
  rcases ha.lt_or_eq with ha|ha
  · have he (s) : N (atStamp d s ∩ A) = 0 := measure_mono_null inter_subset_right (hg _ ha)
    simp_rw [he,hg _ ha,tsum_zero]
  obtain ⟨z,hz⟩ := oneAtomDirac hg ha
  have he (s : ℝ≥0) :
      N (atStamp d s ∩ A) = if (stamp z).toNNReal = s then 1 else 0 := by
    rw [← Measure.restrict_apply (atStamp_meas d s),hz,Measure.dirac_apply]
    by_cases h : (stamp z).toNNReal = s
    · rw [indicator_of_mem (show z ∈ atStamp d s from h),Pi.one_apply,ite_eq_left h]
    rw [indicator_of_notMem (show z ∉ atStamp d s from h),ite_eq_right h]
  simp_rw [he,ha]
  exact tsum_ite_eq' _ (fun _ => (1:ℝ≥0∞))

theorem JumpHistory.sum_fibers (h : JumpHistory ξ D T N x) {A : Set (Mark d)}
    (ha : A ⊆ (D.jumpBox ξ T k).all) : (∑' s, N (atStamp d s ∩ A)) = N A := by
  let B := D.jumpBox ξ T k
  obtain ⟨n,hn⟩ := (h.clear k).exists
  have he (S : Set (Mark d)) (hs : S ⊆ B.all) :
      N S = ∑ j ∈ Finset.range (B.size n), N (S ∩ B.bin n j) :=
    (congrArg N (inter_eq_self_of_subset_left hs).symm).trans (B.sum_bin N S n).symm
  calc
    _ = ∑' s, ∑ j ∈ Finset.range (B.size n), N (atStamp d s ∩ (A ∩ B.bin n j)) := by
      apply tsum_congr
      intro s
      simp_rw [← inter_assoc]
      exact he _ (inter_subset_right.trans ha)
    _ = N A := by
      rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),he A ha]
      exact Finset.sum_congr rfl fun j hj => sum_one_fiber h.gap
        ((measure_mono inter_subset_right).trans (hn j (Finset.mem_range.mp hj)))

theorem stamp_markSlab (D : NoiseSet d) (hu : AwayZero U) (hs : s ∈ Ioc 0 t) :
    atStamp d s ∩ D.markSlab t U = Prod.snd ⁻¹' U ∩ D.fullFiber s := by
  ext z
  constructor
  · rintro ⟨he,⟨hz,hd⟩,hv⟩
    have hh : (stamp z).toNNReal = s := he
    have heq : z.1.1 = (s:ℝ) := by
      rw [← hh,stamp,Real.coe_toNNReal _ hz.1.le]
    exact ⟨hv,⟨heq,hd⟩,fun e => hu.zero_out (e ▸ hv)⟩
  · rintro ⟨hv,⟨he,hd⟩,_⟩
    change z.1.1 = (s:ℝ) at he
    exact ⟨by simp [atStamp,stamp,he],⟨by rw [he]; exact ⟨hs.1,hs.2⟩,hd⟩,hv⟩

def jumpCount (x : ℝ≥0 → ℝ) (t : ℝ≥0) (U : Set ℝ) :=
  ∑' s, (Ioc 0 t).indicator (fun r => markHit U (pathJump x r)) s

theorem JumpHistory.count_eq (h : JumpHistory ξ D T N x) (ht : t ≤ (T:ℝ≥0))
    (hu : AwayZero U) (hm : MeasurableSet U) :
    N (D.markSlab t U) = jumpCount x t U := by
  obtain ⟨k,hk⟩ : ∃ k, U ⊆ activeMarks id k := by
    obtain ⟨δ,hd,hδ⟩ := hu
    obtain ⟨k,hk⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hd).exists
    exact ⟨k,fun z hz => hk.trans_le (hδ z hz)⟩
  rw [← h.sum_fibers (D.markSlab_sub ξ ht hk),jumpCount]
  apply tsum_congr
  intro s
  by_cases hs : s ∈ Ioc 0 t
  · have hle := hs.2.trans ht
    rw [indicator_of_mem hs,stamp_markSlab D hu hs,count_single_mark h.gap
      (h.full_bound hs.1 hle) hm hu.zero_out,h.jump_eq hs.1 hle]
  have he : atStamp d s ∩ D.markSlab t U = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro z ⟨hz,⟨ha,_⟩,_⟩
    change (stamp z).toNNReal = s at hz
    apply hs
    rw [← hz]
    exact ⟨Real.toNNReal_pos.mpr ha.1,Real.toNNReal_le_iff_le_coe.mpr ha.2⟩
  rw [he,measure_empty,indicator_of_notMem hs]

/-- Simultaneously for all observation times and all Borel mark sets away from zero. -/
theorem BasisPaths.jump_count (h : BasisPaths ξ L) (hw : ξ.White) (D : NoiseSet d) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ U : Set ℝ, AwayZero U → MeasurableSet U →
      ξ.N ω (D.markSlab t U) = jumpCount (fun s => L D s ω) t U := by
  filter_upwards [ae_all_iff.mpr (h.history hw D)] with ω hω
  intro t U hu hm
  obtain ⟨T,hT⟩ := exists_nat_ge t
  exact (hω T).count_eq hT hu hm

/-- Diffuse time prevents simultaneous points, even without bounding the space
or imposing a mark threshold. The null set does not depend on the time. -/
theorem no_simultaneous_marks (hw : ξ.White) :
    ∀ᵐ ω ∂P, ∀ a : ℝ, ξ.N ω {z | stamp z = a} ≤ 1 := by
  obtain ⟨L,hL⟩ := basisPaths_exists hw
  filter_upwards [ae_all_iff.mpr (fun k => ae_all_iff.mpr
      (hL.history hw (spaceWindow d k))),marks_nonzero_ae ξ,ξ.positiveTimes] with ω he hz hp
  intro a
  rcases le_or_gt a 0 with ha|ha
  · exact le_of_eq_of_le (measure_mono_null
      (fun z h => show z.1.1 ≤ 0 from (show stamp z = a from h).le.trans ha) hp) zero_le_one
  let s := a.toNNReal
  obtain ⟨T,hT⟩ := exists_nat_ge s
  have hm : Monotone (fun k => (spaceWindow d k).fullFiber s) :=
    fun _ _ h _ hx => ⟨⟨hx.1.1,spaceWindow_mono d h hx.1.2⟩,hx.2⟩
  have hsub : {z : Mark d | stamp z = a} ≤ᵐ[ξ.N ω] ⋃ k, (spaceWindow d k).fullFiber s := by
    filter_upwards [hz] with z h₀
    intro hx
    obtain ⟨i,hi⟩ := spaceWindow_cover z.1.2
    refine mem_iUnion.mpr ⟨i,⟨?_,hi⟩,h₀⟩
    change stamp z = (a.toNNReal:ℝ)
    rw [Real.coe_toNNReal _ ha.le]
    exact hx
  refine (measure_mono_ae hsub).trans ?_
  rw [hm.measure_iUnion]
  exact iSup_le fun k => (he k T).full_bound (Real.toNNReal_pos.mpr ha) hT

end BJ2026
