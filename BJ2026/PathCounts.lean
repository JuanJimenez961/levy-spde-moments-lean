module

public import BJ2026.JumpPartition

/-!
# Pathwise recovery of counts for open sets of marks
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

def pathCount (x : ℝ≥0 → ℝ) (t : ℝ≥0) (T : ℕ) (U : Set ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range (T * 2^n), markHit U (sampleDelta x t n j)

theorem delta_approx {y : ℝ≥0 → ℝ} (ht : t ≤ (T:ℝ≥0)) (he : ε ≤ δ / 4)
    (ha : ∀ u ≤ (T:ℝ≥0), |x u - (c * u + y u)| < ε) (hn : |c| * mesh n < ε) (j : ℕ) :
    |sampleDelta x t n j - sampleDelta y t n j| < δ := by
  have h₀ := ha _ ((min_le_left t (time n j)).trans ht)
  have h₁ := ha _ ((min_le_left t (time n (j+1))).trans ht)
  have hc := (mul_le_mul_of_nonneg_left (clipped_step t n j) (abs_nonneg c)).trans_lt hn
  rw [← abs_mul,mul_sub] at hc
  unfold sampleDelta clippedTime at *
  rw [abs_lt] at h₀ h₁ hc ⊢
  constructor <;> linarith

theorem JumpHistory.pathCount_bounds (h : JumpHistory ξ D T N x)
    (ht : t ≤ (T:ℝ≥0)) (hd : 0 < δ) (hu : AwayZero U) (hm : MeasurableSet U) :
    ∀ᶠ n in atTop, N (D.markSlab t (markInterior U (2*δ))) ≤
      pathCount x t T (markInterior U δ) n ∧
      pathCount x t T (markInterior U δ) n ≤ N (D.markSlab t U) := by
  obtain ⟨r,hr,hu⟩ := hu
  let ε := min r (δ / 4)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨k,c,hk,ha⟩ := h.approx ε he
  have hs : U ⊆ activeMarks id k := fun z hz => hk.trans_le
    ((min_le_left _ _).trans (hu z hz))
  have hh := (markInterior_subset (U := U) (mul_pos two_pos hd)).trans hs
  have hz : Tendsto (fun n => |c| * mesh n) atTop (𝓝 0) := by
    simpa using mesh_zero.const_mul |c|
  filter_upwards [h.clear k,hz.eventually_lt_const he] with n hc hn
  rw [h.partition ht hs hm hc,h.partition ht hh (markInterior_closed _ _).measurableSet hc]
  have hb (j : ℕ) := markHit_compare (delta_approx ht (min_le_right _ _) ha hn j) U
  exact ⟨Finset.sum_le_sum (fun i _ => (hb i).1),Finset.sum_le_sum (fun i _ => (hb i).2)⟩

def recoveredCount (x : ℝ≥0 → ℝ) (t : ℝ≥0) (T : ℕ) (U : Set ℝ) :=
  ⨆ m, liminf (pathCount x t T (markInterior U (mesh m))) atTop

theorem JumpHistory.recover (h : JumpHistory ξ D T N x) (ht : t ≤ (T:ℝ≥0))
    (hu : AwayZero U) (hm : IsOpen U) :
    N (D.markSlab t U) = recoveredCount x t T U := by
  have hb (m : ℕ) := h.pathCount_bounds ht (mesh_pos m) hu hm.measurableSet
  have hmono : Monotone (fun m => D.markSlab t (markInterior U (2 * mesh m))) := by
    intro i j hij z hz
    have hs : mesh j ≤ mesh i := pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
    exact ⟨hz.1,markInterior_mono (by gcongr : 2 * mesh j ≤ 2 * mesh i) hz.2⟩
  have he : ⋃ m, D.markSlab t (markInterior U (2 * mesh m)) = D.markSlab t U := by
    unfold NoiseSet.markSlab
    rw [← prod_iUnion,markInterior_cover hm]
  apply le_antisymm
  · rw [← he,hmono.measure_iUnion]
    exact iSup_mono fun m => le_liminf_of_le (h := (hb m).mono fun _ hn => hn.1)
  exact iSup_le fun m => liminf_le_of_frequently_le
    ((hb m).mono fun _ hn => hn.2).frequently

abbrev whitePast (L : NoiseSet d → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ (D : NoiseSet d) (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (L D s) inferInstance

omit [MeasurableSpace Ω] in
theorem whitePast_meas (L : NoiseSet d → ℝ≥0 → Ω → ℝ) (D : NoiseSet d) (hs : s ≤ t) :
    Measurable[whitePast L t] (L D s) :=
  measurable_iff_comap_le.mpr <| le_iSup_of_le D <| le_iSup_of_le s <| le_iSup_of_le hs le_rfl

omit [MeasurableSpace Ω] in
theorem recoveredCount_meas (L : NoiseSet d → ℝ≥0 → Ω → ℝ) (D : NoiseSet d) (t : ℝ≥0)
    (T : ℕ) (U : Set ℝ) :
    Measurable[whitePast L t] (fun ω => recoveredCount (fun s => L D s ω) t T U) := by
  apply Measurable.iSup
  intro m
  apply Measurable.liminf
  intro n
  apply Finset.measurable_sum
  intro j _
  have hf (i : ℕ) : Measurable[whitePast L t] (L D (clippedTime t n i)) :=
    whitePast_meas L D (min_le_left _ _)
  exact (measurable_const.indicator (markInterior_closed _ _).measurableSet).comp
    ((hf (j+1)).sub (hf j))

theorem BasisPaths.open_count (h : BasisPaths ξ L) (hw : ξ.White)
    (D : NoiseSet d) (hst : s ≤ t) (hu : AwayZero U) (hm : IsOpen U) :
    EventuallyMeasurable (whitePast L t) (ae P) (fun ω => ξ.N ω (D.markSlab s U)) := by
  obtain ⟨T,hT⟩ := exists_nat_ge s
  have hle : whitePast L s ≤ whitePast L t := iSup_le fun E => iSup_le fun a =>
    iSup_le fun ha => (whitePast_meas L E (ha.trans hst)).comap_le
  apply ((recoveredCount_meas L D s T U).mono hle le_rfl).eventuallyMeasurable_of_eventuallyEq
  filter_upwards [h.history hw D T] with ω hω
  exact hω.recover hT hu hm

end BJ2026
