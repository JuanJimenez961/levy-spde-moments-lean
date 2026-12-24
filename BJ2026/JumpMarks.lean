module

public import BJ2026.JumpHistory

/-!
# Recovering marks from cells containing at most one atom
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

def markInterior (U : Set ℝ) (δ : ℝ) : Set ℝ := {z | ∀ y, |z-y| < δ → y ∈ U}

theorem markInterior_closed (U : Set ℝ) (δ : ℝ) : IsClosed (markInterior U δ) := by
  have he : markInterior U δ = ⋂ y ∈ Uᶜ, {z | δ ≤ |z-y|} := by
    ext z
    simp only [markInterior,mem_ofPred_eq,mem_iInter,mem_compl_iff]
    exact ⟨fun h y hy => le_of_not_gt (fun e => hy (h y e)),
      fun h y he => by_contra fun hn => he.not_ge (h y hn)⟩
  rw [he]
  exact isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_id.sub continuous_const).abs

theorem markInterior_subset (hd : 0 < δ) : markInterior U δ ⊆ U := by
  intro z hz
  exact hz z (by simpa using hd)

theorem markInterior_mono (h : ε ≤ δ) : markInterior U δ ⊆ markInterior U ε :=
  fun _ hz y hy => hz y (hy.trans_le h)

theorem markInterior_cover (hu : IsOpen U) :
    ⋃ m, markInterior U (2 * mesh m) = U := by
  refine Subset.antisymm (iUnion_subset fun m => markInterior_subset
    (mul_pos two_pos (mesh_pos m))) ?_
  intro z hz
  obtain ⟨ε,he,hs⟩ := Metric.isOpen_iff.mp hu z hz
  have ht : Tendsto (fun m => 2 * mesh m) atTop (𝓝 0) := by
    simpa using mesh_zero.const_mul 2
  obtain ⟨m,hm⟩ := (ht.eventually_lt_const he).exists
  exact mem_iUnion.mpr ⟨m,fun y hy => hs (by
    rw [Metric.mem_ball,dist_comm,Real.dist_eq]; exact hy.trans hm)⟩

def AwayZero (U : Set ℝ) := ∃ ε > 0, ∀ z ∈ U, ε ≤ |z|

theorem AwayZero.zero_out (hu : AwayZero U) : (0:ℝ) ∉ U := by
  obtain ⟨ε,he,hh⟩ := hu
  exact fun h => he.not_ge (by simpa using hh 0 h)

def markHit (U : Set ℝ) (y : ℝ) : ℝ≥0∞ := U.indicator (fun _ => 1) y

theorem markHit_le {a b : ℝ} (h : a ∈ U → b ∈ V) : markHit U a ≤ markHit V b := by
  by_cases ha : a ∈ U
  · simp [markHit,ha,h ha]
  simp [markHit,ha]

theorem markHit_compare {a b : ℝ} (h : |a-b| < δ) (U : Set ℝ) :
    markHit (markInterior U (2*δ)) b ≤ markHit (markInterior U δ) a ∧
    markHit (markInterior U δ) a ≤ markHit U b := by
  refine ⟨markHit_le (fun he y hy => he y ?_),markHit_le (fun he => he b h)⟩
  rw [abs_lt] at h hy ⊢
  constructor <;> linarith

theorem count_single_mark {A : Set (Mark d)}
    (hg : ∀ S, N S < 1 → N S = 0) (ha : N A ≤ 1)
    (hm : MeasurableSet U) (hz : (0:ℝ) ∉ U) :
    N ((Prod.snd ⁻¹' U) ∩ A) = markHit U (∫ z in A, z.2 ∂N) := by
  rw [← Measure.restrict_apply (measurable_snd hm)]
  rcases ha.lt_or_eq with h|h
  · rw [Measure.restrict_eq_zero.mpr (hg A h)]
    simp [markHit,hz]
  obtain ⟨z,he⟩ := oneAtomDirac hg h
  rw [he,integral_dirac,Measure.dirac_apply' _ (measurable_snd hm)]
  by_cases h : z.2 ∈ U <;> simp [markHit,h]

end BJ2026
