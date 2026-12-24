module

public import BJ2026.JumpFiber

/-!
# The jump of the integral equals the mark on the time fiber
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

def pathJump (x : ℝ≥0 → ℝ) (s : ℝ≥0) := x s - x.leftLim s

def NoiseSet.fullFiber (D : NoiseSet d) (s : ℝ≥0) : Set (Mark d) :=
  ({(s:ℝ)} ×ˢ D.region) ×ˢ {z : ℝ | z ≠ 0}

theorem NoiseSet.fiber_mono (D : NoiseSet d) (ξ : Noise d P) (T : ℕ) (s : ℝ≥0) :
    Monotone (fun k => (D.jumpBox ξ T k).fiber s) :=
  fun _ _ h _ hz => ⟨hz.1,active_mono h hz.2⟩

theorem NoiseSet.fiber_cover (D : NoiseSet d) (ξ : Noise d P) (T : ℕ) (s : ℝ≥0) :
    ⋃ k, (D.jumpBox ξ T k).fiber s = D.fullFiber s := by
  ext z
  constructor
  · intro h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    exact ⟨hk.1,active_ne_zero hk.2⟩
  · rintro ⟨ha,hz⟩
    obtain ⟨k,hk⟩ := active_cover hz
    exact mem_iUnion.mpr ⟨k,ha,hk⟩

theorem JumpHistory.full_bound (h : JumpHistory ξ D T N x) (hs : 0 < s)
    (ht : s ≤ (T:ℝ≥0)) : N (D.fullFiber s) ≤ 1 := by
  rw [← D.fiber_cover ξ T,(D.fiber_mono ξ T s).measure_iUnion]
  exact iSup_le (h.fiber_bound hs ht)

theorem JumpHistory.stabilizes (h : JumpHistory ξ D T N x) (hs : 0 < s)
    (ht : s ≤ (T:ℝ≥0)) :
    ∃ δ > 0, ∀ k : ℕ, 1 / ((k:ℝ) + 1) < δ →
      N.restrict ((D.jumpBox ξ T k).fiber s) = N.restrict (D.fullFiber s) := by
  classical
  have hsub (k : ℕ) : (D.jumpBox ξ T k).fiber s ⊆ D.fullFiber s :=
    fun _ hz => ⟨hz.1,active_ne_zero hz.2⟩
  rcases (h.full_bound hs ht).lt_or_eq with ha|ha
  · refine ⟨1,one_pos,fun k _ => ?_⟩
    rw [Measure.restrict_eq_zero.mpr (h.gap _ ha),
      Measure.restrict_eq_zero.mpr (measure_mono_null (hsub k) (h.gap _ ha))]
  obtain ⟨z,hz⟩ := oneAtomDirac h.gap ha
  have hm : MeasurableSet (D.fullFiber s) :=
    ((measurableSet_singleton _).prod D.meas).prod
      (measurableSet_singleton (0:ℝ)).compl
  have he := ae_restrict_mem (μ := N) hm
  rw [hz,ae_dirac_eq] at he
  change z ∈ D.fullFiber s at he
  refine ⟨|z.2|,abs_pos.mpr he.2,fun k hk => ?_⟩
  have hh : z ∈ (D.jumpBox ξ T k).fiber s := ⟨he.1,hk⟩
  rw [← Measure.restrict_restrict_of_subset (hsub k),hz,restrict_dirac,ite_eq_left hh]

theorem JumpHistory.jump_approx (h : JumpHistory ξ D T N x) (hs : 0 < s)
    (ht : s ≤ (T:ℝ≥0))
    (ha : ∀ u ≤ (T:ℝ≥0), |x u - (c * u + (D.jumpBox ξ T k).jumpSum N u)| < ε) :
    |pathJump x s - ∫ z in (D.jumpBox ξ T k).fiber s, z.2 ∂N| ≤ 2 * ε := by
  let _ := nhdsLT_neBot_of_exists_lt ⟨0,hs⟩
  let B := D.jumpBox ξ T k
  let I := ∫ z in B.fiber s, z.2 ∂N
  have hu : Tendsto (fun u : ℝ≥0 => (u:ℝ)) (𝓝[<] s) (𝓝 (s:ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds NNReal.continuous_coe.continuousAt
  have hl : Tendsto (fun u => |(x s - x u) - (c * s - c * u + I)|)
      (𝓝[<] s) (𝓝 |pathJump x s - I|) := by
    simpa only [sub_self,zero_add,pathJump] using!
      ((tendsto_const_nhds (x := x s) |>.sub (h.cadlag.tendsto_nhdsLT_leftLim s)).sub
        ((tendsto_const_nhds (x := c * s) |>.sub (hu.const_mul c)).add_const I)).abs
  apply le_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin,h.fiber_eventually hs ht k] with u hu he
  have hle : u ≤ s := le_of_lt hu
  have hd := B.jumpSum_sub (h.finite k) hle ht
  rw [he] at hd
  have h₀ := ha u (hle.trans ht)
  have h₁ := ha s ht
  dsimp only [I]
  rw [← hd]
  rw [abs_lt] at h₀ h₁
  rw [abs_le]
  unfold B at *
  constructor <;> linarith

theorem JumpHistory.jump_eq (h : JumpHistory ξ D T N x) (hs : 0 < s)
    (ht : s ≤ (T:ℝ≥0)) :
    pathJump x s = ∫ z in D.fullFiber s, z.2 ∂N := by
  obtain ⟨δ,hδ,hd⟩ := h.stabilizes hs ht
  by_contra he
  let r := |pathJump x s - ∫ z in D.fullFiber s, z.2 ∂N|
  have hr : 0 < r := abs_pos.mpr (sub_ne_zero.mpr he)
  obtain ⟨k,c,hk,ha⟩ := h.approx (min δ (r / 3)) (by positivity)
  have hb := h.jump_approx hs ht ha
  rw [hd k (hk.trans_le (min_le_left _ _))] at hb
  change r ≤ 2 * min δ (r / 3) at hb
  linarith [min_le_right δ (r / 3)]

end BJ2026
