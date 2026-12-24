module

public import BJ2026.WhiteFiltration

/-!
# Isolation of a jump at a fixed path time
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

theorem time_bracket (hs : 0 < s) (ht : s ≤ (T:ℝ≥0)) (n : ℕ) :
    ∃ j < T * 2^n, time n j < s ∧ s ≤ time n (j+1) := by
  have he : ∃ j, s ≤ time n j := ⟨T * 2^n,by rw [time_end]; exact ht⟩
  have hl := Nat.find_min' he (m := T * 2^n) (by rw [time_end]; exact ht)
  have hh := Nat.find_spec he
  have hm := @Nat.find_min _ _ he
  cases h : Nat.find he with
  | zero => rw [h,time_zero] at hh; exact False.elim (hs.not_ge hh)
  | succ j =>
    rw [h] at hl hh hm
    exact ⟨j,hl,lt_of_not_ge (hm (Nat.lt_succ_self j)),hh⟩

def Box.fiber (B : Box ξ) (s : ℝ≥0) : Set (Mark d) :=
  ({(s:ℝ)} ×ˢ B.D) ×ˢ B.J

theorem Box.fiber_sub (B : Box ξ) (h₀ : time n j < s) (h₁ : s ≤ time n (j+1)) :
    B.fiber s ⊆ B.bin n j := by
  rintro z ⟨⟨he,hz⟩,hu⟩
  change z.1.1 = (s:ℝ) at he
  exact ⟨⟨by rw [he]; exact ⟨h₀,h₁⟩,hz⟩,hu⟩

theorem Box.fiber_limit (B : Box ξ) (s : ℝ≥0) (z : Mark d) :
    ∀ᶠ u in 𝓝[<] s, z ∈ B.cell u s ↔ z ∈ B.fiber s := by
  rcases lt_or_ge z.1.1 (s:ℝ) with h|h
  · have ht : Tendsto (fun u : ℝ≥0 => (u:ℝ)) (𝓝[<] s) (𝓝 (s:ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds NNReal.continuous_coe.continuousAt
    filter_upwards [ht.eventually_const_lt h] with u hu
    simp [cell,fiber,h.ne,hu.not_gt]
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have he : (u:ℝ) < z.1.1 :=
      (NNReal.coe_lt_coe.mpr (show u < s from hu)).trans_le h
    simp [cell,fiber,he]
    exact fun _ _ => ⟨fun hl => le_antisymm hl h,le_of_eq⟩

theorem JumpHistory.fiber_bound (h : JumpHistory ξ D T N x) (hs : 0 < s)
    (ht : s ≤ (T:ℝ≥0)) (k : ℕ) : N ((D.jumpBox ξ T k).fiber s) ≤ 1 := by
  obtain ⟨n,hn⟩ := (h.clear k).exists
  obtain ⟨j,hj,h₀,h₁⟩ := time_bracket hs ht n
  exact (measure_mono (Box.fiber_sub _ h₀ h₁)).trans (hn j hj)

theorem JumpHistory.fiber_eventually (h : JumpHistory ξ D T N x) (hs : 0 < s)
    (ht : s ≤ (T:ℝ≥0)) (k : ℕ) :
    ∀ᶠ u in 𝓝[<] s, N.restrict ((D.jumpBox ξ T k).cell u s) =
      N.restrict ((D.jumpBox ξ T k).fiber s) := by
  classical
  let B := D.jumpBox ξ T k
  obtain ⟨n,hn⟩ := (h.clear k).exists
  obtain ⟨j,hj,h₀,h₁⟩ := time_bracket hs ht n
  have hsub : ∀ᶠ u in 𝓝[<] s, B.cell u s ⊆ B.bin n j := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h₀)] with u hu
    intro z hz
    have hle : (time n j:ℝ) ≤ u := NNReal.coe_le_coe.mpr (le_of_lt hu)
    exact ⟨⟨⟨hle.trans_lt hz.1.1.1,hz.1.1.2.trans (show (s:ℝ) ≤ time n (j+1) from h₁)⟩,
      hz.1.2⟩,hz.2⟩
  have hf := B.fiber_sub h₀ h₁
  rcases (hn j hj).lt_or_eq with ha|ha
  · filter_upwards [hsub] with u hu
    rw [Measure.restrict_eq_zero.mpr (measure_mono_null hu (h.gap _ ha)),
      Measure.restrict_eq_zero.mpr (measure_mono_null hf (h.gap _ ha))]
  obtain ⟨z,hz⟩ := oneAtomDirac h.gap ha
  filter_upwards [hsub,B.fiber_limit s z] with u hu he
  rw [← Measure.restrict_restrict_of_subset hu,← Measure.restrict_restrict_of_subset
    (μ := N) hf,hz,restrict_dirac,restrict_dirac]
  simp only [he]

end BJ2026
