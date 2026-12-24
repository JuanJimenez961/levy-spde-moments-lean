module

public import BJ2026.SeriesPeak

/-!
# Identification of the exponential rate from the normalized resolvent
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

theorem even_peak_grid (hd : 0 < δ) (ha : 0 < α) (ht : 2*δ/α ≤ t) :
    ∃ n : ℕ, peakTime δ α (2*n+2) ≤ t ∧ t-2*δ/α ≤ peakTime δ α (2*n+2) := by
  let r := 2*δ/α
  have hr : 0 < r := by unfold r; positivity
  have hp : 0 < ⌊t/r⌋₊ := Nat.floor_pos.mpr ((one_le_div hr).mpr ht)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  refine ⟨n,?_⟩
  have hl := Nat.floor_le (show 0 ≤ t/r from le_trans zero_le_one ((one_le_div hr).mpr ht))
  have hu := Nat.lt_floor_add_one (t/r)
  rw [hn] at hl hu
  have he : peakTime δ α (2*n+2) = ((n+1:ℕ):ℝ) * r := by
    unfold peakTime r
    push_cast
    ring
  rw [he]
  exact ⟨(le_div_iff₀ hr).mp hl,by change t-r ≤ _; linarith [(div_lt_iff₀ hr).mp hu]⟩

variable [IsSFiniteKernel G]

theorem NormalizedSeries.lower (S : NormalizedSeries G h δ γ b) (hd : 0 < d)
    (A : SpectralPair κ h) (hn : ∀ x, 0 ≤ κ x) (D : Dalang h) (H : HomogeneousSpectrum h a)
    (hC : 0 < C) (hc : c ≠ ∞) (ha : 0 < α) (ht : α < criticalRate δ γ b c (rho h)) :
    ∃ K : ℝ≥0∞, 0 < K ∧ ∀ᶠ t in atTop, K * expo α t ≤ momentSeries G h C c t := by
  obtain ⟨β,hab,hb⟩ := exists_between ht
  obtain ⟨M,hM,he⟩ := S.even hd A hn D H hc (ha.trans hab) hb
  let r := 2*δ/α
  let K := C * (M / peakFactor α β)
  have hK : 0 < K := pos_iff_ne_zero.mpr (mul_ne_zero hC.ne'
    (ENNReal.div_pos hM.ne' (peakFactor_finite hab)).ne')
  refine ⟨K * expo (-α) r,pos_iff_ne_zero.mpr
    (mul_ne_zero hK.ne' (expo_pos _ _).ne'),?_⟩
  filter_upwards [eventually_ge_atTop r] with t ht
  obtain ⟨n,h₁,h₂⟩ := even_peak_grid S.degree ha ht
  have hp := peak_pos S.degree ha (show 0 < 2*n+2 by omega)
  rw [mul_assoc,mul_comm (expo (-α) r),← expo_sub]
  exact (mul_le_mul_right (expo_mono ha.le h₂) K).trans
    ((S.peak_lower S.degree ha hab (by omega) (he n) C).trans
      (S.mono S.degree.le C c hp (hp.trans_le h₁) h₁))

theorem NormalizedSeries.limit (S : NormalizedSeries G h δ γ b) (hd : 0 < d)
    (A : SpectralPair κ h) (hn : ∀ x, 0 ≤ κ x) (D : Dalang h) (H : HomogeneousSpectrum h a)
    (hC : 0 < C) (hC' : C ≠ ∞) (hc : c ≠ ∞) :
    Tendsto (scaledLog (momentSeries G h C c)) atTop
      (𝓝 (criticalRate δ γ b c (rho h) : EReal)) := by
  refine scaledLog_limit (S.mono S.degree.le _ _) ?_ hC (series_constant_le _ _ _ _)
    (fun _ => S.integrable hd A hn D hC' hc) (fun _ => S.lower hd A hn D H hC hc)
  exact mul_nonneg S.rate.le (Real.rpow_nonneg ENNReal.toReal_nonneg _)

end BJ2026
