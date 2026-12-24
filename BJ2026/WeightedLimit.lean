module

public import BJ2026.WeightedPicard

/-!
# Summable Picard differences and convergence at every admissible rate
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {Z Y U : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)}
    {p q t T β η : ℝ} {C : ℝ≥0∞} {a : ST d}

variable {ν : Measure ℝ} {μ μ' : Measure ℝ} {α : ℝ}

variable {e : Equation} {V : LevyIntegration.Field d Ω} {L : ℝ≥0} {f : ℝ → ℝ} {D : ℝ≥0∞}


variable {M H : ℝ → ℝ≥0∞} {X : ℕ → LevyIntegration.Field d Ω} {K : ℝ≥0∞}

theorem geometric_nn {w : ℕ → ℝ≥0∞} (hw : w 0 ≠ ∞) (hc : C < 1)
    (hs : ∀ n, w n ≠ ∞ → w (n+1) ≤ C * w n) :
    (∀ n, w n ≠ ∞) ∧ (∑' n, w n) ≠ ∞ ∧ Tendsto w atTop (𝓝 0) := by
  have ht (n : ℕ) : C^n * w 0 ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (hc.trans ENNReal.one_lt_top).ne) hw
  have h (n : ℕ) : w n ≤ C^n * w 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact (hs n (ne_top_of_le_ne_top (ht n) ih)).trans (mul_le_mul_right ih _)
  refine ⟨fun n => ne_top_of_le_ne_top (ht n) (h n),?_,?_⟩
  · apply ne_top_of_le_ne_top _ (tsum_le_tsum h)
    rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hc).ne') hw
  have hlim := en_mul_zero hw (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc)
  exact en_zero_le hlim (Eventually.of_forall fun n => (h n).trans_eq (mul_comm _ _))

variable [IsSFiniteKernel G]

theorem Picard.weighted_series (h : Picard ξ G κ e X) (hw : ξ.White) (b : KernelData G κ)
    (hb : e.b = 0) (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞)
    (hβ : β ∈ admissibleRates ξ.ν G κ e.Lσ p) :
    (∑' n, weightedNorm P p β (increments X n)) ≠ ∞ ∧
    ∀ n, weightedNorm P p β (increments X (n+1)) ≤
      contraction ξ.ν G κ e.noDrift p dt β * weightedNorm P p β (increments X n) := by
  obtain ⟨V,_,hv,_⟩ := additive_exists hw b
  have hc := (contraction_iff (G := G) (κ := κ) (ν := ξ.ν) (β := β)
    e (zero_lt_two.trans_le hp)).mpr hβ.2.2
  have h₀ : weightedNorm P p β (increments X 0) ≠ ∞ := by
    rw [h.weighted_first b hv hb]
    exact ENNReal.mul_ne_top eNorm_ne_top
      (hv.weighted hw b.toLinearData hp hm hβ.1 hβ.2.1)
  have hs (n) (hf : weightedNorm P p β (increments X n) ≠ ∞) :
      weightedNorm P p β (increments X (n+1)) ≤
        contraction ξ.ν G κ e.noDrift p dt β * weightedNorm P p β (increments X n) :=
    ((h.step (n+1)).weighted_lip (h.step n) hw b hb (h.regular _).pred (h.regular _).pred
      (h.regular _).bound (h.regular _).bound hp hβ.1 hf).2
  obtain ⟨hfin,ht,_⟩ := geometric_nn (w := fun n => weightedNorm P p β (increments X n)) h₀ hc hs
  exact ⟨ht,fun n => hs n (hfin n)⟩

theorem Picard.weighted_limit (h : Picard ξ G κ e X) (hw : ξ.White) (b : KernelData G κ)
    (hz : Mild ξ G κ e Z) (hu : UniformMoment P 2 Z) (hb : e.b = 0)
    (hp : 2 ≤ p) (hm : markMoment ξ.ν p ≠ ∞)
    (hβ : β ∈ admissibleRates ξ.ν G κ e.Lσ p) :
    Tendsto (fun n => weightedNorm P p β (X n - Z)) atTop (𝓝 0) := by
  let _ := ξ.isProbability
  have hp' := zero_lt_two.trans_le hp
  have h₀ : weightedNorm P p β (X 0) ≠ ∞ := by
    rw [h.start]
    exact (weightedNorm_const hp' hβ.1.le e.η).trans_ne eNorm_ne_top
  have h₁ := hz.weighted hw b hu hb hp hm hβ
  have hc := (contraction_iff (G := G) (κ := κ) (ν := ξ.ν) (β := β) e hp').mpr hβ.2.2
  have hf := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h₀,h₁⟩)
    (weightedNorm_sub (by linarith : 1 ≤ p) (X 0) Z)
  apply (geometric_nn (w := fun n => weightedNorm P p β (X n - Z)) hf hc ?_).2.2
  exact fun n hn => ((h.step n).weighted_lip hz.equation hw b hb (h.regular _).pred hz.pred
    (h.regular _).bound (hz.bounded zero_lt_two hu) hp hβ.1 hn).2

end BJ2026
