module

public import BJ2026.ColoredAdditivity
public import LevyIntegration.Law.Independence
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.Martingale.Convergence

/-!
# Almost sure convergence of centered independent series with an L² limit
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Lp ℝ 2 P} {Y : Lp ℝ 2 P} {Z : ℕ → Ω → ℝ} {W : Ω → ℝ}

theorem independent_sums_martingale (h : iIndepFun Z P)
    (hm : ∀ i, StronglyMeasurable (Z i)) (hi : ∀ i, Integrable (Z i) P)
    (hc : ∀ i, (∫ ω, Z i ω ∂P) = 0) :
    Martingale (fun n => ∑ i ∈ Finset.range (n+1), Z i) (Filtration.natural Z hm) P := by
  refine martingale_of_condExp_sub_eq_zero_nat ?_ ?_ ?_
  · intro n
    exact Finset.stronglyMeasurable_sum _ fun i h =>
      (Filtration.stronglyAdapted_natural hm).stronglyMeasurable_le
        (Nat.le_of_lt_succ (Finset.mem_range.mp h))
  · intro n
    exact integrable_finsetSum' _ fun i _ => hi i
  · intro n
    rw [Finset.sum_range_succ,add_sub_cancel_left]
    simpa only [hc] using! iIndepFun.condExp_natural_ae_eq_of_lt hm h (Nat.lt_succ_self n)

theorem independent_L2_ae (h : iIndepFun (fun n => ⇑(X n)) P)
    (hc : ∀ i, (∫ ω, X i ω ∂P) = 0) (hs : HasSum X Y) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ∑ i ∈ Finset.range n, X i ω) atTop (𝓝 (Y ω)) := by
  let S (n : ℕ) := ∑ i ∈ Finset.range n, X i
  let U (n : ℕ) := ∑ i ∈ Finset.range n, ⇑(X i)
  have hsum (n) : ⇑(S n) =ᵐ[P] U n := Lp.coeFn_finsetSum _ _
  have hm := independent_sums_martingale h (fun _ => Lp.stronglyMeasurable _)
    (fun i => (Lp.memLp (X i)).integrable (by norm_num)) hc
  have ht : Tendsto S atTop (𝓝 Y) := hs.tendsto_sum_nat
  have hb : ⨆ n, eLpNorm (U (n+1)) 1 P < ∞ := by
    obtain ⟨C,hC⟩ := ht.norm.bddAbove_range
    refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := C))
    rw [← eLpNorm_congr_ae (hsum (n+1))]
    exact (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
      (by rw [← Lp.eNorm_def,← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hC (mem_range_self (n+1))))
  obtain ⟨j,hj,hlim⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' S Y).mp ht)).exists_seq_tendsto_ae
  filter_upwards [hm.submartingale.exists_ae_tendsto_of_bdd hb,
    ae_all_iff.mpr hsum,hlim] with ω hω hsω hl
  obtain ⟨c,hc'⟩ := hω
  have he (n) : S n ω = ∑ i ∈ Finset.range n, X i ω := by
    simp only [hsω n,U,Finset.sum_apply]
  have hl' : Tendsto (fun n => ∑ i ∈ Finset.range n, X i ω) atTop (𝓝 c) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [Finset.sum_apply] using hc'
  simp_rw [he] at hl
  rwa [← tendsto_nhds_unique (hl'.comp hj.tendsto_atTop) hl]

theorem independent_L2_versions (h : iIndepFun Z P) (hz : ∀ i, MemLp (Z i) 2 P)
    (hw : MemLp W 2 P) (hc : ∀ i, (∫ ω, Z i ω ∂P) = 0)
    (hs : HasSum (fun i => (hz i).toLp _) (hw.toLp _)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ∑ i ∈ Finset.range n, Z i ω) atTop (𝓝 (W ω)) := by
  have h' := iIndepFun.congr (fun i => (hz i).coeFn_toLp.symm) h
  have hl := independent_L2_ae h' (fun i => (integral_congr_ae (hz i).coeFn_toLp).trans (hc i)) hs
  filter_upwards [hl,ae_all_iff.mpr (fun i => (hz i).coeFn_toLp),hw.coeFn_toLp] with ω h₁ h₂ h₃
  simpa only [h₂,h₃] using h₁

end BJ2026
