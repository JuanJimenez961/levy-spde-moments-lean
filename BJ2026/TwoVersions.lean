module

public import BJ2026.ShiftNoise

/-!
# A common predictable approximation for two coupled fields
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


open TopologicalSpace

def densePoint (d : ℕ) := denseSeq (ST d)

theorem dense_earlier (ha : 0 < a.1) {s : Set (ST d)} (hs : s ∈ 𝓝 a) :
    ∃ j, (densePoint d j).1 ∈ Ioo 0 a.1 ∧ densePoint d j ∈ s := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp hs
  let B := {u : ST d | u.1 ∈ Ioo 0 a.1}
  have ho : IsOpen B := isOpen_Ioo.preimage continuous_fst
  obtain ⟨t,h1,h2⟩ := exists_between (max_lt ha (sub_lt_self _ hr))
  have hn : (B ∩ Metric.ball a r).Nonempty := by
    refine ⟨(t,a.2),⟨(le_max_left _ _).trans_lt h1,h2⟩,?_⟩
    have ht := (le_max_right _ _).trans_lt h1
    rw [Metric.mem_ball,Prod.dist_eq]
    simp only [Real.dist_eq,dist_self,max_lt_iff]
    exact ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,hr⟩
  obtain ⟨j,hj⟩ := (denseRange_denseSeq (ST d)).exists_mem_open (ho.inter Metric.isOpen_ball) hn
  exact ⟨j,hj.1,he hj.2⟩

def deviation (P : Measure Ω) (Z : LevyIntegration.Field d Ω) (u : ST d) (ε : ℝ≥0∞)
    (a : ST d) := P {ω | ε ≤ edist (Z (u,ω)) (Z (a,ω))}

theorem deviation_meas [SFinite P] (hz : Measurable Z) (u : ST d) (ε : ℝ≥0∞) :
    Measurable (deviation P Z u ε) :=
  measurable_measure_prodMk_left (measurableSet_le measurable_const
    (((pt_meas hz u).comp measurable_snd).edist hz))

theorem deviation_small (hc : MeanContinuous P Z) (a : ST d) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∀ᶠ u in 𝓝 a, deviation P Z u ε a < ε := by
  have hm : TendstoInMeasure P (pt Z) (𝓝 a) (pt Z a) :=
    tendstoInMeasure_of_tendsto_eLpNorm (ENNReal.ofReal_ne_zero_iff.mpr
      (by norm_num : (0:ℝ) < 2)) (hc a)
  exact (hm ε he).eventually (gt_mem_nhds he)

def tol (n : ℕ) := (2⁻¹:ℝ≥0∞)^n

theorem tol_pos (n : ℕ) : 0 < tol n :=
  pos_iff_ne_zero.mpr (pow_ne_zero _ (by simp : (2⁻¹:ℝ≥0∞) ≠ 0))

theorem deviation_ae {f : ℕ → ST d}
    (h : ∀ n, deviation P Z (f n) (tol n) a < tol n) :
    ∀ᵐ ω ∂P, Tendsto (fun n => Z (f n,ω)) atTop (𝓝 (Z (a,ω))) := by
  let B (n : ℕ) := {ω | tol n ≤ edist (Z (f n,ω)) (Z (a,ω))}
  have hs : ∑' n, P (B n) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∑' n, tol n) ?_ (tsum_le_tsum fun n => (h n).le)
    simp [tol,ENNReal.tsum_geometric,ENNReal.one_sub_inv_two]
  have ht : Tendsto tol atTop (𝓝 0) := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)
  filter_upwards [ae_eventually_notMem hs] with ω hω
  refine EMetric.tendsto_nhds.mpr (fun ε he => ?_)
  filter_upwards [ht.eventually (gt_mem_nhds he),hω] with n hn h'
  exact lt_trans (lt_of_not_ge h') hn

theorem simultaneous_indices [SFinite P] (hz : Measurable Z) (hy : Measurable Y)
    (h : MeanContinuous P Z) (g : MeanContinuous P Y) :
    ∃ j : ℕ → ST d → ℕ, (∀ n, Measurable (j n)) ∧ ∀ a, 0 < a.1 →
      let u (n : ℕ) := densePoint d (j n a)
      (∀ n, (u n).1 ∈ Ioo 0 a.1) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n => Z (u n,ω)) atTop (𝓝 (Z (a,ω)))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n => Y (u n,ω)) atTop (𝓝 (Y (a,ω)))) := by
  classical
  let B (n : ℕ) (a : ST d) (k : ℕ) := a.1 ≤ 0 ∨
    (densePoint d k).1 ∈ Ioo 0 a.1 ∧
    deviation P Z (densePoint d k) (tol n) a < tol n ∧
    deviation P Y (densePoint d k) (tol n) a < tol n
  have hex (n : ℕ) (a : ST d) : ∃ k, B n a k := by
    rcases le_or_gt a.1 0 with ha | ha
    · exact ⟨0,Or.inl ha⟩
    have he := (deviation_small h a (tol_pos n)).and (deviation_small g a (tol_pos n))
    obtain ⟨j,hj⟩ := dense_earlier ha he
    exact ⟨j,Or.inr hj⟩
  have hm (n k : ℕ) : MeasurableSet {a | B n a k} :=
    (measurableSet_le measurable_fst measurable_const).union
      (((MeasurableSet.const _).inter (measurableSet_lt measurable_const measurable_fst)).inter
        ((measurableSet_lt (deviation_meas hz _ _) measurable_const).inter
          (measurableSet_lt (deviation_meas hy _ _) measurable_const)))
  refine ⟨fun n a => Nat.find (hex n a),fun n => measurable_find (hex n) (hm n),fun a ha => ?_⟩
  have hb (n) := (Nat.find_spec (hex n a)).resolve_left ha.not_ge
  exact ⟨fun n => (hb n).1,deviation_ae (fun n => (hb n).2.1),
    deviation_ae (fun n => (hb n).2.2)⟩

end BJ2026
