module

public import BJ2026.JumpWindow

/-!
# A single event for the cutoff paths and all time partitions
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

/-- Càdlàg versions of the basis on bounded Borel spatial sets. -/
structure BasisPaths (ξ : Noise d P) (L : NoiseSet d → ℝ≥0 → Ω → ℝ) : Prop where
  integral (D : NoiseSet d) : TestIntegral ξ D.unitTest (L D)
  cadlag (D : NoiseSet d) (ω : Ω) : IsCadlag (fun t => L D t ω)

theorem basisPaths_exists (hw : ξ.White) : ∃ L, BasisPaths ξ L := by
  choose L hL using fun D : NoiseSet d => white_test_levy hw D.unit_meas D.unit_mem
  exact ⟨L,fun D => (hL D).1,fun D => (hL D).2.2.2.1⟩

def Box.jumpSum (B : Box ξ) (N : Measure (Mark d)) (t : ℝ≥0) :=
  ∫ a in B.cell 0 t, a.2 ∂N

structure JumpHistory (ξ : Noise d P) (D : NoiseSet d) (T : ℕ)
    (N : Measure (Mark d)) (x : ℝ≥0 → ℝ) : Prop where
  gap : ∀ S, N S < 1 → N S = 0
  clear (k : ℕ) : ∀ᶠ n in atTop, ∀ j < (D.jumpBox ξ T k).size n,
    N ((D.jumpBox ξ T k).bin n j) ≤ 1
  finite (k : ℕ) : IntegrableOn Prod.snd (D.jumpBox ξ T k).all N
  cadlag : IsCadlag x
  approx (ε : ℝ) : 0 < ε → ∃ k : ℕ, ∃ c : ℝ, 1 / ((k:ℝ)+1) < ε ∧
    ∀ t ≤ (T:ℝ≥0), |x t - (c * t + (D.jumpBox ξ T k).jumpSum N t)| < ε

theorem BasisPaths.history (h : BasisPaths ξ L) (hw : ξ.White) (D : NoiseSet d) (T : ℕ) :
    ∀ᵐ ω ∂P, JumpHistory ξ D T (ξ.N ω) (fun t => L D t ω) := by
  have hx := h.integral D
  have hp := ξ.testField_predictable hx.meas
  have ha := hw.locally_admissible hp (ξ.testField_energy hx.meas hx.mem)
  obtain ⟨Y,hY,_,hC,l,hl,hu⟩ := ha.exists_cadlag_limit hp
  have he := hx.proc.indistinguishable hY
    (ae_of_all _ fun ω => (h.cadlag D ω).1) (ae_of_all _ fun ω => (hC ω).1)
  filter_upwards [ξ.ae_null_of_lt_one,ae_all_iff.mpr (fun k =>
    (D.jumpBox ξ T k).clear_eventually),(hp.upTo T).finite (ha T),hu,he] with ω hn hc hf hv hy
  refine ⟨hn,hc,?_,h.cadlag D ω,?_⟩
  · intro k
    rw [Box.all,← integrable_indicator_iff ((D.jumpBox ξ T k).measurable _ _),
      show (D.jumpBox ξ T k).T = T from rfl,← D.unit_above ξ T k T ω]
    exact (hf.2 k).1
  intro ε hε
  have ht := Metric.tendstoUniformlyOn_iff.mp (hv (T+1)) ε hε
  obtain ⟨j,hj,hj'⟩ := (ht.and ((tendsto_one_div_add_atTop_nhds_zero_nat.comp
    hl.tendsto_atTop).eventually_lt_const hε)).exists
  refine ⟨l j,D.cutoffSlope ξ (l j),hj',fun t hte => ?_⟩
  have hlt : t ∈ Iio ((↑(T+1):ℝ≥0)) := hte.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self _))
  have hr := hj t hlt
  rw [Real.dist_eq,D.unit_approx ξ T,← hy t] at hr
  exact hr

theorem Box.jumpSum_sub (B : Box ξ) (hf : IntegrableOn Prod.snd B.all N)
    (hst : s ≤ t) (ht : t ≤ B.T) :
    B.jumpSum N t - B.jumpSum N s = ∫ a in B.cell s t, a.2 ∂N := by
  rw [← B.diff_cell,setIntegral_sdiff (B.measurable _ _)
    (hf.mono_set (B.cell_mono ht)) (B.cell_mono hst)]
  rfl

end BJ2026
