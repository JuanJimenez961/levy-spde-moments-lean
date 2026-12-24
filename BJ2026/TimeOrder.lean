module

public import BJ2026.BoxTest
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Null time diagonals and countable strip covers

The intensity need not be finite in the mark or spatial variable.
The absence of ties comes entirely from Lebesgue time.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {n : ℕ}

theorem stamp_meas : Measurable (stamp (d := d)) := measurable_fst.fst

theorem stamp_pos (ξ : Noise d P) : ∀ᵐ a ∂ξ.intensity, 0 < stamp a := by
  let _ := ξ.sigmaFinite
  exact Measure.quasiMeasurePreserving_fst.ae
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi))

theorem stamp_ne (ξ : Noise d P) (r : ℝ) : ∀ᵐ a ∂ξ.intensity, stamp a ≠ r := by
  let _ := ξ.sigmaFinite
  have he : ∀ᵐ x : ℝ, x ≠ r := by simp [ae_iff]
  exact Measure.quasiMeasurePreserving_fst.ae
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae he))

theorem tensor_stamp_pos (ξ : Noise d P) (n : ℕ) :
    ∀ᵐ x ∂tensorMeasure ξ.intensity n, ∀ i, 0 < stamp (x i) :=
  ae_all_iff.mpr fun i =>
    (Measure.quasiMeasurePreserving_eval (fun _ => ξ.intensity) i).ae (stamp_pos ξ)

theorem tensor_stamp_injective (ξ : Noise d P) (n : ℕ) :
    ∀ᵐ x ∂tensorMeasure ξ.intensity n, Function.Injective (stamp ∘ x) := by
  cases n with
  | zero => exact ae_of_all _ fun _ i => Fin.elim0 i
  | succ n =>
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases he : j = i
    · exact ae_of_all _ fun _ _ => he.symm
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq he
    have h : ∀ᵐ z ∂ξ.intensity.prod (tensorMeasure ξ.intensity n),
        stamp (z.2 k) ≠ stamp z.1 := by
      have hm : MeasurableSet {z : Mark d × (Fin n → Mark d) | stamp (z.2 k) ≠ stamp z.1} :=
        (measurableSet_eq_fun (stamp_meas.comp
          ((measurable_pi_apply k).comp measurable_snd)) (stamp_meas.comp measurable_fst)).compl
      exact (Measure.ae_prod_iff_ae_ae hm).mpr (ae_of_all _ fun a =>
        (Measure.quasiMeasurePreserving_eval (fun _ => ξ.intensity) k).ae (stamp_ne ξ (stamp a)))
    filter_upwards [(measurePreserving_piFinSuccAbove (fun _ => ξ.intensity) i).quasiMeasurePreserving.ae h]
      with x hx
    exact fun e => (hx e.symm).elim

theorem sorted_stamp {x : Fin n → Mark d} (hi : Function.Injective (stamp ∘ x)) :
    ∃ σ : Equiv.Perm (Fin n), StrictMono (stamp ∘ (x ∘ σ)) := by
  let σ := Tuple.sort (stamp ∘ x)
  refine ⟨σ,fun i j hij => lt_of_le_of_ne (Tuple.monotone_sort (stamp ∘ x) hij.le) ?_⟩
  exact fun he => hij.ne (σ.injective (hi he))

theorem separating_times {x : Fin n → Mark d} (hp : ∀ i, 0 < stamp (x i))
    (hs : StrictMono (stamp ∘ x)) :
    ∃ q : Fin n → ℚ, ∀ j, ((q j:ℝ).toNNReal:ℝ) < stamp (x j) ∧
      ∀ i, i < j → stamp (x i) ≤ ((q j:ℝ).toNNReal:ℝ) := by
  have h (j : Fin n) : ∃ r : ℚ, ((r:ℝ).toNNReal:ℝ) < stamp (x j) ∧
      ∀ i, i < j → stamp (x i) ≤ ((r:ℝ).toNNReal:ℝ) := by
    by_cases hj : (Finset.Iio j).Nonempty
    · obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image _ (stamp ∘ x) hj
      obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (hs (Finset.mem_Iio.mp hk))
      refine ⟨r,?_,fun i hi => (hmax i (Finset.mem_Iio.mpr hi)).trans (hr.le.trans
        (Real.le_coe_toNNReal _))⟩
      rw [Real.coe_toNNReal _ ((hp k).trans hr).le]
      exact hr'
    · exact ⟨0,by simpa using hp j,fun i hi => (hj ⟨i,Finset.mem_Iio.mpr hi⟩).elim⟩
  exact Classical.axiomOfChoice h

def strip (q : Fin n → ℚ) (i : Fin n) : Set (Mark d) :=
  {a | ((q i:ℝ).toNNReal:ℝ) < stamp a} ∩
    ⋂ j, ⋂ (_ : i < j), {a | stamp a ≤ ((q j:ℝ).toNNReal:ℝ)}

theorem strip_meas (q : Fin n → ℚ) (i : Fin n) :
    MeasurableSet (strip (d := d) q i) :=
  (measurableSet_lt measurable_const stamp_meas).inter
    (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le stamp_meas measurable_const)

def stripBox (ξ : Noise d P) (q : Fin n → ℚ) (k : Fin n → ℕ) : TimeBox ξ n where
  cell i := {
    start := (q i:ℝ).toNNReal
    region := strip q i ∩ spanningSets ξ.intensity (k i)
    meas := (strip_meas q i).inter (measurableSet_spanningSets _ _)
    finite := ne_top_of_le_ne_top (measure_spanningSets_lt_top _ _).ne
      (measure_mono inter_subset_right)
    future := fun _ ha => ha.1.1 }
  earlier _i j hij _a ha := mem_iInter.mp (mem_iInter.mp ha.1.2 j) hij

theorem strip_cover (ξ : Noise d P) {x : Fin n → Mark d} (hp : ∀ i, 0 < stamp (x i))
    (hs : StrictMono (stamp ∘ x)) :
    ∃ (q : Fin n → ℚ) (k : Fin n → ℕ), x ∈ (stripBox ξ q k).rect := by
  obtain ⟨q,hq⟩ := separating_times hp hs
  refine ⟨q,fun i => spanningSetsIndex ξ.intensity (x i),fun i _ => ?_⟩
  exact ⟨⟨(hq i).1,mem_iInter.mpr fun j => mem_iInter.mpr fun hij => (hq j).2 i hij⟩,
    mem_spanningSetsIndex ξ.intensity _⟩

end BJ2026
