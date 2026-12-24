module

public import BJ2026.Natural
public import BJ2026.Mild

/-!
# Spatial translation of the marked Poisson process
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


abbrev Config (d : ℕ) := Measure (Mark d)

/-- Space is translated by v. Times and jump sizes stay fixed. -/
def move (v : Space d) (z : ST d) : ST d := (z.1,z.2+v)

def moveMark (v : Space d) (z : Mark d) : Mark d := (move v z.1,z.2)

theorem move_preserving (v : Space d) : MeasurePreserving (move v) (base d) (base d) :=
  (MeasurePreserving.id dt).prod (measurePreserving_add_right volume v)

theorem mark_preserving (ξ : Noise d P) (v : Space d) :
    MeasurePreserving (moveMark v) ξ.intensity ξ.intensity := by
  let _ := ξ.sigmaFinite
  exact (move_preserving v).prod (MeasurePreserving.id ξ.ν)

theorem move_meas (v : Space d) : Measurable (move v) := (move_preserving v).measurable

theorem mark_meas (v : Space d) : Measurable (moveMark v) :=
  ((move_meas v).comp measurable_fst).prodMk measurable_snd

theorem move_cancel (v : Space d) (a : ST d) : move (-v) (move v a) = a := by
  simp [move]

theorem move_neg_cancel (v : Space d) (a : ST d) : move v (move (-v) a) = a := by
  simp [move]

/-- The convention N^(v)(D) = N(D+v) requires the map y ↦ y-v. -/
def translated (ξ : Noise d P) (v : Space d) : Noise d P where
  isProbability := ξ.isProbability
  ν := ξ.ν
  b := ξ.b
  sigmaFinite := ξ.sigmaFinite
  noZero := ξ.noZero
  levy := ξ.levy
  F := ξ.F
  complete := ξ.complete
  rightContinuous := ξ.rightContinuous
  N ω := (ξ.N ω).map (moveMark (-v))
  measurable := (Measure.measurable_map _ (mark_meas _)).comp ξ.measurable
  positiveTimes := by
    filter_upwards [ξ.positiveTimes] with ω hω
    rw [Measure.map_apply (mark_meas _)
      (measurableSet_le measurable_fst.fst measurable_const)]
    exact hω
  adapted := by
    intro s B hb h
    have he (ω : Ω) := Measure.map_apply (μ := ξ.N ω) (mark_meas (-v)) hb
    simp_rw [he]
    exact ξ.adapted s _ (hb.preimage (mark_meas _)) (fun x ha => h (moveMark (-v) x) ha)
  future := by
    intro s A ha n B hm hd ht hf k
    have he (i : Fin n) : ξ.intensity (moveMark (-v) ⁻¹' B i) = ξ.intensity (B i) :=
      (mark_preserving ξ _).measure_preimage (hm i).nullMeasurableSet
    have hh := ξ.future s A ha n (fun i => moveMark (-v) ⁻¹' B i)
      (fun i => (hm i).preimage (mark_meas _)) (fun i j hij => (hd hij).preimage _)
      (fun i x h => ht i (moveMark (-v) x) h) (fun i => (he i).trans_ne (hf i)) k
    have hc (i : Fin n) (ω : Ω) := Measure.map_apply (μ := ξ.N ω) (mark_meas (-v)) (hm i)
    simp_rw [hc]
    unfold Noise.intensity at he
    simp_rw [he] at hh
    exact hh

theorem translated_intensity (ξ : Noise d P) (v : Space d) :
    (translated ξ v).intensity = ξ.intensity := rfl

theorem translated_count (ξ : Noise d P) (v : Space d) (ω : Ω)
    {A : Set (Mark d)} (ha : MeasurableSet A) :
    (translated ξ v).N ω A = ξ.N ω (moveMark (-v) ⁻¹' A) :=
  Measure.map_apply (mark_meas _) ha

theorem translated_exhaust (ξ : Noise d P) (v : Space d) (j : ℕ) :
    (exhaust (translated ξ v) j).all = (exhaust ξ j).all := rfl

theorem translated_bin (ξ : Noise d P) (v : Space d) (k n j : ℕ) :
    (exhaust (translated ξ v) k).bin n j = (exhaust ξ k).bin n j := rfl

end BJ2026
