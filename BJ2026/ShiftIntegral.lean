module

public import BJ2026.ShiftPair

/-!
# Translation through the defining cutoffs of the Lévy integral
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


abbrev Functional (d : ℕ) := LevyIntegration.Field d (Config d)

def evaluate (ξ : Noise d P) (F : Functional d) : LevyIntegration.Field d Ω :=
  fun z => F (z.1,ξ.N z.2)

def shiftField (v : Space d) (Z : LevyIntegration.Field d Ω) : LevyIntegration.Field d Ω :=
  fun z => Z (move v z.1,z.2)

theorem shift_pred (hz : ξ.Predictable Z) (v : Space d) : ξ.Predictable (shiftField v Z) := by
  refine ⟨hz.measurable.comp (((move_meas v).comp measurable_fst).prodMk measurable_snd),?_⟩
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
  have h := hz.predictable
  rw [← BorelSpace.measurable_eq] at h ⊢
  exact h.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))

variable {F : Functional d}

def cutoff (ξ : Noise d P) (F : Functional d) (n : ℕ) (N : Config d) :=
  (∫ z, ξ.drift (F (z,N)) ∂base d) +
  (∫ a, above n (F (a.1,N) * a.2) ∂Config.observe ξ.intensity N) -
  ∫ a, χ (above n (F (a.1,N) * a.2)) ∂ξ.intensity

theorem cutoff_meas (ξ : Noise d P) (hf : Measurable F) (n : ℕ) :
    Measurable (cutoff ξ F n) := by
  have ha : Measurable (fun z : Config d × Mark d => above n (F (z.2.1,z.1) * z.2.2)) :=
    (measurable_above n).comp ((hf.comp (measurable_snd.fst.prodMk
      measurable_fst)).mul measurable_snd.snd)
  exact (((ξ.measurable_drift.comp hf).stronglyMeasurable.integral_prod_left'.measurable).add
    ha.stronglyMeasurable.integral_kernel_prod_right'.measurable).sub
    (measurable_χ.comp ha).stronglyMeasurable.integral_prod_right'.measurable

theorem integral_preserved {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {g : A → B} {f : B → ℝ}
    (h : MeasurePreserving g μ ν) (hf : Measurable f) :
    (∫ x, f (g x) ∂μ) = ∫ y, f y ∂ν := by
  rw [← integral_map h.measurable.aemeasurable hf.aestronglyMeasurable,h.map_eq]

theorem approx_pair (ξ : Noise d P) (v : Space d) (hf : Measurable F) (n : ℕ) :
    ShiftPair ξ v (ξ.approx (evaluate ξ F) n)
      (ξ.approx (shiftField (-v) (evaluate (translated ξ v) F)) n) := by
  refine ⟨cutoff ξ F n,cutoff_meas ξ hf n,?_,?_⟩
  · filter_upwards [observe_ae ξ] with ω hω
    simp only [Function.comp_apply,cutoff,hω,Noise.approx,evaluate]
  · let ζ := translated ξ v
    filter_upwards [observe_ae ζ] with ω hω
    let H (z : ST d) := F (z,ζ.N ω)
    let R (a : Mark d) := above n (H a.1 * a.2)
    have hm : Measurable H := hf.comp measurable_prodMk_right
    have hr : Measurable R :=
      (measurable_above n).comp ((hm.comp measurable_fst).mul measurable_snd)
    have he : Config.observe ξ.intensity (ζ.N ω) = ζ.N ω := hω
    change (∫ z, ξ.drift (H (move (-v) z)) ∂base d) +
      (∫ a, R (moveMark (-v) a) ∂ξ.N ω) -
      (∫ a, χ (R (moveMark (-v) a)) ∂ξ.intensity) =
      (∫ z, ξ.drift (H z) ∂base d) +
      (∫ a, R a ∂Config.observe ξ.intensity (ζ.N ω)) -
      (∫ a, χ (R a) ∂ξ.intensity)
    have hd := integral_preserved (move_preserving (-v)) (f := fun z => ξ.drift (H z))
      (ξ.measurable_drift.comp hm)
    have hc := integral_preserved (mark_preserving ξ (-v)) (f := fun a => χ (R a))
      (measurable_χ.comp hr)
    have hs : (∫ a, R a ∂ζ.N ω) = ∫ a, R (moveMark (-v) a) ∂ξ.N ω :=
      integral_map (mark_meas _).aemeasurable hr.aestronglyMeasurable
    rw [he,hs,hd,hc]

theorem integral_pair (hf : Measurable F) (hi : ξ.IsIntegral (evaluate ξ F) I)
    (hj : ξ.IsIntegral (shiftField (-v) (evaluate (translated ξ v) F)) J) :
    ShiftPair ξ v I J :=
  ShiftPair.inMeasure (approx_pair ξ v hf) hi.2 hj.2

theorem integral_replace (hi : ξ.IsIntegral Z I) (hz : ξ.Predictable Z)
    (hy : ξ.Predictable Y) (he : Z =ᵐ[(base d).prod P] Y) : ξ.IsIntegral Y I := by
  let _ := ξ.isProbability
  have hs := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)
  have ha : ξ.admissible Y := by
    filter_upwards [hs,hi.1] with ω hω hg
    refine Eq.trans_ne (lintegral_congr_ae ?_) hg
    filter_upwards [hω] with z hh using congrArg ξ.characteristic hh.symm
  obtain ⟨J,hj⟩ := Noise.integral_exists hy ha
  exact WavePLC.integral_of_ae_eq hj (hi.congr_ae hj hz hy he).symm

end BJ2026
