module

public import BJ2026.BilateralLaw
public import Mathlib.Probability.BrownianMotion.Basic

/-!
# Brownian motion at a random time

The measurable construction uses countably many evaluations. Almost sure
continuity then identifies it at all nonnegative times simultaneously.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology Real ComplexConjugate
open Complex
variable {a b c u t v θ σ w p : ℝ} {z : ℂ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}
  {d : ℕ} {ξ : Noise d P} {D : Set (ST d)}

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
  {B : ℝ≥0 → Ω → ℝ} {W : ℝ≥0 → Ω' → ℝ}

def timeMesh (n : ℕ) : SimpleFunc ℝ ℝ≥0 :=
  (measurable_id.real_toNNReal.stronglyMeasurable).approx n

abbrev TimeSamples := Σ n, ↥(timeMesh n).range

def pathSamples (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (i : TimeSamples) : ℝ := B i.2 ω

def timeIndex (n : ℕ) (s : ℝ) : ↥(timeMesh n).range :=
  ⟨timeMesh n s,(timeMesh n).mem_range_self s⟩

def pathAt (z : ℝ × (TimeSamples → ℝ)) : ℝ :=
  limsup (fun n => z.2 ⟨n,timeIndex n z.1⟩) atTop

theorem pathAt_measurable : Measurable pathAt := by
  apply Measurable.limsup
  intro n
  have h : Measurable (timeIndex n) := (timeMesh n).measurable.subtype_mk
  have e : Measurable (fun q : ↥(timeMesh n).range × (TimeSamples → ℝ) => q.2 ⟨n,q.1⟩) :=
    measurable_from_prod_countable_right (fun i => measurable_pi_apply (X := fun _ : TimeSamples => ℝ) ⟨n,i⟩)
  exact e.comp ((h.comp measurable_fst).prodMk measurable_snd)

omit [MeasurableSpace Ω] in
theorem pathAt_eval {ω : Ω} (h : Continuous (fun t => B t ω)) (s : ℝ) :
    pathAt (s,pathSamples B ω) = B s.toNNReal ω := by
  have e : Tendsto (fun n => timeMesh n s) atTop (𝓝 s.toNNReal) :=
    measurable_id.real_toNNReal.stronglyMeasurable.tendsto_approx s
  exact ((h.tendsto _).comp e).limsup_eq

theorem pathSamples_aemeasurable (hb : IsPreBrownianReal B P) :
    AEMeasurable (pathSamples B) P :=
  aemeasurable_pi_iff.mpr (fun i => hb.aemeasurable i.2)

theorem brownian_random_time (hb : IsBrownianReal B P) (hx : AEMeasurable X P) :
    AEMeasurable (fun ω => B (X ω).toNNReal ω) P := by
  apply (pathAt_measurable.comp_aemeasurable
    (hx.prodMk (pathSamples_aemeasurable hb.toIsPreBrownianReal))).congr
  filter_upwards [hb.cont] with ω h
  exact pathAt_eval h (X ω)

theorem brownian_product_time (hw : IsBrownianReal W Q) (hx : AEMeasurable X P) :
    AEMeasurable (fun ω : Ω × Ω' => W (X ω.1).toNNReal ω.2) (P.prod Q) := by
  apply (pathAt_measurable.comp_aemeasurable
    (hx.comp_fst.prodMk (pathSamples_aemeasurable hw.toIsPreBrownianReal).comp_snd)).congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hw.cont] with ω h
  exact pathAt_eval h (X ω.1)

/-- The same Brownian path will be used for all clocks. -/
def timeChange (B : ℝ≥0 → Ω → ℝ) (θ σ s : ℝ) (ω : Ω) : ℝ :=
  θ*s + σ*B s.toNNReal ω

def changed (B : ℝ≥0 → Ω → ℝ) (θ σ : ℝ) (X : Ω → ℝ) (ω : Ω) : ℝ :=
  timeChange B θ σ (X ω) ω

def productChange (W : ℝ≥0 → Ω' → ℝ) (θ σ : ℝ) (X : Ω → ℝ) (ω : Ω × Ω') : ℝ :=
  timeChange W θ σ (X ω.1) ω.2

theorem changed_meas (hb : IsBrownianReal B P) (hx : AEMeasurable X P) (θ σ : ℝ) :
    AEMeasurable (changed B θ σ X) P :=
  (hx.const_mul θ).add ((brownian_random_time hb hx).const_mul σ)

theorem productChange_meas (hw : IsBrownianReal W Q) (hx : AEMeasurable X P) (θ σ : ℝ) :
    AEMeasurable (productChange W θ σ X) (P.prod Q) :=
  (hx.comp_fst.const_mul θ).add ((brownian_product_time hw hx).const_mul σ)

end BJ2026
