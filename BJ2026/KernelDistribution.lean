module

public import BJ2026.MeasureMultiplier
public import BJ2026.WaveMajorant
public import BJ2026.HeatKernel

/-!
# Positive heat and wave fundamental distributions and their spatial representatives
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

open FourierTransform SchwartzMap
open scoped ComplexConjugate
variable {R : ℝ → 𝓢'(Space d,ℂ)} {F : ℝ → Space d → ℂ} {h : Space d → ℂ}

theorem WaveSymbol.distribution (b : WaveSymbol G) (ht : 0 < t) (hr : RapidMeasure (G t)) :
    waveDistribution d t = hr.distribution := by
  have e : measureFT (G t) = waveH d t := funext (b t ht)
  exact (waveDistribution_symbol d t).eq (e ▸ hr.symbol)

theorem HeatSymbol.distribution (b : HeatSymbol G) (ht : 0 < t) (hr : RapidMeasure (G t)) :
    (heat_spectral d ht).kernel.ofReal.distribution = hr.distribution := by
  have e : measureFT (G t) = heatH d t := funext (b t ht)
  exact (heatDistribution_symbol d ht).eq (e ▸ hr.symbol)

theorem heat_distribution_measure (hd : 0 < d) (ht : 0 < t) :
    (heat_spectral d ht).kernel.ofReal.distribution = (heatG_rapid hd t ht).distribution :=
  (heatG_symbol d).distribution ht _

theorem wave_one_measure (ht : 0 < t) :
    waveDistribution 1 t = (waveG1_rapid t ht).distribution :=
  waveG1_symbol.distribution ht _

theorem wave_two_measure (ht : 0 < t) :
    waveDistribution 2 t = (waveG2_rapid t ht).distribution :=
  waveG2_symbol.distribution ht _

theorem wave_three_measure (ht : 0 < t) :
    waveDistribution 3 t = (waveG3_rapid t ht).distribution :=
  waveG3_symbol.distribution ht _

theorem positiveFamily_of_measure [IsSFiniteKernel G] (hr : ∀ t, 0 < t → RapidMeasure (G t))
    (e : ∀ t (ht : 0 < t), R t = (hr t ht).distribution) (T : ℝ≥0) :
    PositiveFamily R T := by
  constructor
  · intro r h
    rw [e r h.1]
    exact (hr r h.1).symbol.rapid
  · intro r h
    rw [e r h.1]
    exact (hr r h.1).real
  · intro r h
    rw [e r h.1]
    exact (hr r h.1).positive
  · intro φ
    have h : Measurable (fun r => ∫ x, φ x ∂G r) :=
      (φ.continuous.stronglyMeasurable.integral_kernel).measurable
    have he : (Ioc 0 (T:ℝ)).indicator (fun r => R r φ) =
        (Ioc 0 (T:ℝ)).indicator (fun r => ∫ x, φ x ∂G r) :=
      indicator_congr fun r hs => by rw [e r hs.1,RapidMeasure.on_test]
    rw [he]
    exact h.indicator measurableSet_Ioc

theorem WaveSymbol.family [IsSFiniteKernel G] (b : WaveSymbol G)
    (hr : ∀ t, 0 < t → RapidMeasure (G t)) (T : ℝ≥0) :
    PositiveFamily (waveDistribution d) T :=
  positiveFamily_of_measure hr (fun _ ht => b.distribution ht _) T

theorem wave_positive_family (hd : 0 < d) (hle : d ≤ 3) (T : ℝ≥0) :
    PositiveFamily (waveDistribution d) T := by
  interval_cases d
  · exact waveG1_symbol.family waveG1_rapid T
  · exact waveG2_symbol.family waveG2_rapid T
  · exact waveG3_symbol.family waveG3_rapid T

theorem wave_one_test (ht : 0 < t) (φ : 𝓢(Space 1,ℂ)) :
    waveDistribution 1 t φ = ∫ x, φ x * (WavePLC.greenOne t x : ℂ) := by
  rw [wave_one_measure ht,RapidMeasure.on_test,waveG1_apply ht]
  exact testLaw_integral (greenOne_meas t) (greenOne_nonneg t) φ

theorem wave_two_test (ht : 0 < t) (φ : 𝓢(Space 2,ℂ)) :
    waveDistribution 2 t φ = ∫ x, φ x * (WavePLC.greenTwo t x : ℂ) := by
  rw [wave_two_measure ht,RapidMeasure.on_test,waveG2_apply ht]
  exact testLaw_integral (greenTwo_meas t) (WavePLC.greenTwo_nonneg t) φ

open scoped Real

/-- The area measure on the radius-t sphere is the pushforward of the
unit area measure multiplied by the square of the radius. -/
def surfaceAt (t : ℝ) :=
  ENNReal.ofReal (t^2) • surface3.map (fun u : Sphere3 => t • (u : Space 3))

theorem wave_three_surface (ht : 0 < t) :
    waveG3 t = ENNReal.ofReal (1/(4*π*t)) • surfaceAt t := by
  rw [waveG3_apply,surfaceAt,smul_smul,← ENNReal.ofReal_mul (by positivity),
    show 1/(4*π*t) * t^2 = t/(4*π) by field_simp]

theorem wave_three_test (ht : 0 < t) (φ : 𝓢(Space 3,ℂ)) :
    waveDistribution 3 t φ = ((1/(4*π*t) : ℝ) : ℂ) * ∫ x, φ x ∂surfaceAt t := by
  rw [wave_three_measure ht,RapidMeasure.on_test,wave_three_surface ht,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity),Complex.real_smul]

end BJ2026
