module

public import BJ2026.SpectralProcess
public import BJ2026.FrequencyIntegral
public import BJ2026.SpectralCells
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-!
# Approximation by compactly supported smooth tests for a tempered spectrum
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace Topology ContDiff
variable {d : ℕ} {κ f : Space d → ℝ} {h : Space d → ℂ}
    {μ : Measure (Space d)} {U V : Lp ℂ 2 μ}
    {Φ : ST d → ℂ}

theorem tempered_finite_compacts (μ : Measure (Space d)) [μ.HasTemperateGrowth] :
    IsFiniteMeasureOnCompacts μ := by
  constructor
  intro K hK
  obtain ⟨b,hs,hc,_,he⟩ := nonneg_cutoff hK.isBounded
  have hi : Integrable b μ := (hc.toSchwartzMap hs).integrable
  have ht : IntegrableOn (fun _ => (1:ℝ)) K μ :=
    hi.integrableOn.congr ((ae_restrict_mem hK.measurableSet).mono he)
  exact ((integrableOn_const_iff eNorm_ne_top).mp ht).resolve_left (by simp)

theorem dt_tempered : dt.HasTemperateGrowth :=
  ⟨(volume : Measure ℝ).integrablePower,
    (Measure.integrable_pow_neg_integrablePower (volume : Measure ℝ)).restrict⟩

abbrev SmoothTime := {a : 𝓢(ℝ,ℝ) // HasCompactSupport ⇑a}
abbrev SmoothSpace (d : ℕ) := {φ : 𝓢(Space d,ℂ) // HasCompactSupport ⇑φ}

def timeTestLp (a : SmoothTime) : Lp ℝ 2 dt :=
  let _ := dt_tempered
  a.val.toLp 2 dt

theorem timeTestLp_ae (a : SmoothTime) : ⇑(timeTestLp a) =ᵐ[dt] ⇑a.val := by
  let _ := dt_tempered
  exact a.val.coeFn_toLp _ _

theorem smooth_time_dense : DenseRange timeTestLp := by
  let _ := dt_tempered
  let _ : IsFiniteMeasureOnCompacts dt := ⟨fun _ h =>
    (Measure.restrict_le_self _).trans_lt h.measure_lt_top⟩
  exact (denseRange_toLpCLM (F := ℝ) (μ := dt) (by norm_num : (2:ℝ≥0∞) ≠ ⊤)).comp
    dense_hasCompactSupport.denseRange_val (toLpCLM ℝ ℝ 2 dt).continuous

def spaceTestLp (μ : Measure (Space d)) [μ.HasTemperateGrowth] (φ : SmoothSpace d) :=
  (𝓕 φ.val).toLp 2 μ

variable [μ.HasTemperateGrowth]

theorem spaceTestLp_ae (φ : SmoothSpace d) : ⇑(spaceTestLp μ φ) =ᵐ[μ] (fun x => 𝓕 φ.val x) :=
  (𝓕 φ.val).coeFn_toLp _ _

theorem smooth_frequency_dense (μ : Measure (Space d)) [μ.HasTemperateGrowth] :
    DenseRange (spaceTestLp μ) := by
  let _ := tempered_finite_compacts μ
  have h := (fourierCLE ℂ 𝓢(Space d,ℂ)).surjective.denseRange.comp
    dense_hasCompactSupport.denseRange_val (fourierCLE ℂ 𝓢(Space d,ℂ)).continuous
  exact (denseRange_toLpCLM (F := ℂ) (μ := μ) (by norm_num : (2:ℝ≥0∞) ≠ ⊤)).comp h
    (toLpCLM ℝ ℂ 2 μ).continuous

end BJ2026
