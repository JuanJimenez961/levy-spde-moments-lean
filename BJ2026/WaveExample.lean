module

public import BJ2026.WaveSign
public import BJ2026.WaveJ
public import BJ2026.HeatSpectrum
public import BJ2026.HeatEndpoints
public import BJ2026.GreenBound
public import BJ2026.FourierDilation

/-!
# Example 12 via the nonnegative wave kernel

Use Theorem 4.1(a) for the wave measure in dimensions one, two and three.
The inequality for the Fourier transform of the wave kernel is the one
used in the article. Both time powers follow by integrating this bound.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {α p t : ℝ} {D : ST d → ℝ}

/-- The comparison and the bound by the squared time times the spectral mass. -/
theorem wave_heat_comparison (hd : 0 < d) (hd' : d ≤ 3) (ha : 0 < α) (hp : 2 ≤ p)
    (ht : 0 < t) (hm : Measurable D)
    (hD : WeakTransform (fun x => (D (t,x) : ℂ))
      (fun u => waveH d t u * heatH d (α/2) u)) :
    let τ := heatPowerSpectrum d (α/2) p
    columnJ D p t ≤ power2 τ (waveH d t) ∧
      power2 τ (waveH d t) ≤ τ univ * timePower 2 t := by
  have ha' := half_pos ha
  have hp' := zero_lt_two.trans_le hp
  have pos := (wave_positive_on_tests_iff hd ht).mpr hd'
  obtain ⟨v,_,hv,h⟩ := (waveDistribution_symbol d t).convolution_positive
    (waveDistribution_real d t) pos (heat_spectral d ha')
    (ae_of_all _ fun x => (heat_continuous d (α/2)).continuousAt)
    (heat_A3 d ha' hp') hp
  have eq : complexify (fun x => D (t,x)) =ᵐ[volume] complexify v :=
    hD.unique_left hv EventuallyEq.rfl
  constructor
  · rw [← lpSquare_column hm hp',lpSquare,eLpNorm_congr_ae eq]
    exact h
  · rw [power2,mul_comm,← lintegral_const]
    refine lintegral_mono fun u => ENNReal.rpow_le_rpow ?_ zero_le_two
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (waveH_bound ht.le u)

/-- The first two assertions of (4.18) hold for a common measurable representative. -/
theorem wave_heat_positive_bounds (hd : 0 < d) (hd' : d ≤ 3) (ha : 0 < α) (hm : Measurable D)
    (hD : ∀ t, 0 < t → WeakTransform (fun x => (D (t,x) : ℂ))
      (fun u => waveH d t u * heatH d (α/2) u)) (hp : 2 ≤ p) :
    SpatialBound D p 2 ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ t, 0 < t →
      columnMoment D p t ≤ C * timePower (p+1) t := by
  let _ := heatPowerSpectrum_finite d (half_pos ha) p
  have h : SpatialBound D p 2 := by
    refine ⟨heatPowerSpectrum d (α/2) p univ,measure_ne_top _ _,fun t ht => ?_⟩
    obtain ⟨h₁,h₂⟩ := wave_heat_comparison hd hd' ha hp ht hm (hD t ht)
    exact h₁.trans h₂
  refine ⟨h,?_⟩
  have r := h.integral (zero_lt_two.trans_le hp) (by linarith)
  rwa [show 1 + 2 * (p/2) = p+1 by ring] at r

/-- Example 12 in the range in which the proof by positivity applies. -/
theorem wave_heat_example (hd : 0 < d) (hd' : d ≤ 3) (ha : 0 < α) :
    ∃ D, FourierColumn (waveH d) (heatH d (α/2)) D ∧
      ∀ p : ℝ, 2 ≤ p → SpatialBound D p 2 ∧
      (∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ t, 0 < t → columnMoment D p t ≤ C * timePower (p+1) t) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
        {V : LevyIntegration.Field d Ω}, ξ.White → markMoment ξ.ν p ≠ ∞ →
        LinearSolution ξ D V → TwoPowers (maxMoment P p V) (3*p/2) (p+1) := by
  obtain ⟨D,hD,he⟩ := wave_heat_column d (half_pos ha)
  refine ⟨D,hD,fun p hp => ?_⟩
  obtain ⟨h₁,h₂⟩ := wave_heat_positive_bounds hd hd' ha hD.meas he hp
  refine ⟨h₁,h₂,?_⟩
  intro Ω _ P ξ V hw hm s
  obtain ⟨A,hA,h⟩ := (wave_heat_positive_bounds hd hd' ha hD.meas he le_rfl).2
  obtain ⟨B,hB,h'⟩ := h₂
  rw [show 3*p/2 = p/2*(2+1) by ring]
  exact twoPowers_of_le (H := columnMoment D 2) (J := columnMoment D p)
    (rosConstant_finite hw hp hm) hA hB (by linarith)
    (fun _ _ => s.bound hw hD.local hp _) h h'

end BJ2026
