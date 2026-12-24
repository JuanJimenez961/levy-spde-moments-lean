module

public import BJ2026.SpatialJ
public import BJ2026.WaveSmoothing

/-!
# Example 12. One jointly measurable inverse and the squared norm at every positive time
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {D : ST d → ℝ} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)}
    {p q t T β α a b c : ℝ} {C : ℝ≥0∞} {τ : Measure (Space d)}

theorem wave_heat_column (d : ℕ) (ha : 0 < α) :
    ∃ D, FourierColumn (waveH d) (heatH d α) D ∧ ∀ t, 0 < t →
      WeakTransform (fun x => (D (t,x) : ℂ)) (fun u => waveH d t u * heatH d α u) := by
  have b := waveH_linear d ha
  obtain ⟨D,hD,h⟩ := inverse_family (F := fun t u => waveH d t u * heatH d α u)
    (b.meas.mul (b.color.comp measurable_snd))
  have he (t : ℝ) (ht : 0 < t) :
      WeakTransform (fun x => (D (t,x) : ℂ)) (fun u => waveH d t u * heatH d α u) := by
    apply h t
    · refine (energy_iff ((waveH_continuous d t).mul (heatH_continuous d α)).measurable).mp ?_
      simp only [power2,Pi.mul_apply,eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ zero_lt_two.le]
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (heatH_energy d ha)
        (timePower_finite 2 ht)) (waveH_energy ha ht)
    · exact ae_of_all _ fun u => by simp [waveH,heatH,angular]
  exact ⟨D,⟨hD,(show ∀ᵐ t ∂dt, 0 < t from ae_restrict_mem measurableSet_Ioi).mono he,b.linear⟩,he⟩

theorem wave_heat_J (d : ℕ) (ha : 0 < α) :
    ∃ D, FourierColumn (waveH d) (heatH d (α/2)) D ∧
      ∀ p : ℝ, 2 ≤ p → SpatialBound D p 2 := by
  have ha' : 0 < α/2 := by positivity
  obtain ⟨D,hD,h⟩ := wave_heat_column d ha'
  refine ⟨D,hD,fun p hp => ?_⟩
  obtain ⟨C,hC,hb⟩ := waveH_uniform_power d ha' hp
  have hp' := zero_lt_two.trans_le hp
  have hh : 0 ≤ (p/2)⁻¹ := by positivity
  refine ⟨_,ENNReal.rpow_ne_top_of_nonneg hh hC,fun t ht => ?_⟩
  have he := ENNReal.rpow_le_rpow (hb D t ht (h t ht)) hh
  rw [ENNReal.mul_rpow_of_nonneg _ _ hh,timePower_pow,show p*(p/2)⁻¹ = 2 by field_simp] at he
  exact he

end BJ2026
