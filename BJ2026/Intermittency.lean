module

public import BJ2026.SmallBox
public import BJ2026.PlaneSlice

/-!
# Weak intermittency in each of the five cases of Corollaries 6.2 and 7.6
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


variable {x : Space d} {h : Space d → ℂ} {l : ℝ} [IsSFiniteKernel G]


structure IntermittencyCase (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) : Prop where
  data : KernelData G κ
  rapid : ∀ t, 0 < t → RapidMeasure (G t)
  nonneg : ∀ y, 0 ≤ κ y
  spectral : ∃ h, SpectralPair κ h ∧ CoordinateDecreasing h ∧
    ∀ c, c ≠ 0 → LowerCondition G h c
  rates : ∀ p, 2 ≤ p → ∃ β, youngCost G κ p dt β ≠ ∞

theorem heat_case (ha : 0 < α) : IntermittencyCase (heatG 1) (heat 1 (α/2)) := by
  have ha' : 0 < α/2 := by positivity
  have hs := heat_spectral 1 ha'
  have hd := heat_decreasing 1 ha'
  exact ⟨(heat_heat_row 1 ha le_rfl).data (heat_continuous _ _).measurable
    (heat_even _ _) (heat_drift 1),heatG_rapid (by decide),fun y => (heat_pos ha' y).le,
    ⟨_,hs,hd,fun _ => heat_condition (heatG_symbol 1) hs.symbol.1 hd
      (fun x _ => heatH_nonzero _ x)⟩,fun p hp => (heat_heat_row 1 ha hp).rates.admissible⟩

theorem wave_heat_case (hd : 0 < d) (hg : WaveSymbol G)
    (hm : ∀ t, 0 < t → mass G t = ENNReal.ofReal t)
    (hr : ∀ t, 0 < t → RapidMeasure (G t)) (ha : 0 < α) :
    IntermittencyCase G (heat d (α/2)) := by
  have ha' : 0 < α/2 := by positivity
  have hs := heat_spectral d ha'
  exact ⟨(wave_heat_row hm ha le_rfl).data (heat_continuous _ _).measurable
    (heat_even _ _) (wave_drift hm),hr,fun y => (heat_pos ha' y).le,
    ⟨_,hs,heat_decreasing d ha',fun c _ => wave_condition hg hd hs.symbol.1
      (fun x _ => heatH_nonzero _ x) c⟩,fun _ hp => (wave_heat_row hm ha hp).rates.admissible⟩

theorem wave1_heat_case (ha : 0 < α) : IntermittencyCase waveG1 (heat 1 (α/2)) :=
  wave_heat_case (by decide) waveG1_symbol waveG1_mass waveG1_rapid ha

theorem wave2_heat_case (ha : 0 < α) : IntermittencyCase waveG2 (heat 2 (α/2)) :=
  wave_heat_case (by decide) waveG2_symbol waveG2_mass waveG2_rapid ha

theorem wave1_riesz_case (ha : 0 < α) (hd : α < 1) :
    IntermittencyCase waveG1 (riesz 1 (α/2)) := by
  have ha' : 0 < α/2 := by positivity
  have hd' : α/2 < (↑(1:ℕ):ℝ) := by norm_num; linarith
  have hs := riesz_spectral ha' hd'
  exact ⟨(wave1_riesz_row ha hd le_rfl).data (riesz_meas _ _) (riesz_even _ _)
    (wave_drift waveG1_mass),waveG1_rapid,riesz_nonneg ha' hd',
    ⟨_,hs,riesz_decreasing (by decide) ha',fun c _ =>
      wave_condition waveG1_symbol (by decide) hs.symbol.1
        (fun _ hx => rieszH_nonzero _ hx) c⟩,
    fun _ hp => (wave1_riesz_row ha hd hp).rates.admissible⟩

theorem wave1_bessel_case (ha : 0 < α) :
    IntermittencyCase waveG1 (bessel 1 α) := by
  have hs := bessel_spectral 1 ha
  exact ⟨(wave1_bessel_row ha le_rfl).data (bessel_meas _ _) (bessel_even _ _)
    (wave_drift waveG1_mass),waveG1_rapid,bessel_nonneg α,
    ⟨_,hs,bessel_decreasing 1 ha,fun c _ =>
      wave_condition waveG1_symbol (by decide) hs.symbol.1
        (fun x _ => besselH_nonzero _ x) c⟩,
    fun _ hp => (wave1_bessel_row ha hp).rates.admissible⟩

/-- Corollary 6.2. The initial constant may have either sign. -/
theorem nonlinearWeak (b : IntermittencyCase G κ) (hw : ξ.White) (hv : ξ.variance ≠ 0)
    (s : Mild ξ G κ e Z) (hu : UniformMoment P 2 Z) (hb : e.b = 0) (he : e.η ≠ 0)
    (hl : Dominates e.σ l) (hm : ∀ p, 2 ≤ p → markMoment ξ.ν p ≠ ∞) :
    WeaklyIntermittent P Z := by
  obtain ⟨h,hs,hd,hc⟩ := b.spectral
  have h0 := mul_ne_zero hv (pow_ne_zero 2 (eNorm_ne_zero.mpr hl.1.ne'))
  exact weakIntermittency hw b.data s hu hb
    (lowerExponent hw hv b.data hs b.rapid b.nonneg s hu hb he hl hd (hc _ h0)) hm b.rates

/-- Corollary 7.6. The Anderson coefficient is handled by its second moment series. -/
theorem andersonWeak (b : IntermittencyCase G κ) (hw : ξ.White) (hv : ξ.variance ≠ 0)
    (s : Mild ξ G κ e Z) (hu : UniformMoment P 2 Z) (hb : e.b = 0) (he : e.η ≠ 0)
    (hl : 0 < l) (heq : ∀ r, e.σ r = l*r) (hm : ∀ p, 2 ≤ p → markMoment ξ.ν p ≠ ∞) :
    WeaklyIntermittent P Z := by
  obtain ⟨h,hs,hd,hc⟩ := b.spectral
  have h0 := mul_ne_zero hv (pow_ne_zero 2 (eNorm_ne_zero.mpr hl.ne'))
  exact weakIntermittency hw b.data s hu hb
    (anderson_positive hw hv b.data hs b.rapid b.nonneg s hu hb he hl.ne' heq hd (hc _ h0))
    hm b.rates

end BJ2026
