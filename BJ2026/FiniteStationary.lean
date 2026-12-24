module

public import BJ2026.PositiveFamily

/-!
# Hypothesis A and the uniform second moment on a bounded time interval
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {κ f : Space d → ℝ} {h : Space d → ℂ} {Z H J : LevyIntegration.Field d Ω}
  {C : ℝ≥0∞} {s t u v : ℝ≥0} {D E : NoiseSet d} {X Y : ℝ≥0 → Ω → ℝ}
  {A : Set Ω} {B : Set (ST d × Ω)}

variable {S σ : Kernel ℝ (Space d)} {g : ℝ → Space d → ℝ} {Φ : ST d → ℝ}
  {μ τ : Measure (Space d)} {Y₀ : Space d → Ω → ℝ} {g₀ : Space d → ℝ}
open FourierTransform SchwartzMap
open scoped ComplexConjugate
variable {T : ℝ≥0} {U : ℝ → 𝓢'(Space d,ℂ)} {F : ℝ → Space d → ℂ}

/-- The uncentered second moment assertion and the bound are only
required on the interval of integration. -/
structure StationaryOn (P : Measure Ω) (Z : LevyIntegration.Field d Ω)
    (g : ℝ → Space d → ℝ) (T : ℝ≥0) (C : ℝ≥0∞) : Prop where
  finite : C ≠ ∞
  bound : ∀ r ∈ Ioc 0 (T:ℝ), ∀ y, moment P 2 (timeSlice Z r y) ≤ C
  covariance : ∀ r ∈ Ioc 0 (T:ℝ), ∀ y z,
    (∫ ω, timeSlice Z r y ω * timeSlice Z r z ω ∂P) = g r (y-z)

omit [MeasurableSpace Ω] in
theorem timeSlice_inside {r : ℝ} (hr : r ∈ Ioc 0 (T:ℝ)) (Z : LevyIntegration.Field d Ω) :
    timeSlice (upTo T Z) r = timeSlice Z r := by
  ext y ω
  exact indicator_of_mem (s := {z : ST d × Ω | 0 < z.1.1 ∧ z.1.1 ≤ (T:ℝ)})
    (a := ((r,y),ω)) hr Z

omit [MeasurableSpace Ω] in
theorem timeSlice_outside {r : ℝ} (hr : r ∉ Ioc 0 (T:ℝ)) (Z : LevyIntegration.Field d Ω) :
    timeSlice (upTo T Z) r = 0 := by
  ext y ω
  exact indicator_of_notMem (s := {z : ST d × Ω | 0 < z.1.1 ∧ z.1.1 ≤ (T:ℝ)})
    (a := ((r,y),ω)) hr Z

theorem StationaryOn.slice (a : StationaryOn P Z g T C) (hz : Measurable Z)
    {r : ℝ} (hr : r ∈ Ioc 0 (T:ℝ)) : Stationary P (timeSlice Z r) (g r) := by
  refine ⟨hz.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd),fun y => ?_,
    a.covariance r hr⟩
  have hm : Measurable (timeSlice Z r y) := hz.comp measurable_prodMk_left
  simpa only [ENNReal.ofReal_ofNat] using
    (moment_finite_iff zero_lt_two hm.aemeasurable).mp
      (ne_top_of_le_ne_top a.finite (a.bound r hr y))

theorem StationaryOn.stopped (a : StationaryOn P Z g T C) (hz : Measurable Z) (r : ℝ) :
    Stationary P (timeSlice (upTo T Z) r) ((Ioc 0 (T:ℝ)).indicator g r) := by
  by_cases hr : r ∈ Ioc 0 (T:ℝ)
  · rw [timeSlice_inside hr,indicator_of_mem hr]
    exact a.slice hz hr
  rw [timeSlice_outside hr,indicator_of_notMem hr]
  exact ⟨measurable_const,fun _ => MemLp.zero,fun _ _ => by simp⟩

theorem StationaryOn.upper (a : StationaryOn P Z g T C) (r : ℝ) :
    covarianceAtZero P (upTo T Z) r ≤ C := by
  rw [covarianceAtZero]
  by_cases hr : r ∈ Ioc 0 (T:ℝ)
  · rw [timeSlice_inside hr]
    exact a.bound r hr 0
  rw [timeSlice_outside hr]
  simp [moment]

theorem StationaryOn.spectrum [IsFiniteMeasure P] (a : StationaryOn P Z g T C)
    (hz : Measurable Z) :
    ∃! σ : Kernel ℝ (Space d), ∀ r, IsFiniteMeasure (σ r) ∧
      Spectrum ((Ioc 0 (T:ℝ)).indicator g r) (σ r) := by
  choose m hm he using fun r => (a.stopped hz r).spectrum
  let _ : ∀ r, IsFiniteMeasure (m r) := hm
  have hj : Measurable m := by
    apply measurable_of_characters
    have e : (fun p : ℝ × Space d => characters (m p.1) p.2) =
        fun p => Complex.ofReal (uncentered P (upTo T Z) p) := by
      funext p
      rw [characters,he p.1 p.2]
      apply congrArg Complex.ofReal
      simpa only [uncentered,timeSlice,sub_zero] using ((a.stopped hz p.1).eq p.2 0).symm
    rw [e]
    have hu : Measurable (upTo T Z) := hz.indicator
      ((measurableSet_lt measurable_const measurable_fst.fst).inter
        (measurableSet_le measurable_fst.fst measurable_const))
    exact (uncentered_meas hu).complex_ofReal
  refine ⟨⟨m,hj⟩,fun r => ⟨hm r,he r⟩,fun σ hσ => ?_⟩
  ext r D _
  let _ := (hσ r).1
  exact congrArg (fun ν : Measure (Space d) => ν D) ((hσ r).2.unique (he r))

end BJ2026
