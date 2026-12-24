module

public import BJ2026.WindowEnergy
public import BJ2026.RowConsequences
public import BJ2026.DeterministicCriterion

/-!
# Definition 3. Agreement of the spectral and spatial formulations for positive kernels
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open Metric
open scoped Topology
variable {d : ℕ} {m : Measure (Space d)} {W : Space d → Space d → ℝ≥0∞}
  {F H U V : Space d → ℝ≥0∞} {x y : Space d} {c b M ε : ℝ≥0∞} {R S : ℝ}

open FourierTransform SchwartzMap
open scoped ComplexConjugate Real
variable {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
  {α a t s β : ℝ} {μ : Measure (Space d)}

variable {δ u v r q γ T : ℝ} {C : ℝ≥0∞}

open scoped RealInnerProductSpace
variable {f k : Space d → ℝ} {φ ψ g j : Space d → ℂ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {V : LevyIntegration.Field d Ω} {z : ST d} {D : ST d → ℝ} {g₀ : ℝ → Space d → ℂ}

theorem lag_detProfile (hk : Measurable κ) (he : Function.Even κ)
    (G : Kernel ℝ (Space d)) (a : ST d) :
    detProfile (lag G a) κ = columnLag (detProfile G κ) a := by
  funext z
  rw [detProfile,columnLag]
  by_cases hs : z.1 ∈ Ioo 0 a.1
  · rw [ite_eq_left hs,lag_in hs,integral_map (φ := fun y => a.2-y) (f := fun y => κ (z.2-y))
      (measurable_const.sub measurable_id).aemeasurable
      (hk.comp (measurable_const.sub measurable_id)).aestronglyMeasurable]
    change (∫ y, κ (z.2 - (a.2-y)) ∂G (a.1-z.1)) =
      ∫ y, κ (a.2-z.2-y) ∂G (a.1-z.1)
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      dsimp only
      rw [show z.2 - (a.2-y) = -(a.2-z.2-y) by abel,he _]
  · rw [ite_eq_right hs,lag_out hs,integral_zero_measure]

theorem additive_iff_linear (hk : Measurable κ) (he : Function.Even κ) :
    Additive ξ G κ V ↔ LinearSolution ξ (detProfile G κ) V := by
  simp only [Additive,Stochastic,LinearSolution,lift_one,lag_detProfile hk he]

variable [IsSFiniteKernel G]

theorem detProfile_fourier (A : SpectralPair κ h) (ht : RapidMeasure (G t)) :
    WeakTransform (fun y => (detProfile G κ (t,y) : ℂ))
      (fun u => measureFT (G t) u * h u) := by
  have e := A.eq.conv A.kernel.ofReal A.symbol (show Rapid (G t) (fun _ => 1) from ht)
  have he : cConv (G t) (fun _ => 1) (fun x => (κ x : ℂ)) =
      (fun x => (detProfile G κ (t,x) : ℂ)) := by
    funext x
    simp only [cConv,one_mul,detProfile,integral_complex_ofReal]
  rw [he] at e
  exact e

theorem physical_column (A : SpectralPair κ h) (hn : ∀ x, 0 ≤ κ x)
    (hg : ∀ t, 0 < t → RapidMeasure (G t)) (hi : LocMoment G κ 2) :
    FourierColumn (fun t => measureFT (G t)) h (detProfile G κ) := by
  refine ⟨detProfile_meas G A.kernel.1,?_,fun T ht => ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact detProfile_fourier A (hg _ ht)
  · have hf := hi T ht
    rw [kernelMoment_spectral hg A hn] at hf
    simpa only [spectralPower_eq] using hf

theorem Additive.isometry (v₀ : Additive ξ G κ V) (hw : ξ.White)
    (b₀ : LinearData G κ) (hn : ∀ y, 0 ≤ κ y) (a : ST d) :
    moment P 2 (pt V a) = ξ.variance * kernelMoment G κ 2 a.1 := by
  let _ := ξ.isProbability
  have h := v₀ a
  rw [lift_one] at h
  have he := lag_total G b₀.meas b₀.even zero_lt_two a
  have hi := he.trans_ne (b₀.linear.finite a.1)
  have hm := detProfile_meas (lag G a) b₀.meas
  rw [← he,← detProfile_moment b₀.meas hn hi 2,moment,
    hw.energy_eq (ξ.deterministic_predictable hm) (ξ.deterministic_energy
      (detProfile_mem b₀.meas hn hi)) h,deterministic_energy_eq]
  rfl

end BJ2026
