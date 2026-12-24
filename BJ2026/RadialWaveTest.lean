module

public import BJ2026.PolarShell
public import BJ2026.Correlation

/-!
# Testing a radial kernel against an arbitrary Schwartz function
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap Metric
open scoped RealInnerProductSpace ComplexConjugate Topology Real
variable {d n : ℕ} {t s a b r : ℝ} {f g : ℝ → ℂ} {φ : 𝓢(Space d,ℂ)}
  {x : Space d} {u : Space d → ℂ} {k : Space d → ℝ}

def axisFunction (φ : 𝓢(Space d,ℂ)) (s : ℝ) :=
  ∫ u, 𝓕⁻ φ u * harmonic (angular u) s

theorem axisFunction_continuous (φ : 𝓢(Space d,ℂ)) : Continuous (axisFunction φ) := by
  refine continuous_of_dominated (bound := fun u => ‖𝓕⁻ φ u‖) ?_ ?_
    ((𝓕⁻ φ : 𝓢(Space d,ℂ)).integrable (μ := volume)).norm ?_
  · intro s
    apply Continuous.aestronglyMeasurable
    unfold harmonic angular
    fun_prop
  · exact fun _ => ae_of_all _ fun _ => by simp [harmonic_norm]
  · apply ae_of_all
    intro u
    unfold harmonic
    fun_prop

theorem axis_exchange {E : Type*} [MeasurableSpace E] {μ : Measure E} [SFinite μ]
    {v : E → ℝ} {w : E → ℂ} (φ : 𝓢(Space d,ℂ)) (hv : Measurable v) (hw : Integrable w μ) :
    (∫ z, axisFunction φ (v z) * w z ∂μ) =
      ∫ u, 𝓕⁻ φ u * (∫ z, harmonic (angular u) (v z) * w z ∂μ) := by
  have hi := (𝓕⁻ φ : 𝓢(Space d,ℂ)).integrable (μ := volume)
  have hm : Measurable (fun z : E × Space d => harmonic (angular z.2) (v z.1)) := by
    unfold harmonic angular
    fun_prop
  have ht : Integrable (fun z : E × Space d =>
      𝓕⁻ φ z.2 * (harmonic (angular z.2) (v z.1) * w z.1)) (μ.prod volume) := by
    refine (hw.norm.mul_prod hi.norm).mono'
      (hi.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd |>.mul
        (hm.aestronglyMeasurable.mul (hw.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst))) ?_
    exact ae_of_all _ fun z => by simp [harmonic_norm,mul_comm]
  unfold axisFunction
  simp_rw [← integral_mul_const,← integral_const_mul,mul_assoc]
  exact integral_integral_swap ht

theorem radial_projection (φ : 𝓢(Space d,ℂ)) (hk : Integrable k)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → k x = k y) (i : Fin d) :
    (∫ x, φ x * (k x:ℂ)) = ∫ x, axisFunction φ (x i) * (k x:ℂ) := by
  have hi : Integrable (complexify k) volume := hk.ofReal
  have h := (ft_weak hi).inverse φ
  simp_rw [radial_transform k hr i] at h
  exact h.trans (axis_exchange φ (PiLp.continuous_apply _ _ i).measurable hi).symm

theorem ball_projection (φ : 𝓢(Space d,ℂ)) (i : Fin d) (t : ℝ) :
    (∫ x in ball 0 t, φ x) = ∫ x in ball (0 : Space d) t, axisFunction φ (x i) := by
  let D := ball (0:Space d) t
  let k := D.indicator (fun _ => (1:ℝ))
  have hi : Integrable k := (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const measure_ball_lt_top.ne)
  have hr : ∀ x y, ‖x‖ = ‖y‖ → k x = k y := fun _ _ h => by simp [k,D,indicator,h]
  have he (u : Space d → ℂ) : (∫ x, u x * (k x:ℂ)) = ∫ x in D, u x := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    by_cases hx : x ∈ ball (0:Space d) t
    · rw [show k x = 1 from indicator_of_mem hx _,indicator_of_mem hx,Complex.ofReal_one,mul_one]
    · rw [show k x = 0 from indicator_of_notMem hx _,indicator_of_notMem hx,Complex.ofReal_zero,mul_zero]
  rw [← he φ,← he (fun x => axisFunction φ (x i)),radial_projection φ hi hr i]

end BJ2026
