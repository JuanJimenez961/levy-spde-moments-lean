module

public import BJ2026.SphereSymbol

/-!
# The three-dimensional wave kernel, including its normalization, support and Fourier transform
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ} {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
    {μ τ : Measure (Space d)} {x y r ζ : Space d}
open scoped Real
variable {a b p q t s : ℝ}

open Metric
open scoped Topology

def shellMap (z : ℝ × Sphere3) := z.1 • (z.2 : Space 3)

theorem shellMap_meas : Measurable shellMap := by unfold shellMap; fun_prop

def shellK : Kernel ℝ (Space 3) := (Kernel.id ×ₖ Kernel.const ℝ surface3).map shellMap

instance : IsSFiniteKernel shellK := by unfold shellK; infer_instance

theorem shellK_apply (t : ℝ) : shellK t = surface3.map (fun u : Sphere3 => t • (u : Space 3)) := by
  rw [shellK,Kernel.map_apply _ shellMap_meas,Kernel.prod_apply,Kernel.id_apply,
    Kernel.const_apply,Measure.dirac_prod,Measure.map_map shellMap_meas measurable_prodMk_left]
  rfl

/-- The surface measure at radius t is t² times the dilated unit surface measure.
Division by 4πt leaves the coefficient t/(4π). -/
def waveG3 : Kernel ℝ (Space 3) := Kernel.withDensity shellK
  (fun t _ => ENNReal.ofReal (t/(4*π)))

instance : IsSFiniteKernel waveG3 := by
  exact Kernel.IsSFiniteKernel.withDensity _ fun _ _ => ENNReal.ofReal_ne_top

theorem waveG3_apply (t : ℝ) : waveG3 t =
    ENNReal.ofReal (t/(4*π)) • surface3.map (fun u : Sphere3 => t • (u : Space 3)) := by
  have hm : Measurable (Function.uncurry
      (fun (t : ℝ) (_ : Space 3) => ENNReal.ofReal (t/(4*π)))) :=
    (measurable_fst.div_const _).ennreal_ofReal
  rw [waveG3,Kernel.withDensity_apply _ hm,withDensity_const,shellK_apply]

theorem waveG3_zero : waveG3 0 = 0 := by simp [waveG3_apply]

theorem waveG3_mass (t : ℝ) (_ht : 0 < t) : mass waveG3 t = ENNReal.ofReal t := by
  have hm : Measurable (fun u : Sphere3 => t • (u : Space 3)) := by fun_prop
  rw [mass,waveG3_apply,smul_apply,smul_eq_mul,Measure.map_apply hm MeasurableSet.univ,
    preimage_univ,surface3_total,← ENNReal.ofReal_mul' (by positivity),
    div_mul_cancel₀ _ (by positivity)]

theorem waveG3_rapid (t : ℝ) (ht : 0 < t) : RapidMeasure (waveG3 t) := by
  refine rapid_ball (t := t) ((waveG3_mass t ht).trans_ne ENNReal.ofReal_ne_top) ?_
  have hm : Measurable (fun u : Sphere3 => t • (u : Space 3)) := by fun_prop
  rw [waveG3_apply]
  refine Measure.ae_smul_measure ?_ _
  rw [ae_map_iff hm.aemeasurable (show MeasurableSet {x : Space 3 | ‖x‖ ≤ t} from
    measurableSet_le measurable_id.norm measurable_const)]
  exact ae_of_all _ (fun u => by rw [radius_norm,abs_of_pos ht])

theorem waveG3_symbol : WaveSymbol waveG3 := by
  intro t ht u
  have hm : Measurable (fun u : Sphere3 => t • (u : Space 3)) := by fun_prop
  have hφ : Measurable (fun x : Space 3 => phase x u * 1) :=
    (phase_meas₂ measurable_id measurable_const).mul measurable_const
  rw [waveG3_apply,measureFT,massFT,integral_smul_measure,integral_map hm.aemeasurable
    hφ.aestronglyMeasurable,ENNReal.toReal_ofReal (by positivity)]
  simp only [mul_one,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
  change (t:ℂ)/(4*π) * shell (fun x => phase x u) t = waveH 3 t u
  rw [div_mul_eq_mul_div,shell_phase u ht,mul_div_cancel_left₀ _ (by exact_mod_cast
    (show (4:ℝ)*π ≠ 0 by positivity))]

end BJ2026
