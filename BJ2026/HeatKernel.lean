module

public import BJ2026.HeatSpectrum

/-!
# Measurable heat kernel with the prescribed time-zero value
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

def physicalKernel (k : ℝ → Space d → ℝ) (zero : Measure (Space d)) :=
  Kernel.piecewise (measurableSet_Ioi (a := (0:ℝ)))
    (Kernel.withDensity (Kernel.const ℝ volume) (fun t x => ‖k t x‖ₑ))
    (Kernel.const ℝ zero)

instance (k : ℝ → Space d → ℝ) (m : Measure (Space d)) [SFinite m] :
    IsSFiniteKernel (physicalKernel k m) := by
  have := Kernel.IsSFiniteKernel.withDensity (Kernel.const ℝ volume)
    (f := fun t x => ‖k t x‖ₑ) (fun _ _ => eNorm_ne_top)
  unfold physicalKernel
  infer_instance

theorem physicalKernel_pos {k : ℝ → Space d → ℝ} (hk : Measurable (Function.uncurry k))
    (m : Measure (Space d)) (ht : 0 < t) :
    physicalKernel k m t = spatialLaw (fun x => ‖k t x‖ₑ) := by
  have hm : Measurable (Function.uncurry (fun t x => ‖k t x‖ₑ)) := hk.eNorm
  rw [physicalKernel,Kernel.piecewise_apply,ite_eq_left (mem_Ioi.mpr ht),
    Kernel.withDensity_apply _ hm,Kernel.const_apply]
  rfl

theorem physicalKernel_zero (k : ℝ → Space d → ℝ) (m : Measure (Space d)) :
    physicalKernel k m 0 = m := by
  rw [physicalKernel,Kernel.piecewise_apply,ite_eq_right (by simp),Kernel.const_apply]

def heatG (d : ℕ) := physicalKernel (heat d) (Measure.dirac 0)

instance (d : ℕ) : IsSFiniteKernel (heatG d) := by unfold heatG; infer_instance

theorem heatG_apply (d : ℕ) (ht : 0 < t) :
    heatG d t = spatialLaw (fun x => ‖heat d t x‖ₑ) :=
  physicalKernel_pos (heat_joint d) _ ht

theorem heatG_zero (d : ℕ) : heatG d 0 = Measure.dirac 0 := physicalKernel_zero _ _

theorem heatG_symbol (d : ℕ) : HeatSymbol (heatG d) := by
  intro t ht u
  rw [heatG_apply d ht,measureFT_density (heat_continuous _ _).measurable
    (fun x => (heat_pos ht x).le),heat_fourier d ht]
  rfl

theorem heatG_rapid (hd : 0 < d) (t : ℝ) (ht : 0 < t) : RapidMeasure (heatG d t) := by
  rw [heatG_apply d ht]
  exact heat_rapid hd ht

theorem heatG_mass (d : ℕ) (ht : 0 < t) : mass (heatG d) t = 1 := by
  rw [mass,heatG_apply d ht,mass_density (heat_integrable d ht)
    (fun x => (heat_pos ht x).le),heat_integral d ht,ENNReal.ofReal_one]

theorem heatG_transform (d : ℕ) (ht : 0 ≤ t) (u : Space d) :
    measureFT (heatG d t) u = (heatFactor t (angular u) : ℂ) := by
  rcases ht.eq_or_lt with rfl|ht
  · simp [heatG_zero,measureFT,massFT,phase,heatFactor]
  · exact heatG_symbol d t ht u

theorem heatG_continuous (d : ℕ) (u : Space d) :
    ContinuousOn (fun t => measureFT (heatG d t) u) (Ici 0) := by
  refine ContinuousOn.congr (f := fun t => (heatFactor t (angular u) : ℂ))
    (by unfold heatFactor; fun_prop) (fun t ht => heatG_transform d ht u)

theorem heatG_increment (d : ℕ) (ht : 0 < t) (hs : 0 ≤ s) (u : Space d) :
    ‖measureFT (heatG d (t+s)) u - measureFT (heatG d t) u‖ ≤
      ‖measureFT (heatG d t) u‖ := by
  rw [heatG_symbol d (t+s) (by positivity),heatG_symbol d t ht,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,abs_le,Real.norm_of_nonneg
      (show 0 ≤ heatFactor t (angular u) from (Real.exp_pos _).le)]
  unfold heatFactor
  constructor
  · linarith [Real.exp_pos (-(t+s)*angular u^2/2)]
  · exact (sub_le_self _ (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr
      (by nlinarith [mul_nonneg hs (sq_nonneg (angular u))]))

end BJ2026
