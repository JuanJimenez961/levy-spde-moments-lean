module

public import BJ2026.FrequencyIntegral
public import BJ2026.WalshIntegral

/-!
# Real Gaussian tests and their covariance under the colored Walsh integral
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped ComplexConjugate
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {f g : ST d → ℝ} {u v : ST d → ℂ} {X Y : Ω → ℝ} {Z W : Ω → ℂ}
open FourierTransform SchwartzMap
open scoped Topology ContDiff
variable {a b : ST d → ℂ} {κ k : Space d → ℝ} {h : Space d → ℂ}
  {F : ℝ → Space d → ℂ}
variable {w : GaussianWhite d P}

def realToComplex (f : ST d → ℝ) (z : ST d) : ℂ := f z

def realSection (κ : Space d → ℝ) (f : ST d → ℝ) (z : ST d) :=
  spConv κ volume (fun y => f (z.1,y)) z.2

theorem realSection_eq (κ : Space d → ℝ) (f : ST d → ℝ) :
    sectionConv κ (realToComplex f) = realToComplex (realSection κ f) := by
  ext1 z
  exact congrFun (cConv_real volume (fun y => f (z.1,y)) κ) z.2

theorem realSection_meas (hk : Measurable κ) (hf : Measurable f) :
    Measurable (realSection κ f) := by
  have hm := sectionConv_meas hk (Complex.continuous_ofReal.measurable.comp hf)
  rw [show (Complex.ofReal ∘ f) = realToComplex f from rfl,realSection_eq] at hm
  exact Complex.continuous_re.measurable.comp hm

theorem realSection_square (A : A1 κ h k) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    MemLp (realSection κ f) 2 (base d) := by
  have hi := (spacetimeTest (Φ := realToComplex f) A (Complex.ofRealCLM.contDiff.comp hf)
    (hc.comp_left (map_zero Complex.ofRealCLM))).1
  rw [realSection_eq] at hi
  exact hi.re

theorem realSection_pair (A : A1 κ h k)
    (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (cg : HasCompactSupport g) :
    (↑(∫ z, realSection κ f z * realSection κ g z ∂base d) : ℂ) =
      ∫ t, ∫ x, spaceFT (realToComplex f) (t,x) * conj (spaceFT (realToComplex g) (t,x))
        ∂spectralLaw h ∂dt := by
  have H := section_pair (u := realToComplex f) (v := realToComplex g) A
    (Complex.ofRealCLM.contDiff.comp hf) (cf.comp_left (map_zero Complex.ofRealCLM))
    (Complex.ofRealCLM.contDiff.comp hg) (cg.comp_left (map_zero Complex.ofRealCLM))
  rw [← H,realSection_eq,realSection_eq,← integral_complex_ofReal]
  simp only [realToComplex,Complex.conj_ofReal,Complex.ofReal_mul]

namespace GaussianWhite
variable (w : GaussianWhite d P)

def whiteEval (f : ST d → ℝ) := w.walsh (deterministic f)

theorem whiteEval_mean (hf : MemLp f 2 (base d)) : (∫ o, w.whiteEval f o ∂P) = 0 := by
  have := w.probability
  exact w.walsh_mean (hf.comp_measurePreserving measurePreserving_fst)

theorem whiteEval_pair (mf : Measurable f) (hf : MemLp f 2 (base d))
    (mg : Measurable g) (hg : MemLp g 2 (base d)) :
    (∫ o, w.whiteEval f o * w.whiteEval g o ∂P) = ∫ z, f z * g z ∂base d := by
  have := w.probability
  rw [whiteEval,whiteEval,w.walsh_inner (w.clock.deterministic_predictable mf)
    (hf.comp_measurePreserving measurePreserving_fst) (w.clock.deterministic_predictable mg)
    (hg.comp_measurePreserving measurePreserving_fst)]
  simpa only [deterministic,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] using
    integral_fun_fst (μ := base d) (ν := P) (fun z => f z * g z)

def coloredEval (κ : Space d → ℝ) (f : ST d → ℝ) := w.whiteEval (realSection κ f)

theorem coloredEval_mean (A : A1 κ h k) (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) :
    (∫ o, w.coloredEval κ f o ∂P) = 0 :=
  w.whiteEval_mean (realSection_square A hf cf)

theorem coloredEval_pair (A : A1 κ h k)
    (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (cg : HasCompactSupport g) :
    (↑(∫ o, w.coloredEval κ f o * w.coloredEval κ g o ∂P) : ℂ) =
      ∫ t, ∫ x, spaceFT (realToComplex f) (t,x) * conj (spaceFT (realToComplex g) (t,x))
        ∂spectralLaw h ∂dt := by
  rw [coloredEval,coloredEval,w.whiteEval_pair
    (realSection_meas A.a.kernel.1 hf.continuous.measurable) (realSection_square A hf cf)
    (realSection_meas A.a.kernel.1 hg.continuous.measurable) (realSection_square A hg cg),
    realSection_pair A hf cf hg cg]

end GaussianWhite

end BJ2026
