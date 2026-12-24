module

public import BJ2026.TimeSimplex

/-!
# The time increments and cumulative frequency product of (7.11)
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

variable {ρ : Kernel ℝ (Space d)} {t s : ℝ}

variable {β : ℝ} {F : Space d → ℝ≥0∞} {c C : ℝ≥0∞}

variable {A : ℝ → Space d → ℝ≥0∞}

variable {n : ℕ} {E : Type*} [MeasurableSpace E] {m : Measure E}

def squareSymbol (G : Kernel ℝ (Space d)) (t : ℝ) (u : Space d) :=
  ‖measureFT (G t) u‖ₑ ^ (2:ℝ)

def simplexProduct (G : Kernel ℝ (Space d)) (t : ℝ) (v : Fin n → ℝ)
    (z : Fin n → Space d) :=
  ∏ i, squareSymbol G (nextTime v t i - v i) (prefixFreq z i)

theorem simplexProduct_succ (G : Kernel ℝ (Space d)) (t : ℝ) (s : Fin (n+1) → ℝ)
    (z : Fin (n+1) → Space d) :
    simplexProduct G t s z =
    simplexProduct G (s (Fin.last n)) (s ∘ Fin.castSucc) (z ∘ Fin.castSucc) *
      squareSymbol G (t - s (Fin.last n)) (∑ i, z i) := by
  simp only [simplexProduct,Fin.prod_univ_castSucc,prefixFreq_castSucc,prefixFreq_last,
    nextTime_castSucc,nextTime_last,Function.comp_apply]

def nextTest (G : Kernel ℝ (Space d)) (h : Space d → ℂ) (t : ℝ)
    (F : Space d → ℝ≥0∞) (ζ : Space d) :=
  ∫⁻ u, squareSymbol G t (u+ζ) * F (u+ζ) ∂spectralLaw h

variable [IsSFiniteKernel G]

theorem squareSymbol_meas {v : E → ℝ} {z : E → Space d} (hv : Measurable v)
    (hz : Measurable z) : Measurable (fun a => squareSymbol G (v a) (z a)) :=
  ((ft_kernel_meas G).comp (hv.prodMk hz)).eNorm.pow_const _

theorem simplexProduct_meas {v : E → Fin n → ℝ} {z : E → Fin n → Space d}
    {a : E → ℝ} (ha : Measurable a) (hv : Measurable v) (hz : Measurable z) :
    Measurable (fun x => simplexProduct G (a x) (v x) (z x)) :=
  Finset.measurable_fun_prod _ fun i _ => squareSymbol_meas
    ((nextTime_meas hv ha i).sub ((measurable_pi_apply i).comp hv))
    ((prefixFreq_meas i).comp hz)

theorem nextTest_meas (hf : Measurable F) {v : E → ℝ} {z : E → Space d}
    (hv : Measurable v) (hz : Measurable z) :
    Measurable (fun x => nextTest G h (v x) F (z x)) := by
  have hm : Measurable (fun p : E × Space d => p.2 + z p.1) :=
    measurable_snd.add (hz.comp measurable_fst)
  exact ((squareSymbol_meas (G := G) (hv.comp measurable_fst) hm).mul
    (hf.comp hm)).lintegral_prod_right'

theorem nextTest_eq (hh : Measurable h) (hf : Measurable F) (t : ℝ) (ζ : Space d) :
    nextTest G h t F ζ = ∫⁻ u, freqWeight (G t) h ζ u * F (u+ζ) := by
  have hm : Measurable (fun u => squareSymbol G t (u+ζ) * F (u+ζ)) :=
    (squareSymbol_meas measurable_const (measurable_id.add measurable_const)).mul
      (hf.comp (measurable_id.add measurable_const))
  rw [nextTest,spectralLaw,lintegral_withDensity_eq_lintegral_mul _ (symbolDensity_meas hh) hm]
  refine lintegral_congr fun u => ?_
  simp only [symbolDensity,freqWeight,Pi.mul_apply,eNorm_mul,squareSymbol,
    ENNReal.mul_rpow_of_nonneg _ _ zero_lt_two.le]
  ring

theorem simplexProduct_last (hf : Measurable F) (h : Space d → ℂ)
    (t : ℝ) (s : Fin (n+1) → ℝ) :
    (∫⁻ z, simplexProduct G t s z * F (∑ i, z i) ∂tensorMeasure (spectralLaw h) (n+1)) =
    ∫⁻ z, simplexProduct G (s (Fin.last n)) (s ∘ Fin.castSucc) z *
      nextTest G h (t-s (Fin.last n)) F (∑ i, z i) ∂tensorMeasure (spectralLaw h) n := by
  simp_rw [simplexProduct_succ,mul_assoc]
  exact prefix_integral (B := simplexProduct G (s (Fin.last n)) (s ∘ Fin.castSucc))
    (W := fun u => squareSymbol G (t-s (Fin.last n)) u * F u)
    (simplexProduct_meas measurable_const measurable_const measurable_id)
    ((squareSymbol_meas measurable_const measurable_id).mul hf) h

theorem freqChain_simplex (hh : Measurable h) (hf : Measurable F) (n : ℕ) (t : ℝ) :
    (∫⁻ u, F u ∂freqChain G h n t) =
      ∫⁻ s in timeSimplex n t,
        ∫⁻ z, simplexProduct G t s z * F (∑ i, z i) ∂tensorMeasure (spectralLaw h) n
        ∂tensorMeasure volume n := by
  induction n generalizing t F with
  | zero => simp [timeSimplex_zero,simplexProduct,tensorMeasure,freqChain]
  | succ n ih =>
    let W (p : (Fin n → ℝ) × ℝ) :=
      ∫⁻ z, simplexProduct G p.2 p.1 z * nextTest G h (t-p.2) F (∑ i, z i)
        ∂tensorMeasure (spectralLaw h) n
    have hm : Measurable W := ((simplexProduct_meas (G := G) measurable_fst.snd
      measurable_fst.fst measurable_snd).mul
      (nextTest_meas (h := h) (G := G) hf (measurable_const.sub measurable_fst.snd)
        (freqTotal_meas.comp measurable_snd))).lintegral_prod_right'
    rw [freqChain,advance_test hh hf]
    simp_rw [simplexProduct_last hf]
    refine Eq.trans ?_ (timeSimplex_last hm t).symm
    refine lintegral_congr fun s => ?_
    have hs : Measurable (nextTest G h (t-s) F) :=
      nextTest_meas hf measurable_const measurable_id
    refine Eq.trans ?_ (ih hs s)
    exact lintegral_congr fun ζ => (nextTest_eq hh hf (t-s) ζ).symm

theorem Jterm_simplex (hh : Measurable h) (n : ℕ) (t : ℝ) :
    Jterm G h n t =
      ∫⁻ s in timeSimplex n t,
        ∫⁻ z, ∏ i, ‖measureFT (G (nextTime s t i - s i)) (prefixFreq z i)‖ₑ ^ (2:ℝ)
          ∂tensorMeasure (spectralLaw h) n ∂tensorMeasure volume n := by
  simpa only [Jterm,lintegral_one,mul_one,simplexProduct,squareSymbol] using!
    freqChain_simplex (G := G) hh (measurable_const (a := (1:ℝ≥0∞))) n t

end BJ2026
