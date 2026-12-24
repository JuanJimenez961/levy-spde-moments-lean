module

public import BJ2026.ResolventSpectrum
public import BJ2026.HermitianSpace
public import BJ2026.TensorLast

/-!
# Cumulative frequencies and the product measure in (6.8)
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

theorem tensor_last_integral [SigmaFinite m] {W : (Fin n → E) × E → ℝ≥0∞}
    (hm : Measurable W) :
    (∫⁻ z, W (z ∘ Fin.castSucc,z (Fin.last n)) ∂tensorMeasure m (n+1)) =
      ∫⁻ x, ∫⁻ y, W (x,y) ∂m ∂tensorMeasure m n := by
  rw [← lintegral_prod W hm.aemeasurable,← (splitLast_mp m n).lintegral_comp hm]
  exact lintegral_congr fun z => by rw [splitLast_apply]

theorem tensor_last_outer [SigmaFinite m] {W : (Fin n → E) × E → ℝ≥0∞}
    (hm : Measurable W) :
    (∫⁻ z, W (z ∘ Fin.castSucc,z (Fin.last n)) ∂tensorMeasure m (n+1)) =
      ∫⁻ y, ∫⁻ x, W (x,y) ∂tensorMeasure m n ∂m := by
  rw [← lintegral_prod_symm W hm.aemeasurable,← (splitLast_mp m n).lintegral_comp hm]
  exact lintegral_congr fun z => by rw [splitLast_apply]

def prefixFreq (z : Fin n → Space d) (i : Fin n) :=
  ∑ j, if j ≤ i then z j else 0

theorem prefixFreq_meas (i : Fin n) :
    Measurable (fun z : Fin n → Space d => prefixFreq z i) := by
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  by_cases hj : j ≤ i <;> simp only [hj,ite_true,ite_false]
  · exact measurable_pi_apply j
  · exact measurable_const

theorem prefixFreq_castSucc (z : Fin (n+1) → Space d) (i : Fin n) :
    prefixFreq z i.castSucc = prefixFreq (z ∘ Fin.castSucc) i := by
  simp only [prefixFreq,Fin.sum_univ_castSucc,Fin.castSucc_le_castSucc_iff,
    not_le.mpr (Fin.castSucc_lt_last i),ite_false,add_zero,Function.comp_def]

theorem prefixFreq_last (z : Fin (n+1) → Space d) :
    prefixFreq z (Fin.last n) = ∑ i, z i := by
  simp only [prefixFreq,Fin.le_last,ite_true]

theorem freqTotal_meas : Measurable (fun z : Fin n → Space d => ∑ i, z i) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i

variable [IsSFiniteKernel G]

theorem spectralStep_integral (hh : Measurable h) (hf : Measurable F) (β : ℝ) (ζ : Space d) :
    spectralStep G h β F ζ =
      ∫⁻ u, resolvent G β (u+ζ) * F (u+ζ) ∂spectralLaw h := by
  have hm : Measurable (fun u => resolvent G β (u+ζ) * F (u+ζ)) :=
    ((resolvent_meas G β).mul hf).comp (measurable_id.add measurable_const)
  rw [spectralLaw,lintegral_withDensity_eq_lintegral_mul _ (symbolDensity_meas hh) hm]
  exact lintegral_congr fun u => by simp only [Pi.mul_apply]; ring

def freqProduct (G : Kernel ℝ (Space d)) (β : ℝ) (z : Fin n → Space d) :=
  ∏ i, resolvent G β (prefixFreq z i)

theorem freqProduct_meas : Measurable (fun z : Fin n → Space d => freqProduct G β z) :=
  Finset.measurable_fun_prod _ fun i _ => (resolvent_meas G β).comp (prefixFreq_meas i)

omit [IsSFiniteKernel G] in
theorem freqProduct_succ (z : Fin (n+1) → Space d) :
    freqProduct G β z = freqProduct G β (z ∘ Fin.castSucc) * resolvent G β (∑ i, z i) := by
  simp only [freqProduct,Fin.prod_univ_castSucc,prefixFreq_last,prefixFreq_castSucc]

omit [IsSFiniteKernel G] in
theorem prefix_integral {B : (Fin n → Space d) → ℝ≥0∞} {W : Space d → ℝ≥0∞}
    (hb : Measurable B) (hw : Measurable W) (h : Space d → ℂ) :
    (∫⁻ z, B (z ∘ Fin.castSucc) * W (∑ i, z i) ∂tensorMeasure (spectralLaw h) (n+1)) =
    ∫⁻ x, B x * (∫⁻ u, W (u + ∑ i, x i) ∂spectralLaw h) ∂tensorMeasure (spectralLaw h) n := by
  let R (p : (Fin n → Space d) × Space d) := B p.1 * W (p.2 + ∑ i, p.1 i)
  have hm : Measurable R := (hb.comp measurable_fst).mul (hw.comp
    (measurable_snd.add (freqTotal_meas.comp measurable_fst)))
  refine Eq.trans ?_ ((tensor_last_integral (m := spectralLaw h) hm).trans ?_)
  · exact lintegral_congr fun z => by
      simp only [R,Fin.sum_univ_castSucc,Function.comp_apply,add_comm]
  · exact lintegral_congr fun x => lintegral_const_mul (μ := spectralLaw h) (B x)
      (show Measurable (fun u => W (u + ∑ i, x i)) from
        hw.comp (measurable_id.add measurable_const))

theorem spectralStep_iterate (hh : Measurable h) (hf : Measurable F) (β : ℝ) (n : ℕ) :
    ((spectralStep G h β)^[n] F) 0 =
      ∫⁻ z, freqProduct G β z * F (∑ i, z i) ∂tensorMeasure (spectralLaw h) n := by
  induction n generalizing F with
  | zero => simp [freqProduct,tensorMeasure]
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih (spectralStep_meas hh hf)]
    simp_rw [freqProduct_succ,mul_assoc,spectralStep_integral hh hf]
    exact (prefix_integral (B := fun z : Fin n → Space d => freqProduct G β z)
      (W := fun ζ => resolvent G β ζ * F ζ) freqProduct_meas
      ((resolvent_meas G β).mul hf) h).symm

theorem Qterm_product (hh : Measurable h) (β : ℝ) (n : ℕ) :
    Qterm G h β n =
      ∫⁻ z, ∏ i, resolvent G β (prefixFreq z i) ∂tensorMeasure (spectralLaw h) n := by
  simpa only [Qterm,mul_one,freqProduct] using! spectralStep_iterate (G := G) hh
    (measurable_const (a := (1:ℝ≥0∞))) β n

end BJ2026
