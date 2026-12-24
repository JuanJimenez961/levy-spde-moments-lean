module

public import BJ2026.WaveThree

/-!
# Dalang’s condition and the local spectral integral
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


structure Dalang (h : Space d → ℂ) : Prop where
  meas : Measurable h
  finite : (∫⁻ u, greenWeight 1 u * symbolDensity h u) ≠ ∞

def LocalSpectrum (G : Kernel ℝ (Space d)) (h : Space d → ℂ) :=
  ∀ T, 0 < T → (∫⁻ t, spectralPower (G t) h ∂during T) ≠ ∞

theorem spectralPower_weight (G : Kernel ℝ (Space d)) (h : Space d → ℂ) (t : ℝ) :
    spectralPower (G t) h = ∫⁻ u, freqWeight (G t) h 0 u := by
  simp only [spectralPower,power2,freqWeight,add_zero]

theorem spectralPower_laplace (G : Kernel ℝ (Space d)) [IsSFiniteKernel G]
    (hm : Measurable h) (β : ℝ) :
    laplace dt β (fun t => spectralPower (G t) h) =
      ∫⁻ u, resolvent G β u * symbolDensity h u := by
  have he : Measurable (Function.uncurry (fun t u => freqWeight (G t) h 0 u)) :=
    freqWeight_meas hm measurable_fst measurable_const measurable_snd
  simp_rw [spectralPower_weight,laplace_integral he,laplace_freqWeight,add_zero]

theorem local_of_laplace {f : ℝ → ℝ≥0∞} {β : ℝ} (hb : 0 ≤ β)
    (h : laplace dt β f ≠ ∞) (T : ℝ) :
    (∫⁻ t, f t ∂during T) ≠ ∞ := by
  have hf := ne_top_of_le_ne_top h (laplace_mono (during_le T) β f)
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (expo_fin β T) hf)
  rw [laplace,← lintegral_const_mul' _ _ (expo_fin _ _)]
  apply lintegral_mono_ae
  filter_upwards [during_mem T] with t ht
  rw [← mul_assoc,← expo_sub]
  exact le_mul_of_one_le_left' (one_le_expo hb (sub_nonneg.mpr ht.2.le))

theorem HeatSymbol.local [IsSFiniteKernel G] (bg : HeatSymbol G) (b : Dalang h) :
    LocalSpectrum G h := by
  have he := spectralPower_laplace G b.meas 1
  simp_rw [bg.laplace zero_lt_one] at he
  exact fun T _ => local_of_laplace zero_le_one (he.trans_ne b.finite) T

theorem WaveSymbol.local [IsSFiniteKernel G] (bg : WaveSymbol G) (b : Dalang h) :
    LocalSpectrum G h := by
  have he := spectralPower_laplace G b.meas 2
  simp_rw [bg.laplace zero_lt_two,show (2:ℝ)^2/4 = 1 by norm_num,mul_assoc] at he
  rw [lintegral_const_mul' _ _ (by norm_num)] at he
  exact fun T _ => local_of_laplace zero_lt_two.le (he.trans_ne
    (ENNReal.mul_ne_top (by norm_num) b.finite)) T

theorem heat_hypothesis (hd : 0 < d) (b : Dalang h) : HypothesisB (heatG d) h := by
  have hi := (heatG_symbol d).local b
  refine ⟨heatG_rapid hd,hi,fun _ _ => ⟨1,ENNReal.one_ne_top,fun _ ht =>
    (heatG_mass d ht.1).le⟩,fun w => ⟨_,heatG_continuous d w,fun _ _ => rfl⟩,
    1,zero_lt_one,heatG d,inferInstance,
    heatG_rapid hd,fun t ht u hu => heatG_increment _ ht hu.1,hi⟩

end BJ2026
