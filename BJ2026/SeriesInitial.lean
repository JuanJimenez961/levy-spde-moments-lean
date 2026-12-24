module

public import BJ2026.OrderedPair
public import BJ2026.FreeSolution

/-!
# Appendix C. Order zero, the first chaos contribution and the free solution
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {n : ℕ} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)} {η l : ℝ} {a : ST d}
    {Z : LevyIntegration.Field d Ω} {e : Equation}
variable {A : Type*} [MeasurableSpace A] {Q : Measure A} [SigmaFinite Q]
    {Y : LevyIntegration.Field d A} {h : Space d → ℂ} {x y : Space d} {t β : ℝ}

variable [IsSFiniteKernel G]

theorem Jterm_one_spectral (G : Kernel ℝ (Space d)) [IsSFiniteKernel G] (hh : Measurable h)
    (t : ℝ) : Jterm G h 1 t = ∫⁻ s, spectralPower (G s) h ∂during t := by
  rw [Jterm,freqChain,advance_mass hh,← during_flip t (fun s => spectralPower (G s) h)]
  simp only [freqChain,Kernel.const_apply,lintegral_dirac,freqWeight,add_zero,spectralPower,power2]

theorem Jterm_one (A : SpectralPair κ h) (hr : ∀ t, 0 < t → RapidMeasure (G t))
    (hn : ∀ x, 0 ≤ κ x) (t : ℝ) :
    Jterm G h 1 t = kernelMoment G κ 2 t := by
  rw [Jterm_one_spectral G A.symbol.1,kernelMoment_spectral hr A hn]

theorem Jterm_initial (G : Kernel ℝ (Space d)) [IsSFiniteKernel G] (hh : Measurable h)
    (n : ℕ) : Jterm G h (n+1) 0 = 0 := by
  rw [Jterm,freqChain,advance_mass hh,during_zero le_rfl,lintegral_zero_measure]

private theorem split_mass (u : ℕ → ℝ≥0∞) (hu : u 0 = 1) :
    ∑' n : ℕ, u n = 1 + ∑' n : ℕ, u (n+1) := by
  rw [tsum_eq_zero_add' CompleteLattice.summable,hu]

theorem momentSeries_split (G : Kernel ℝ (Space d)) [IsSFiniteKernel G]
    (h : Space d → ℂ) (C c : ℝ≥0∞) (t : ℝ) :
    momentSeries G h C c t =
      C * (1 + ∑' n : ℕ, c^(n+1) * Jterm G h (n+1) t) := by
  exact congrArg (C * ·) (split_mass (fun n => c^n * Jterm G h n t)
    (by simp only [pow_zero,Jterm_zero,one_mul]))

theorem momentSeries_initial (G : Kernel ℝ (Space d)) [IsSFiniteKernel G] (hh : Measurable h)
    (C c : ℝ≥0∞) : momentSeries G h C c 0 = C := by
  simp [momentSeries_split,Jterm_initial G hh]

theorem momentSeries_zero_coupling (G : Kernel ℝ (Space d)) [IsSFiniteKernel G]
    (h : Space d → ℂ) (C : ℝ≥0∞) (t : ℝ) : momentSeries G h C 0 t = C := by
  simp [momentSeries_split]

theorem anderson_first_energy (hw : ξ.White) (b : LinearData G κ) (A : SpectralPair κ h)
    (hr : ∀ t, 0 < t → RapidMeasure (G t)) (hn : ∀ x, 0 ≤ κ x)
    (η l t : ℝ) (x : Space d) :
    ENNReal.ofReal ‖sym (andersonKernel hw b η l 1 (t,x))‖^2 =
      ‖η‖ₑ^2 * ξ.variance * ‖l‖ₑ^2 * kernelMoment G κ 2 t := by
  have h₁ := anderson_factorial hw b A hr hn η l 1 t x
  rw [Jterm_one A hr hn] at h₁
  simpa [factorialWeight,ENNReal.ofReal_pow (norm_nonneg _),mul_assoc] using h₁

theorem Mild.zero_coupling (s : Mild ξ G κ e Z) (hu : UniformMoment P 2 Z)
    (hw : ξ.White) (b : KernelData G κ) (hb : e.b = 0)
    (hl : ∀ r, e.σ r = (0:ℝ)*r) (a : ST d) :
    pt Z a =ᵐ[P] fun _ => e.η :=
  s.equilibrium hu hw b (by rw [hl,zero_mul]) (by rw [hb]; rfl) a

end BJ2026
