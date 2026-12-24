module

public import BJ2026.Resolvent

/-!
# Restriction of each partial frequency sum to the same box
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

/-- Monotonicity of the spectral density in the absolute coordinates.
An extended representative permits a singularity on a null set. -/
def CoordinateDecreasing (h : Space d → ℂ) :=
  ∃ g : Space d → ℝ≥0∞, symbolDensity h =ᵐ[volume] g ∧
    ∀ u v : Space d, (∀ i, |u i| ≤ |v i|) → g v ≤ g u

structure PositiveBox (d : ℕ) where
  a : Fin d → ℝ
  pos : ∀ i, 0 < a i

def PositiveBox.region (D : PositiveBox d) :=
  {u : Space d | ∀ i, D.a i ≤ u i ∧ u i ≤ 2 * D.a i}

theorem PositiveBox.meas (D : PositiveBox d) : MeasurableSet D.region := by
  have he : D.region = ⋂ i, (fun x : Space d => x i) ⁻¹' Icc (D.a i) (2 * D.a i) := by
    ext x
    simp only [region,mem_ofPred_eq,mem_iInter,mem_preimage,mem_Icc]
  rw [he]
  exact MeasurableSet.iInter fun i => ((EuclideanSpace.proj i).continuous.measurable)
    measurableSet_Icc

theorem PositiveBox.shift (D : PositiveBox d) {u v : Space d}
    (hu : u ∈ D.region) (hv : v ∈ insert 0 D.region) (i : Fin d) : |(u-v) i| ≤ |u i| := by
  rcases hv with rfl | hv
  · simp
  have h₁ := hu i
  have h₂ := hv i
  have hp := D.pos i
  change |u i-v i| ≤ _
  rw [abs_of_pos (show 0 < u i by linarith),abs_le]
  constructor <;> linarith

theorem CoordinateDecreasing.translate (hh : CoordinateDecreasing h)
    (D : PositiveBox d) (hz : ζ ∈ insert 0 D.region) :
    ∀ᵐ u ∂volume.restrict D.region, symbolDensity h u ≤ symbolDensity h (u-ζ) := by
  obtain ⟨g,hg,h⟩ := hh
  have hs := (measurePreserving_sub_right volume ζ).quasiMeasurePreserving.ae hg
  filter_upwards [ae_restrict_mem D.meas,ae_restrict_of_ae hg,ae_restrict_of_ae hs] with u hu h₁ h₂
  rw [h₁,h₂]
  exact h _ _ (D.shift hu hz)

def boxIntegral (G : Kernel ℝ (Space d)) (h : Space d → ℂ) (D : PositiveBox d) (β : ℝ) :=
  ∫⁻ u in D.region, resolvent G β u * symbolDensity h u

variable [IsSFiniteKernel G]

theorem spectralStep_box (hm : Measurable h) (hh : CoordinateDecreasing h) (D : PositiveBox d)
    (hz : ζ ∈ insert 0 D.region) (hf : ∀ u ∈ D.region, C ≤ F u) :
    boxIntegral G h D β * C ≤ spectralStep G h β F ζ := by
  have h' : Measurable fun u => resolvent G β u * symbolDensity h u :=
    (resolvent_meas G β).mul (symbolDensity_meas hm)
  rw [boxIntegral,← lintegral_mul_const _ h',spectralStep,← lintegral_sub_right_eq_self
    (fun ξ => resolvent G β (ξ+ζ) * symbolDensity h ξ * F (ξ+ζ)) ζ]
  refine le_trans ?_ (setLIntegral_le_lintegral D.region _)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem D.meas,hh.translate D hz] with u hu hd
  rw [sub_add_cancel]
  exact mul_le_mul' (mul_le_mul_right hd _) (hf u hu)

theorem Qterm_box (hm : Measurable h) (hh : CoordinateDecreasing h) (D : PositiveBox d)
    (β : ℝ) (n : ℕ) : boxIntegral G h D β ^ n ≤ Qterm G h β n := by
  suffices ∀ ζ ∈ insert 0 D.region, boxIntegral G h D β ^ n ≤
      (spectralStep G h β)^[n] (fun _ => 1) ζ from this _ (mem_insert _ _)
  induction n with
  | zero => simp
  | succ n ih =>
    intro ζ hz
    rw [pow_succ',Function.iterate_succ_apply']
    exact spectralStep_box hm hh D hz fun u hu => ih u (mem_insert_of_mem _ hu)

theorem laplace_infinite (hm : Measurable h) (hh : CoordinateDecreasing h)
    (D : PositiveBox d) (hβ : 0 < β) (hC : C ≠ 0) (hr : 1 ≤ c * boxIntegral G h D β) :
    laplace dt β (momentSeries G h C c) = ∞ := by
  have hs : (∑' n : ℕ, c^n * Qterm G h β n) = ∞ := by
    apply top_unique
    calc
      _ = ∑' n : ℕ, (c * boxIntegral G h D β)^n := by
        rw [ENNReal.tsum_geometric,tsub_eq_zero_of_le hr,ENNReal.inv_zero]
      _ ≤ _ := by
        apply tsum_le_tsum
        intro n
        rw [mul_pow]
        exact mul_le_mul_right (Qterm_box hm hh D β n) _
  rw [laplace_series hm hβ,hs,ENNReal.mul_top]
  exact mul_ne_zero hC (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)

end BJ2026
