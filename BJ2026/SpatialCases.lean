module

public import BJ2026.ProductKernels
public import BJ2026.LinearSymbol
public import BJ2026.EnergySmoothing

/-!
# Assumption A2 for ordinary kernels and for the products of Example 7
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {κ f : Space d → ℝ} {h : Space d → ℂ}
    {k c : Fin d → Space 1 → ℝ} {g : Fin d → Space 1 → ℂ}

/-- In Example 7 the off-origin requirement is imposed on each line.
A product is allowed to be singular on any of the coordinate hyperplanes. -/
inductive SpatialA2 {d : ℕ} : (Space d → ℝ) → (Space d → ℂ) → (Space d → ℝ) → Prop
  | ordinary {κ f : Space d → ℝ} {h : Space d → ℂ} (b : A2 κ h f) : SpatialA2 κ h f
  | product {k c : Fin d → Space 1 → ℝ} {g : Fin d → Space 1 → ℂ}
      (a : ∀ i, A1 (k i) (g i) (c i)) (b : ∀ i, A2 (k i) (g i) (c i)) :
      SpatialA2 (tensorFn k) (tensorFn g) (tensorFn c)

theorem tensor_assumptions (a : ∀ i, A1 (k i) (g i) (c i)) (b : ∀ i, A2 (k i) (g i) (c i)) :
    A1 (tensorFn k) (tensorFn g) (tensorFn c) ∧
    SpatialA2 (tensorFn k) (tensorFn g) (tensorFn c) :=
  ⟨tensor_A1 a,.product a b⟩

theorem tensor_even (he : ∀ i, Function.Even (k i)) : Function.Even (tensorFn k) := by
  intro x
  apply Finset.prod_congr rfl
  intro i _
  have hn : axisPoint i (-x) = -axisPoint i x := map_neg linePoint _
  rw [hn,he i _]

namespace SpatialA2

theorem nonneg (B : SpatialA2 κ h f) : ∀ x, 0 ≤ κ x := by
  cases B with
  | ordinary b => exact b.nonneg
  | product _ b => exact fun _ => Finset.prod_nonneg fun i _ => (b i).nonneg _

theorem even (B : SpatialA2 κ h f) : Function.Even κ := by
  cases B with
  | ordinary b => exact b.even
  | product _ b => exact tensor_even fun i => (b i).even

theorem cov_even (B : SpatialA2 κ h f) : Function.Even f := by
  cases B with
  | ordinary b => exact b.cov_even
  | product _ b => exact tensor_even fun i => (b i).cov_even

theorem spectral (B : SpatialA2 κ h f) : ∀ x, onPositiveAxis (h x) := by
  cases B with
  | ordinary b => exact b.spectral
  | product _ b =>
    intro x
    rw [onPositiveAxis,tensorFn,norm_prod,Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun i _ => (b i).spectral _

theorem continuity (B : SpatialA2 κ h f) [NeZero d] :
    (∀ᵐ x ∂volume, ContinuousAt κ x) ∧ (∀ᵐ x ∂volume, ContinuousAt f x) := by
  cases B with
  | ordinary b => exact b.continuity
  | product _ b => exact ⟨(tensor_continuity b).mono fun _ e => e.1,
      (tensor_continuity b).mono fun _ e => e.2⟩

theorem even_ae (B : SpatialA2 κ h f) (A : A1 κ h f) :
    ∀ᵐ w ∂volume, h (-w) = h w := by
  filter_upwards [A.a.hermitian] with w hw
  rw [hw,← show (↑‖h w‖:ℂ) = h w from B.spectral w,Complex.conj_ofReal]

theorem rootSpectrum (B : SpatialA2 κ h f) (A : A1 κ h f) :
    PositiveSpectrum κ (fun x => ‖h x‖) := by
  have he : complexify (fun x => ‖h x‖) = h := funext B.spectral
  obtain ⟨hm,l,hl,hi⟩ := A.a.symbol
  exact ⟨by rw [he]; exact A.a,hm.norm,⟨hm.norm,l,hl,by simpa using hi⟩,B.nonneg,fun _ => norm_nonneg _⟩

end SpatialA2

end BJ2026
