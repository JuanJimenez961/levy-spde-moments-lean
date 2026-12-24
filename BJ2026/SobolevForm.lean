module

public import BJ2026.SobolevWeight

/-!
# The best upper bound for the positive spectral quadratic form
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open Metric
open scoped Topology
variable {d : ℕ} {m : Measure (Space d)} {W : Space d → Space d → ℝ≥0∞}
  {F H U V : Space d → ℝ≥0∞} {x y : Space d} {c b M ε : ℝ≥0∞} {R S : ℝ}

open FourierTransform SchwartzMap
open scoped ComplexConjugate Real
variable {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
  {α a t s β : ℝ} {μ : Measure (Space d)}

variable {δ u v r q γ T : ℝ} {C : ℝ≥0∞}

open scoped RealInnerProductSpace
variable {f k : Space d → ℝ} {φ ψ g j : Space d → ℂ}

def spectralForm (h : Space d → ℂ) (F : Space d → ℝ≥0∞) :=
  ∫⁻ z, symbolDensity h z * ∫⁻ x, F (x-z) * F x

def greenLift (F : Space d → ℝ≥0∞) (x : Space d) := sobolevWeight x * F x

theorem greenLift_meas (hf : Measurable F) : Measurable (greenLift F) :=
  sobolevWeight_meas.mul hf

theorem greenLift_cancel (F : Space d → ℝ≥0∞) (x : Space d) :
    greenWeight 1 x * greenLift F x = F x := by
  rw [greenLift,← mul_assoc,green_cancel,one_mul]

theorem lift_pairing (hf : Measurable F) (hu : Measurable U) :
    pairing (greenMeasure d) (greenLift F) U = ∫⁻ x, F x * U x := by
  rw [pairing,green_integral (F := fun x => greenLift F x * U x) ((greenLift_meas hf).mul hu)]
  simp only [← mul_assoc,greenLift_cancel]

theorem lift_mass (hf : Measurable F) :
    pairing (greenMeasure d) (greenLift F) (greenLift F) = pairing (sobolevMeasure d) F F := by
  rw [lift_pairing hf (greenLift_meas hf),pairing,sobolev_integral (F := fun x => F x * F x) (hf.mul hf)]
  exact lintegral_congr fun _ => mul_left_comm _ _ _

theorem lift_step (A : SpectralPair κ h) (hf : Measurable F) (x : Space d) :
    greenStep h (greenLift F) x = ∫⁻ z, symbolDensity h z * F (x+z) := by
  rw [greenStep_spectral A (greenLift_meas hf)]
  refine lintegral_congr fun z => ?_
  rw [mul_comm (greenWeight _ _),mul_assoc,greenLift_cancel,add_comm]

theorem lift_form (A : SpectralPair κ h) (hf : Measurable F)
    (S : SymmetricStep (greenMeasure d) (greenJump h)) :
    pairing (greenMeasure d) (greenLift F) (greenStep h (greenLift F)) =
      spectralForm h F := by
  rw [lift_pairing (U := greenStep h (greenLift F)) hf (S.map (greenLift_meas hf))]
  have hm : Measurable (fun p : Space d × Space d =>
      F p.1 * (symbolDensity h p.2 * F (p.1+p.2))) :=
    (hf.comp measurable_fst).mul (((symbolDensity_meas A.symbol.1).comp measurable_snd).mul
      (hf.comp (measurable_fst.add measurable_snd)))
  calc
    _ = ∫⁻ x, ∫⁻ z, F x * (symbolDensity h z * F (x+z)) := by
      refine lintegral_congr fun x => ?_
      rw [lift_step A hf,lintegral_const_mul _ (show Measurable (fun z => symbolDensity h z * F (x+z)) from ((symbolDensity_meas A.symbol.1).mul
        (hf.comp (measurable_const.add measurable_id))))]
    _ = ∫⁻ z, ∫⁻ x, F x * (symbolDensity h z * F (x+z)) :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      refine lintegral_congr fun z => ?_
      rw [← lintegral_add_right_eq_self (fun x => F (x-z) * F x) z]
      simp only [add_sub_cancel_right]
      rw [← lintegral_const_mul _ (show Measurable (fun x => F x * F (x+z)) from hf.mul (hf.comp (measurable_id.add_const z)))]
      exact lintegral_congr fun _ => mul_left_comm _ _ _

theorem spectralForm_le (A : SpectralPair κ h) (hf : Measurable F)
    (S : SymmetricStep (greenMeasure d) (greenJump h)) (hi : pairing (sobolevMeasure d) F F ≠ ∞) :
    spectralForm h F ≤ rho h * pairing (sobolevMeasure d) F F := by
  rw [← lift_form A hf S,← lift_mass hf]
  exact S.quadratic (greenLift_meas hf) (by rw [lift_mass hf]; exact hi)

theorem rho_le_of_form (A : SpectralPair κ h) (S : SymmetricStep (greenMeasure d) (greenJump h))
    (H : ∀ F, Measurable F → (∀ x, F x ≠ ∞) → pairing (sobolevMeasure d) F F ≠ ∞ →
      spectralForm h F ≤ C * pairing (sobolevMeasure d) F F) :
    rho h ≤ C := by
  refine S.rayleigh_le_of_trial fun U hu => ?_
  let F := fun x => greenWeight 1 x * U x
  have hm : Measurable F := (greenWeight_meas _).mul hu.meas
  have he : greenLift F = U := by
    funext x
    rw [greenLift,show F x = greenWeight 1 x * U x from rfl,← mul_assoc,mul_comm (sobolevWeight _),green_cancel,one_mul]
  have hi := hu.square (greenMeasure d)
  rw [← he] at hi ⊢
  change pairing _ _ (greenStep h _) ≤ _
  rw [lift_form A hm S,lift_mass hm]
  refine H F hm (fun x => ?_) (by rw [← lift_mass hm]; exact hi)
  obtain ⟨M,hM,hb⟩ := hu.bound
  exact ENNReal.mul_ne_top (greenWeight_finite _) (ne_top_of_le_ne_top hM (hb _))

end BJ2026
