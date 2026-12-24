module

public import BJ2026.RandomGram

/-!
# Hypothesis A at a fixed time

All two-point functions are uncentered. Coordinates of the representing
measure are unitary frequencies. The sign can be reversed by symmetry.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ}


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Space d → Ω → ℝ}
    {g : Space d → ℝ} {τ μ : Measure (Space d)}

structure Stationary (P : Measure Ω) (Z : Space d → Ω → ℝ) (g : Space d → ℝ) : Prop where
  meas : Measurable (Function.uncurry Z)
  sq (y) : MemLp (Z y) 2 P
  eq (y z) : (∫ ω, Z y ω * Z z ω ∂P) = g (y-z)

def Spectrum (g : Space d → ℝ) (τ : Measure (Space d)) :=
  ∀ r, (∫ ζ, phase r ζ ∂τ) = (g r : ℂ)

theorem Stationary.even (a : Stationary P Z g) (r) : g (-r) = g r := by
  simpa only [zero_sub,sub_zero,mul_comm] using (a.eq 0 r).symm.trans
    ((integral_congr_ae (ae_of_all _ fun ω => mul_comm (Z 0 ω) (Z r ω))).trans (a.eq r 0))

theorem Stationary.diagonal (a : Stationary P Z g) (y : Space d) :
    (∫ ω, ‖Z y ω‖^2 ∂P) = g 0 := by
  simpa [pow_two] using a.eq y y

theorem Stationary.nonneg (a : Stationary P Z g) : 0 ≤ g 0 :=
  (a.diagonal 0) ▸ (integral_nonneg fun ω => sq_nonneg ‖Z 0 ω‖)

theorem Stationary.moment (a : Stationary P Z g) (y) :
    BJ2026.moment P 2 (Z y) = ENNReal.ofReal (g 0) := by
  rw [← a.diagonal y,← power2_eq_integral (a.sq y)]
  rfl

theorem Spectrum.mass [IsFiniteMeasure τ] (a : Spectrum g τ) : τ.real univ = g 0 := by
  apply Complex.ofReal_injective
  simpa [phase] using a 0

def modField (Z : Space d → Ω → ℝ) (ξ y : Space d) (ω : Ω) := phase y ξ * (Z y ω : ℂ)

def modPhase (ξ y ζ : Space d) := phase y (ξ + ζ)

theorem Stationary.mod (a : Stationary P Z g) (ξ) : SecondBound P (modField Z ξ) (g 0) := by
  have hm : Measurable (Function.uncurry (modField Z ξ)) :=
    (phase_continuous.measurable.comp (measurable_fst.prodMk measurable_const)).mul
      (Complex.continuous_ofReal.measurable.comp a.meas)
  refine ⟨hm,fun y => ?_,fun y => ?_⟩
  · simpa [modField] using
      (memLp_two_iff_integrable_sq_norm (a.sq y).aestronglyMeasurable).mp (a.sq y)
  · simpa [modField] using (a.diagonal y).le

theorem modPhase_bound (τ : Measure (Space d)) [IsFiniteMeasure τ] (ξ : Space d) :
    SecondBound τ (modPhase ξ) (τ.real univ) := by
  refine ⟨?_,fun y => ?_,fun y => ?_⟩
  · have hm : Measurable (fun p : Space d × Space d => (p.1, ξ + p.2)) := by fun_prop
    have hx := (phase_continuous (d := d)).measurable.comp hm
    rw [show Function.uncurry (modPhase ξ) = fun p : Space d × Space d =>
      phase p.1 (ξ + p.2) from funext fun _ => rfl]
    simpa only [Function.comp_def] using hx
  · simp [modPhase]
  · simp [modPhase]

theorem phase_sub (x y ξ : Space d) :
    phase (x-y) ξ = phase x ξ * conj (phase y ξ) := by
  rw [sub_eq_add_neg,phase_add,phase_neg]

theorem Stationary.gram (a : Stationary P Z g) (b : Spectrum g τ) (ξ y z : Space d) :
    (∫ ω, modField Z ξ y ω * conj (modField Z ξ z ω) ∂P) =
      ∫ ζ, modPhase ξ y ζ * conj (modPhase ξ z ζ) ∂τ := by
  simp only [modPhase,← phase_sub]
  simp only [phase_add',integral_const_mul,b (y-z)]
  rw [← a.eq,← integral_complex_ofReal,← integral_const_mul,phase_sub]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [modField,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  ring

theorem frequency_energy [SFinite P] (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (a : Stationary P Z g) [IsFiniteMeasure τ] (b : Spectrum g τ) (ξ : Space d) :
    power2 P (fun ω => massFT μ (complexify (fun y => Z y ω)) ξ) =
      power2 τ (fun ζ => massFT μ (fun _ => 1) (ξ+ζ)) := by
  have e := energy_of_gram μ (a.mod ξ) (modPhase_bound τ ξ) (a.gram b ξ)
  simpa only [massFT,complexify,mul_one,modField,modPhase] using e

end BJ2026
