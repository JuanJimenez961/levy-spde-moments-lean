module

public import BJ2026.PicardDifferences
public import LevyIntegration.Algebra.Linear

/-!
# The first Picard difference with arbitrary real free data
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {Z Y U : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)}
    {p q t T β η : ℝ} {C : ℝ≥0∞} {a : ST d}

variable {ν : Measure ℝ} {μ μ' : Measure ℝ} {α : ℝ}

variable {e : Equation} {V : LevyIntegration.Field d Ω} {L : ℝ≥0} {f : ℝ → ℝ} {D : ℝ≥0∞}


variable {M H : ℝ → ℝ≥0∞} {X : ℕ → LevyIntegration.Field d Ω} {K : ℝ≥0∞}

omit [MeasurableSpace Ω] in
theorem lift_const (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) (c : ℝ) :
    lift G κ (fun _ : ST d × Ω => c) = c • lift G κ (fun _ => 1) := by
  funext z
  simp only [lift,liftIntegrand,one_mul,Pi.smul_apply,smul_eq_mul,integral_const_mul]

variable [IsSFiniteKernel G]

theorem drift_constant [IsProbabilityMeasure P] (b : KernelData G κ) (c : ℝ) (a : ST d) :
    pt (drift G (fun _ : ST d × Ω => c)) a =ᵐ[P]
      fun _ => c * (driftMass G a.1).toReal := by
  have hz : BoundedP P 2 (fun _ : ST d × Ω => c) :=
    fun _ _ => ⟨‖c‖ₑ,eNorm_ne_top,fun _ _ => (pnorm_const zero_lt_two c).le⟩
  have hf := ae_lt_top (mass_meas G) (b.drift a.1)
  filter_upwards [drift_eq b measurable_const hz a] with ω he
  rw [he,driftMass,← integral_toReal (mass_meas G).aemeasurable hf,
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun r => by
    simp only [integral_const,Measure.real,smul_eq_mul,mass,mul_comm])

theorem Picard.first (h : Picard ξ G κ e X) (b : KernelData G κ) (hv : Additive ξ G κ V)
    (a : ST d) :
    pt (increments X 0) a =ᵐ[P] fun ω =>
      e.σ e.η * pt V a ω + e.b e.η * (driftMass G a.1).toReal := by
  let _ := ξ.isProbability
  have hs := h.step 0
  rw [h.start] at hs
  obtain ⟨U,hu,he⟩ := hs
  have hi := hu a
  change ξ.IsIntegral (lift (lag G a) κ (fun _ => e.σ e.η)) (pt U a) at hi
  rw [lift_const] at hi
  have hV := (hv a).smul (lift_predictable _ b.meas (predictable_constant _ _)) (e.σ e.η)
  have heq := tendstoInMeasure_ae_unique hi.2 hV.2
  rw [increments,h.start]
  have hd := drift_constant (P := P) b (e.b e.η) a
  filter_upwards [he a,heq,hd] with ω h1 h2 h3
  change pt (X 1) a ω - e.η = _
  change pt (X 1) a ω = e.η + pt U a ω + pt (drift G (fun _ => e.b e.η)) a ω at h1
  change pt U a ω = e.σ e.η * pt V a ω at h2
  rw [h1,h2,h3]
  ring

end BJ2026
