module

public import BJ2026.GaussianPast

/-!
# The Walsh integral, its L² isometry and its predictable versions
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace Topology
variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {s t : ℝ≥0} {A C : Set Ω} {B D : Set (ST d)} {X : Ω → ℝ}

variable {w : GaussianWhite d P} {Z Y : LevyIntegration.Field d Ω}
  {G : Kernel ℝ (Space d)} {κ : Space d → ℝ} {a : ST d} {T θ η : ℝ}

theorem pnorm_L2 {A : Type*} [MeasurableSpace A] {μ : Measure A} (X : Lp ℝ 2 μ) :
    pnorm μ 2 X = ‖X‖ₑ := by simp only [pnorm,ENNReal.ofReal_ofNat,Lp.eNorm_def]

namespace GaussianWhite
variable (w : GaussianWhite d P)

/-- As for the Bochner integral, values outside the domain are given a default.
All uses of the isometry include predictability and membership in L². -/
def walsh (Z : LevyIntegration.Field d Ω) : Lp ℝ 2 P := by
  classical
  exact if h : MemLp Z 2 ((base d).prod P) then w.integral (h.toLp Z) else 0

theorem walsh_eq (hi : MemLp Z 2 ((base d).prod P)) :
    w.walsh Z = w.integral (hi.toLp Z) := by
  rw [walsh,dite_eq_left hi]

theorem walsh_zero : w.walsh 0 = 0 := by
  rw [w.walsh_eq MemLp.zero,MemLp.toLp_zero,map_zero]

theorem walsh_adapted (hp : w.clock.Predictable Z) (hi : MemLp Z 2 ((base d).prod P))
    (ht : ∀ z, (t:ℝ) < z.1.1 → Z z = 0) : Measurable[w.F t] (w.walsh Z) := by
  let _ := w.complete
  rw [w.walsh_eq hi]
  have hm := w.integral_adapted hp hi ht
  intro S hS
  exact Filtration.IsComplete.measurableSet_of_ae_eq (μ := P)
    (hm.stronglyMeasurable_mk.measurable hS) (hm.ae_eq_mk.preimage S)

theorem walsh_mean (hi : MemLp Z 2 ((base d).prod P)) : ∫ ω, w.walsh Z ω ∂P = 0 := by
  rw [w.walsh_eq hi,w.integral_centered]

theorem walsh_inner (hp : w.clock.Predictable Z) (hi : MemLp Z 2 ((base d).prod P))
    (hq : w.clock.Predictable Y) (hj : MemLp Y 2 ((base d).prod P)) :
    (∫ ω, w.walsh Z ω * w.walsh Y ω ∂P) = ∫ z, Z z * Y z ∂(base d).prod P := by
  rw [w.walsh_eq hi,w.walsh_eq hj,← inner_toLp hi hj,
    ← w.polarized (w.mem_predictable hp hi) (w.mem_predictable hq hj),L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun _ => by simp [mul_comm])

theorem walsh_norm (hp : w.clock.Predictable Z) (hi : MemLp Z 2 ((base d).prod P)) :
    pnorm P 2 (w.walsh Z) = pnorm ((base d).prod P) 2 Z := by
  rw [w.walsh_eq hi,← pnorm_congr 2 hi.coeFn_toLp,pnorm_L2,pnorm_L2,← ofReal_norm,
    ← ofReal_norm,integral,w.isometry.realize_norm (w.mem_predictable hp hi),Real.sqrt_one,one_mul]

theorem walsh_sub (hi : MemLp Z 2 ((base d).prod P)) (hj : MemLp Y 2 ((base d).prod P)) :
    w.walsh (Z-Y) = w.walsh Z - w.walsh Y := by
  rw [w.walsh_eq (hi.sub hj),w.walsh_eq hi,w.walsh_eq hj,MemLp.toLp_sub,map_sub]

theorem walsh_diff (hp : w.clock.Predictable Z) (hi : MemLp Z 2 ((base d).prod P))
    (hq : w.clock.Predictable Y) (hj : MemLp Y 2 ((base d).prod P)) :
    pnorm P 2 (⇑(w.walsh Z) - ⇑(w.walsh Y)) = pnorm ((base d).prod P) 2 (Z-Y) := by
  rw [← pnorm_congr 2 (Lp.coeFn_sub _ _),← w.walsh_sub hi hj,w.walsh_norm (hp.sub hq) (hi.sub hj)]

end GaussianWhite

end BJ2026
