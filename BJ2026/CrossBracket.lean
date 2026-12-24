module

public import BJ2026.WeightedAdditivity
public import LevyIntegration.Variance.Bracket
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# The predictable bracket of two white-noise integrals
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {κ f : Space d → ℝ} {h : Space d → ℂ} {Z H J : LevyIntegration.Field d Ω}
  {C : ℝ≥0∞} {s t u v : ℝ≥0} {D E : NoiseSet d} {X Y : ℝ≥0 → Ω → ℝ}
  {A : Set Ω} {B : Set (ST d × Ω)}

omit [MeasurableSpace Ω] in
theorem upTo_add_fields (H J : LevyIntegration.Field d Ω) (t : ℝ≥0) :
    upTo t (H+J) = upTo t H + upTo t J := by
  ext z
  simp only [upTo,Pi.add_apply,indicator]
  split <;> simp

theorem local_square_add (hp : ξ.Predictable H) (hq : ξ.Predictable J)
    (hi : LocallySquareIntegrable H P) (hj : LocallySquareIntegrable J P) :
    LocallySquareIntegrable (H+J) P := by
  let _ := ξ.isProbability
  intro t
  apply (fieldEnergy_ne_top_iff ((hp.add hq).upTo t).measurable).mpr
  rw [upTo_add_fields]
  exact (hi.memLp_two hp t).add (hj.memLp_two hq t)

theorem polar_variation {p q : ℝ≥0 → ℝ} (hp : Monotone p) (hq : Monotone q) :
    LocallyBoundedVariationOn (fun t => (p t - q t) / 2) univ := by
  intro a b ha hb
  refine ne_top_of_le_ne_top (((hp.add hq).monotoneOn univ).locallyBoundedVariationOn a b ha hb) ?_
  apply iSup_le
  rintro ⟨n,v,hv,hs⟩
  refine le_trans ?_ (eVariationOn.sum_le (f := p+q) (n := n) hv hs)
  refine Finset.sum_le_sum fun i _ => ?_
  have hu := hv (Nat.le_succ i)
  simp only [edist_dist,Real.dist_eq,Pi.add_apply]
  apply ENNReal.ofReal_le_ofReal
  exact (abs_le.mpr (by constructor <;> linarith [hp hu,hq hu])).trans (le_abs_self _)

/-- Polarization fixes one predictable version simultaneously at all times. -/
def crossBracket (ξ : Noise d P) (H J : LevyIntegration.Field d Ω) (t : ℝ≥0) (ω : Ω) :=
  (ξ.varianceProcess (H+J) t ω -
    (ξ.varianceProcess H t ω + ξ.varianceProcess J t ω)) / 2

theorem crossBracket_predictable (hp : ξ.Predictable H) (hq : ξ.Predictable J) :
    IsStronglyPredictable ξ.F (crossBracket ξ H J) := by
  have h₁ := hp.varianceProcess_predictable
  have h₂ := hq.varianceProcess_predictable
  have h₃ := (hp.add hq).varianceProcess_predictable
  unfold IsStronglyPredictable at *
  exact ((h₃.sub (h₁.add h₂)).measurable.div_const 2).stronglyMeasurable

theorem crossBracket_paths (hp : ξ.Predictable H) (hq : ξ.Predictable J)
    (hi : LocallySquareIntegrable H P) (hj : LocallySquareIntegrable J P) :
    ∀ᵐ ω ∂P, crossBracket ξ H J 0 ω = 0 ∧ Continuous (fun t => crossBracket ξ H J t ω) ∧
      LocallyBoundedVariationOn (fun t => crossBracket ξ H J t ω) univ := by
  filter_upwards [varianceProcess_paths hp hi,varianceProcess_paths hq hj,
    varianceProcess_paths (hp.add hq) (local_square_add hp hq hi hj)] with ω h₁ h₂ h₃
  refine ⟨?_,(h₃.2.2.sub (h₁.2.2.add h₂.2.2)).div_const 2,
    polar_variation h₃.2.1 (h₁.2.1.add h₂.2.1)⟩
  simp only [crossBracket,h₁.1,h₂.1,h₃.1,add_zero,sub_zero,zero_div]

theorem crossBracket_martingale (hw : ξ.White) (hp : ξ.Predictable H) (hq : ξ.Predictable J)
    (hi : LocallySquareIntegrable H P) (hj : LocallySquareIntegrable J P)
    (hx : ξ.IsIntegralProcess H X) (hy : ξ.IsIntegralProcess J Y) :
    Martingale (fun t ω => X t ω * Y t ω - crossBracket ξ H J t ω) ξ.F P := by
  have hxy : ξ.IsIntegralProcess (H+J) (X+Y) := by
    intro t
    rw [upTo_add_fields]
    exact (hx t).add (hy t) (hp.upTo t) (hq.upTo t)
  have h := hw.square_martingale (hp.add hq) (local_square_add hp hq hi hj) hxy
  have m := (h.sub ((hw.square_martingale hp hi hx).add
    (hw.square_martingale hq hj hy))).smul (1/2)
  convert m using 1
  ext t ω
  simp only [crossBracket,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end BJ2026
