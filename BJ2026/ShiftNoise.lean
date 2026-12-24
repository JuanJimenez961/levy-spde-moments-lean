module

public import BJ2026.ShiftIntegral

/-!
# Lemma 5.2. Finite-dimensional laws of the colored noise
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {Z Y U : LevyIntegration.Field d Ω} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)}
    {e : Equation} {a : ST d} {v : Space d} {I J : Ω → ℝ}


/-- Bounded Borel spatial tests. -/
structure NoiseSet (d : ℕ) where
  region : Set (Space d)
  meas : MeasurableSet region
  bound : Bornology.IsBounded region

namespace NoiseSet
variable (D : NoiseSet d)

def plus (v : Space d) : NoiseSet d where
  region := (fun x => x-v) ⁻¹' D.region
  meas := D.meas.preimage (measurable_id.sub measurable_const)
  bound := by
    refine ((D.bound.isCompact_closure.image (continuous_id.add
      (continuous_const (y := v)))).isBounded).subset (fun x hx => ?_)
    exact ⟨x-v,subset_closure hx,sub_add_cancel _ _⟩

theorem plus_eq (v : Space d) : (D.plus v).region = (fun y => y+v) '' D.region := by
  ext x
  exact ⟨fun h => ⟨x-v,h,sub_add_cancel _ _⟩,by
    rintro ⟨y,hy,rfl⟩; simpa [plus]⟩

def test (κ : Space d → ℝ) (w : Space d) := ∫ y in D.region, κ (w-y)

theorem test_eq (κ : Space d → ℝ) :
    D.test κ = spatial κ (D.region.indicator (fun _ => 1)) := by
  ext w
  rw [test,← integral_indicator D.meas]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ D.region <;> simp [hx]

theorem test_meas (hk : Measurable κ) : Measurable (D.test κ) :=
  (hk.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem test_mem (hk : Measurable κ) (hs : SpatialFinite κ) : MemLp (D.test κ) 2 volume := by
  refine (moment_two_iff (D.test_meas hk).aemeasurable).mp
    (ne_top_of_le_ne_top (hs _ D.meas D.bound) ?_)
  exact lintegral_mono fun w =>
    ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) (by norm_num : (0:ℝ) ≤ 2)

theorem test_plus (κ : Space d → ℝ) (v w : Space d) :
    (D.plus v).test κ w = D.test κ (w-v) := by
  rw [test,test,← integral_indicator (D.plus v).meas,← integral_indicator D.meas,
    ← integral_add_right_eq_self _ v]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ D.region <;> simp [plus,hy,sub_add_eq_sub_sub,sub_right_comm]

end NoiseSet

abbrev ColoredFamily (d : ℕ) (Ω : Type*) := NoiseSet d → ℝ≥0 → Ω → ℝ

def IsColored (ξ : Noise d P) (κ : Space d → ℝ) (X : ColoredFamily d Ω) :=
  ∀ D, ξ.IsIntegralProcess (testField (D.test κ)) (X D)

theorem colored_exists (hw : ξ.White) (hk : Measurable κ) (hs : SpatialFinite κ) :
    ∃ X, IsColored ξ κ X := by
  choose X hX using fun D : NoiseSet d => hw.test_process_exists (D.test_meas hk) (D.test_mem hk hs)
  exact ⟨X,hX⟩

variable {X : ColoredFamily d Ω}

theorem IsColored.pair (h : IsColored ξ κ X) (hk : Measurable κ)
    (v : Space d) (D : NoiseSet d) (t : ℝ≥0) :
    ShiftPair ξ v (X D t) (X (D.plus v) t) := by
  let F : Functional d := Noise.upTo t (testField (D.test κ))
  have hf : Measurable F := ((D.test_meas hk).comp measurable_fst.snd).indicator
    ((measurableSet_lt measurable_const measurable_fst.fst).inter
      (measurableSet_le measurable_fst.fst measurable_const))
  apply integral_pair hf (h D t)
  have he : shiftField (-v) (evaluate (translated ξ v) F) =
      Noise.upTo t (testField ((D.plus v).test κ) : LevyIntegration.Field d Ω) := by
    funext z
    simp [shiftField,evaluate,F,Noise.upTo,testField,move,D.test_plus,sub_eq_add_neg,indicator]
  rw [he]
  exact h _ _

/-- Equality of all finite-dimensional laws, including repeated times and sets. -/
theorem shiftNoiseLaw (h : IsColored ξ κ X) (hk : Measurable κ) (v : Space d)
    {n : ℕ} (D : Fin n → NoiseSet d) (t : Fin n → ℝ≥0) :
    IdentDistrib (fun ω i => X (D i) (t i) ω)
      (fun ω i => X ((D i).plus v) (t i) ω) P P :=
  ShiftPair.joint fun i => h.pair hk v (D i) (t i)

end BJ2026
