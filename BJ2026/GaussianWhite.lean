module

public import BJ2026.AndersonRate
public import BJ2026.Density
public import BJ2026.Gram
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-!
# A Gaussian white random measure on positive space-time
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace Topology
variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {s t : ℝ≥0} {A C : Set Ω} {B D : Set (ST d)} {X : Ω → ℝ}

/-- A centered Gaussian white random measure. Only its values on sets of finite
base measure are used. Independence is stated for the two future increments
needed in the polarized isometry and an arbitrary real past observation. -/
structure GaussianWhite (d : ℕ) {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) where
  probability : IsProbabilityMeasure P
  F : Filtration ℝ≥0 mΩ
  complete : F.IsComplete P
  rightContinuous : F.IsRightContinuous
  W : Set (ST d) → Ω → ℝ
  gaussian : IsGaussianProcess W P
  square : ∀ B, MeasurableSet B → base d B ≠ ∞ → MemLp (W B) 2 P
  centered : ∀ B, MeasurableSet B → base d B ≠ ∞ → ∫ ω, W B ω ∂P = 0
  covariance : ∀ B D, MeasurableSet B → MeasurableSet D → base d B ≠ ∞ → base d D ≠ ∞ →
    (∫ ω, W B ω * W D ω ∂P) = (base d).real (B ∩ D)
  additive : ∀ B D, MeasurableSet B → MeasurableSet D → base d B ≠ ∞ → base d D ≠ ∞ →
    Disjoint B D → W (B ∪ D) =ᵐ[P] W B + W D
  adapted : ∀ (t : ℝ≥0) B, MeasurableSet B → base d B ≠ ∞ →
    (∀ z ∈ B, z.1 ≤ (t:ℝ)) → Measurable[F t] (W B)
  future : ∀ (t : ℝ≥0) B D, MeasurableSet B → MeasurableSet D → base d B ≠ ∞ → base d D ≠ ∞ →
    (∀ z ∈ B, (t:ℝ) < z.1) → (∀ z ∈ D, (t:ℝ) < z.1) →
    ∀ X : Ω → ℝ, Measurable[F t] X → IndepFun X (fun ω => (W B ω,W D ω)) P

namespace GaussianWhite
variable (w : GaussianWhite d P)

/-- Use the existing predictability API with the given filtration. The
auxiliary counting measure is identically zero and is never integrated. -/
def clock : Noise d P where
  isProbability := w.probability
  ν := 0
  b := 0
  sigmaFinite := inferInstance
  noZero := by simp
  levy := by simp [jumpMoment]
  F := w.F
  complete := w.complete
  rightContinuous := w.rightContinuous
  N := fun _ => 0
  measurable := measurable_const
  positiveTimes := by simp
  adapted := by intros; exact measurable_const
  future := by
    intro s A hA n B _ _ _ _ k
    by_cases h : ∀ i, k i = 0
    · simp [h,poissonMeasure_singleton]
    obtain ⟨i,hi⟩ := not_forall.mp h
    have he : {ω : Ω | ∀ j, (0 : Measure (ST d × ℝ)) (B j) = (k j : ℝ≥0∞)} = ∅ := by
      ext ω
      exact iff_of_false (fun e => hi (by simpa using (e i).symm)) (notMem_empty ω)
    rw [he,inter_empty,measure_empty,Finset.prod_eq_zero (Finset.mem_univ i),mul_zero]
    simp [poissonMeasure_singleton,zero_pow hi]

theorem future_mean (hb : MeasurableSet B) (hB : base d B ≠ ∞)
    (ht : ∀ z ∈ B, (t:ℝ) < z.1) (hx : Measurable[w.F t] X) :
    (∫ ω, X ω * w.W B ω ∂P) = 0 := by
  have hi : IndepFun X (w.W B) P :=
    (w.future t B B hb hb hB hB ht ht X hx).comp measurable_id measurable_fst
  have h := hi.integral_mul_eq_mul_integral
    (hx.mono (w.F.le _) le_rfl).aestronglyMeasurable (w.square B hb hB).aestronglyMeasurable
  rw [w.centered B hb hB,mul_zero] at h
  exact h

theorem future_pair (hb : MeasurableSet B) (hd : MeasurableSet D)
    (hB : base d B ≠ ∞) (hD : base d D ≠ ∞)
    (ht : ∀ z ∈ B, (t:ℝ) < z.1) (ht' : ∀ z ∈ D, (t:ℝ) < z.1)
    (ha : MeasurableSet[w.F t] A) :
    (∫ ω in A, w.W B ω * w.W D ω ∂P) = P.real A * (base d).real (B ∩ D) := by
  let Y := A.indicator (fun _ => (1:ℝ))
  have hm : Measurable[w.F t] Y := measurable_const.indicator ha
  have hi : IndepFun Y (w.W B * w.W D) P :=
    (w.future t B D hb hd hB hD ht ht' Y hm).comp measurable_id
      (measurable_fst.mul measurable_snd)
  have h := hi.integral_mul_eq_mul_integral
    (hm.mono (w.F.le _) le_rfl).aestronglyMeasurable
    ((w.square B hb hB).aestronglyMeasurable.mul (w.square D hd hD).aestronglyMeasurable)
  have h' : Y * (w.W B * w.W D) = A.indicator (w.W B * w.W D) := by
    ext ω
    by_cases hω : ω ∈ A <;> simp [Y,hω]
  rw [h',integral_indicator (w.F.le _ _ ha),show (∫ ω, Y ω ∂P) = P.real A by
    unfold Y
    rw [integral_indicator (w.F.le _ _ ha),setIntegral_const,smul_eq_mul,
      mul_one]] at h
  simpa only [Pi.mul_apply,w.covariance B D hb hd hB hD] using h

end GaussianWhite

theorem GaussianWhite.cross (w : GaussianWhite d P) (hb : MeasurableSet B) (hd : MeasurableSet D)
    (hB : base d B ≠ ∞) (hD : base d D ≠ ∞)
    (ht : ∀ z ∈ D, (t:ℝ) < z.1) (ha : MeasurableSet[w.F t] A) :
    (∫ ω in A, w.W B ω * w.W D ω ∂P) = P.real A * (base d).real (B ∩ D) := by
  let E := B ∩ {z : ST d | z.1 ≤ (t:ℝ)}
  let H := B ∩ {z : ST d | (t:ℝ) < z.1}
  have he : MeasurableSet E := hb.inter (measurableSet_le measurable_fst measurable_const)
  have hh : MeasurableSet H := hb.inter (measurableSet_lt measurable_const measurable_fst)
  have hE : base d E ≠ ∞ := ne_top_of_le_ne_top hB (measure_mono inter_subset_left)
  have hH : base d H ≠ ∞ := ne_top_of_le_ne_top hB (measure_mono inter_subset_left)
  have hu : E ∪ H = B := by
    ext z
    simp only [E,H,mem_inter_iff,mem_union,mem_ofPred_eq,← and_or_left,le_or_gt,and_true]
  have hu' : H ∩ D = B ∩ D := by
    ext z
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,ht z h.2⟩,h.2⟩⟩
  have hp : Disjoint E H := disjoint_left.mpr (fun z h h' =>
    not_lt_of_ge (show z.1 ≤ (t:ℝ) from h.2) h'.2)
  have h₀ := w.future_mean hd hD ht ((w.adapted t E he hE (fun _ h => h.2)).indicator ha)
  have hi : (∫ ω in A, w.W E ω * w.W D ω ∂P) = 0 := by
    rw [← integral_indicator (w.F.le _ _ ha)]
    exact (integral_congr_ae (ae_of_all _ fun ω => by
      by_cases h : ω ∈ A <;> simp [h])).trans h₀
  have hg := w.future_pair hh hd hH hD (fun _ h => h.2) ht ha
  rw [hu'] at hg
  have hsum := w.additive E H he hh hE hH hp
  rw [hu] at hsum
  calc
    _ = ∫ ω in A, w.W E ω * w.W D ω + w.W H ω * w.W D ω ∂P := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hsum] with ω hω
      rw [hω,Pi.add_apply,add_mul]
    _ = _ := by
      rw [integral_add (f := fun ω => w.W E ω * w.W D ω)
        (g := fun ω => w.W H ω * w.W D ω) ((w.square E he hE).integrable_mul (w.square D hd hD)).integrableOn
        ((w.square H hh hH).integrable_mul (w.square D hd hD)).integrableOn,hi,zero_add,hg]

end BJ2026
