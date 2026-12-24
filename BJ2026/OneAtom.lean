module

public import BJ2026.Moments
public import LevyIntegration.Law.Deterministic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The one-atom contribution to a Poisson integral

Theorem 2.2. The finite-dimensional law in the integration library gives
the exact probability of one point in A with mark in an arbitrary
measurable subset. No conditioning on a null event is needed.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

abbrev Marks (d : ℕ) := ST d × ℝ
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ξ : Noise d P) {A B : Set (Marks d)} {f : Marks d → ℝ}

/-- Raw Poisson integral on a finite-intensity set. -/
def rawOn (A : Set (Marks d)) (f : Marks d → ℝ) (ω : Ω) :=
  ∫ z in A, f z ∂ξ.N ω

def positivePart (A : Set (Marks d)) := A ∩ {z | 0 < z.1.1}

theorem positivePart_meas (hA : MeasurableSet A) : MeasurableSet (positivePart A) :=
  hA.inter (measurableSet_lt measurable_const measurable_fst.fst)

theorem positivePart_intensity (A : Set (Marks d)) :
    positivePart A =ᵐ[ξ.intensity] A := by
  let _ := ξ.sigmaFinite
  have hp : ∀ᵐ z ∂ξ.intensity, 0 < z.1.1 :=
    Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi))
  filter_upwards [hp] with z hz
  simp [positivePart,hz]

theorem positivePart_sample (A : Set (Marks d)) :
    ∀ᵐ ω ∂P, positivePart A =ᵐ[ξ.N ω] A := by
  filter_upwards [ξ.positiveTimes] with ω hω
  have hp : ∀ᵐ z ∂ξ.N ω, 0 < z.1.1 := by rw [ae_iff]; simpa only [not_lt] using hω
  filter_upwards [hp] with z hz
  simp [positivePart,hz]

/-- The event N(A ∩ B) = 1, N(A ∖ B) = 0. -/
theorem oneAtomProbability (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hp : ∀ z ∈ A, 0 < z.1.1) (ha : ξ.intensity A ≠ ∞) :
    P {ω | ξ.N ω (A ∩ B) = 1 ∧ ξ.N ω (A \ B) = 0} =
      ENNReal.ofReal (Real.exp (-(ξ.intensity A).toReal)) * ξ.intensity (A ∩ B) := by
  let _ := ξ.isProbability
  have hb := ne_top_of_le_ne_top ha (measure_mono (inter_subset_left (t := B)))
  have hc := ne_top_of_le_ne_top ha (measure_mono (sdiff_subset (t := B)))
  let D : Fin 2 → Set (Marks d) := ![A ∩ B, A \ B]
  have hd : Disjoint (A ∩ B) (A \ B) :=
    disjoint_left.mpr fun _ hz ht => ht.2 hz.2
  have hh : Pairwise (fun i j => Disjoint (D i) (D j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hij rfl).elim
  have law := ξ.future 0 univ MeasurableSet.univ 2 D
    (Fin.forall_fin_two.mpr ⟨hA.inter hB,hA.diff hB⟩) hh
    (Fin.forall_fin_two.mpr ⟨fun z h => hp z h.1, fun z h => hp z h.1⟩)
    (Fin.forall_fin_two.mpr ⟨hb,hc⟩) ![1,0]
  simp only [Fin.forall_fin_two, Fin.prod_univ_two, D, Matrix.cons_val_zero,
    Matrix.cons_val_one, Nat.cast_one, Nat.cast_zero, univ_inter, measure_univ, one_mul] at law
  have hadd : (ξ.intensity A).toReal =
      (ξ.intensity (A ∩ B)).toReal + (ξ.intensity (A \ B)).toReal := by
    rw [← ENNReal.toReal_add hb hc, measure_inter_add_sdiff _ hB]
  rw [law, hadd, neg_add, Real.exp_add, ENNReal.ofReal_mul (by positivity)]
  unfold intensity at hb ⊢
  simp only [poissonMeasure_singleton, Nat.cast_one, pow_one, pow_zero,
    Nat.factorial_zero, Nat.factorial_one, div_one, mul_one, ENNReal.coe_toNNReal_eq_toReal,
    ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal hb]
  ac_rfl

/-- At unit mass the restriction of the sample measure is a Dirac measure. -/
theorem oneAtomDirac {μ : Measure (Marks d)}
    (hn : ∀ S, μ S < 1 → μ S = 0) (ha : μ A = 1) :
    ∃ z, μ.restrict A = Measure.dirac z := by
  let _ : IsProbabilityMeasure (μ.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ,ha]⟩
  let _ : IsZeroOneMeasure (μ.restrict A) := by
    constructor
    intro S hS
    rcases (show μ.restrict A S ≤ 1 from prob_le_one).lt_or_eq with h | h
    · rw [Measure.restrict_apply hS] at h ⊢
      exact .inl (hn _ h)
    · exact .inr h
  exact IsZeroOneMeasure.exists_eq_dirac

/-- The single-point measure is a submeasure of the law of the raw sum. -/
theorem oneAtomLaw (hA : MeasurableSet A) (ha : ξ.intensity A ≠ ∞)
    (hf : Measurable f) (hy : AEMeasurable (rawOn ξ A f) P) :
    ENNReal.ofReal (Real.exp (-(ξ.intensity A).toReal)) •
      (ξ.intensity.restrict A).map f ≤ P.map (rawOn ξ A f) := by
  apply Measure.le_iff.mpr
  intro E hE
  let B := f ⁻¹' E
  have hB : MeasurableSet B := hf hE
  have h := positivePart_intensity ξ A
  have eq := measure_congr h
  have law := oneAtomProbability ξ (positivePart_meas hA) hB (fun _ hx => hx.2)
    (eq.trans_ne ha)
  rw [eq, measure_congr (h.inter (show B =ᵐ[ξ.intensity] B from .rfl))] at law
  rw [smul_apply, smul_eq_mul, Measure.map_apply hf hE, Measure.restrict_apply hB,
    inter_comm, ← law, Measure.map_apply_of_aemeasurable hy hE]
  apply measure_mono_ae
  filter_upwards [ξ.ae_null_of_lt_one, positivePart_sample ξ A] with ω hn hs
  rintro ⟨h1,h0⟩
  have he : ξ.N ω (positivePart A) = 1 := by
    rw [← measure_inter_add_sdiff _ hB, h1, h0, add_zero]
  obtain ⟨z,hz⟩ := oneAtomDirac hn he
  have hzB : z ∈ B := by
    have e : (ξ.N ω).restrict (positivePart A) B = 1 := by
      rw [Measure.restrict_apply hB, inter_comm, h1]
    rw [hz, Measure.dirac_apply' _ hB] at e
    by_contra h'
    simp [h'] at e
  change (∫ z in A, f z ∂ξ.N ω) ∈ E
  rw [← setIntegral_congr_set hs, hz, integral_dirac]
  exact hzB

end BJ2026
