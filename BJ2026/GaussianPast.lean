module

public import BJ2026.GaussianDomain

/-!
# Adaptedness of Gaussian integrals by truncation of elementary fields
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

namespace GaussianWhite
variable (w : GaussianWhite d P)

abbrev PastCell (t : ℝ≥0) :=
  {U : GaussianCell w // U.start ≤ t ∧ ∀ z ∈ U.region, z.1 ≤ (t:ℝ)}

abbrev pastSpace (t : ℝ≥0) :=
  closedSpan (fun V : w.PastCell t => V.val.input)

def before (d : ℕ) (t : ℝ≥0) := {z : ST d | z.1 ≤ (t:ℝ)}

theorem before_meas (d : ℕ) (t : ℝ≥0) : MeasurableSet (before d t) :=
  measurableSet_le measurable_fst measurable_const

theorem past_test {g : WhiteL2 d P}
    (hg : ∀ V : w.PastCell t, ⟪V.val.input,g⟫ = 0) (U : GaussianCell w) :
    (∫ z in (U.region ∩ before d t) ×ˢ U.event, g z ∂(base d).prod P) = 0 := by
  by_cases h : U.start ≤ t
  · let V : GaussianCell w := ⟨U.start,U.event,U.past,U.region ∩ before d t,
      U.meas.inter (before_meas d t),ne_top_of_le_ne_top U.finite (measure_mono inter_subset_left),
      fun z hz => U.future z hz.1⟩
    have he := hg ⟨V,h,fun z hz => hz.2⟩
    rw [GaussianCell.input,L2.inner_indicatorConstLp_one] at he
    exact he
  have he : U.region ∩ before d t = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    exact h (NNReal.coe_le_coe.mp ((U.future z hz.1).le.trans hz.2))
  simp [he]

theorem past_mem (hp : w.clock.Predictable Z) (hi : MemLp Z 2 ((base d).prod P))
    (ht : ∀ z, (t:ℝ) < z.1.1 → Z z = 0) : hi.toLp Z ∈ w.pastSpace t := by
  have he := w.mem_predictable hp hi
  let E := before d t ×ˢ (univ : Set Ω)
  have hE : MeasurableSet E := (before_meas d t).prod MeasurableSet.univ
  refine closedSpan_test fun g hg => ?_
  have hm := (Lp.memLp g).indicator hE.nullMeasurableSet
  have h₀ : ⟪hi.toLp Z,hm.toLp _⟫ = 0 := by
    refine inner_zero_span (fun U => ?_) he
    rw [GaussianCell.input,L2.inner_indicatorConstLp_one,
      integral_congr_ae (ae_restrict_of_ae hm.coeFn_toLp),setIntegral_indicator hE]
    unfold E
    rw [prod_inter_prod,inter_univ]
    exact w.past_test hg U
  rw [L2.inner_def] at h₀ ⊢
  refine (integral_congr_ae ?_).trans h₀
  filter_upwards [hi.coeFn_toLp,hm.coeFn_toLp] with z hz hmz
  rw [hmz,hz]
  by_cases hu : z ∈ E
  · rw [indicator_of_mem hu]
  have hv : (t:ℝ) < z.1.1 := lt_of_not_ge fun h => hu ⟨h,mem_univ _⟩
  rw [ht z hv,inner_zero_left,inner_zero_left]

theorem integral_adapted (hp : w.clock.Predictable Z) (hi : MemLp Z 2 ((base d).prod P))
    (ht : ∀ z, (t:ℝ) < z.1.1 → Z z = 0) :
    AEStronglyMeasurable[w.F t] (w.integral (hi.toLp Z)) P := by
  change w.integral (hi.toLp Z) ∈ lpMeas ℝ ℝ (w.F t) 2 P
  refine span_map w.integral (isClosed_aestronglyMeasurable (w.F.le t)) ?_ (w.past_mem hp hi ht)
  intro V
  rw [w.elementary]
  have hm : Measurable[w.F t] V.val.integral :=
    (w.adapted t _ V.val.meas V.val.finite V.property.2).indicator
      (w.F.mono V.property.1 _ V.val.past)
  exact hm.stronglyMeasurable.aestronglyMeasurable.congr V.val.square.coeFn_toLp.symm

end GaussianWhite

end BJ2026
