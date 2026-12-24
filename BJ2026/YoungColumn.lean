module

public import BJ2026.DistributionMoments
public import BJ2026.WeightedLimit

/-!
# The Laplace terms and admissible rates in spatial norm notation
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

variable [IsSFiniteKernel G]

theorem LinearData.column_power (b : LinearData G κ) (hn : ∀ x, 0 ≤ κ x) (p : ℝ) :
    kPower G κ p =ᵐ[dt] columnPower (detProfile G κ) p := by
  apply ae_dt_of_during
  intro T hT
  let t := T.toNNReal
  have et : (t:ℝ) = T := Real.coe_toNNReal _ hT.le
  have hf : totalKernel (stopKernel G t) κ 2 ≠ ∞ := by
    rw [total_stopKernel G t κ zero_lt_two,et,← restrict_Ioo_eq_restrict_Ioc]
    exact b.linear T hT
  have he := kPower_column b.meas hn hf p t
  rw [et,← restrict_Ioo_eq_restrict_Ioc] at he
  filter_upwards [he,during_mem T] with r hr hs
  have hh : r ∈ Ioc 0 (t:ℝ) := et.symm ▸ (show r ∈ Ioc 0 T from ⟨hs.1,hs.2.le⟩)
  simpa only [kPower,profile,columnPower,moment,detProfile,stopKernel,Kernel.piecewise_apply,
    ite_eq_left hh] using hr

theorem LinearData.column_moment (b : LinearData G κ) (hn : ∀ x, 0 ≤ κ x) (p T : ℝ) :
    kernelMoment G κ p T = columnMoment (detProfile G κ) p T :=
  lintegral_congr_ae (ae_mono (during_le _) (b.column_power hn p))

theorem LinearData.column_J (b : LinearData G κ) (hn : ∀ x, 0 ≤ κ x) (hp : 0 < p) :
    kPower G κ p =ᵐ[dt] fun r => columnJ (detProfile G κ) p r ^ (p/2) := by
  simp only [columnJ_power _ hp]
  exact b.column_power hn p

/-- The two occurrences of p/2 are on different sides of the time integral. -/
def columnCost (D : ST d → ℝ) (p β : ℝ) :=
  laplace dt (2*β) (columnJ D 2) ^ (p/2) +
    laplace dt (p*β) (fun r => columnJ D p r ^ (p/2))

theorem LinearData.cost (b : LinearData G κ) (hn : ∀ x, 0 ≤ κ x) (hp : 0 < p) (β : ℝ) :
    youngCost G κ p dt β = columnCost (detProfile G κ) p β := by
  have h2 : kPower G κ 2 =ᵐ[dt] columnJ (detProfile G κ) 2 := by
    simpa using b.column_J hn zero_lt_two
  unfold youngCost columnCost laplace
  congr 1
  · exact congrArg (· ^ (p/2)) (lintegral_congr_ae (EventuallyEq.rfl.mul h2))
  exact lintegral_congr_ae (EventuallyEq.rfl.mul (b.column_J hn hp))

theorem column_admissible (b : LinearData G κ) (hn : ∀ x, 0 ≤ κ x) (hp : 0 < p)
    (ν : Measure ℝ) (L : ℝ≥0) :
    admissibleRates ν G κ L p =
      {β | 0 < β ∧ columnCost (detProfile G κ) p β ≠ ∞ ∧
        (L:ℝ≥0∞)^p * rosConstant ν p * columnCost (detProfile G κ) p β < 1} := by
  simp only [admissibleRates,b.cost hn hp]

/-- Existence at each output point without any growth hypothesis on
the arbitrary extension of Z to negative times. -/
theorem stochastic_weighted_exists (hw : ξ.White) (b : LinearData G κ)
    (hz : ξ.Predictable Z) (hp : 2 ≤ p) (hβ : 0 < β) (hf : weightedNorm P p β Z ≠ ∞) :
    ∃ U, Stochastic ξ G κ Z U := by
  let _ := ξ.isProbability
  have h (a : ST d) : ∃ I, ξ.IsIntegral (lift (lag G a) κ Z) I := by
    have hb : BoundedP P p (WavePLC.strictPast Z a) := by
      intro T _
      refine ⟨_,ENNReal.mul_ne_top hf (expo_fin β T),fun u hu => ?_⟩
      rw [past_section]
      split
      · exact (weightedNorm_bound P p β Z u (show u.1 ∈ Ioo 0 a.1 from ‹_›).1.le).trans
          (mul_le_mul_right (expo_mono hβ.le hu) _)
      · rw [pnorm_zero]
        exact zero_le
    obtain ⟨V,hV⟩ := stochastic_exists hw b (WavePLC.predictable_past hz a) (hb.lower hp)
    rw [← past_lift G κ Z a]
    exact ⟨_,hV a⟩
  choose I hi using h
  exact ⟨fun z => I z.1 z.2,hi⟩

theorem young_column (hw : ξ.White) (b : LinearData G κ)
    (hn : ∀ x, 0 ≤ κ x) (hz : ξ.Predictable Z) (hp : 2 ≤ p)
    (hm : markMoment ξ.ν p ≠ ∞) (hβ : 0 < β)
    (ha : columnCost (detProfile G κ) p β ≠ ∞) (hf : weightedNorm P p β Z ≠ ∞) :
    ∃ U, Stochastic ξ G κ Z U ∧ weightedNorm P p β U ≠ ∞ ∧
      weightedNorm P p β U ^ p ≤
        rosConstant ξ.ν p * columnCost (detProfile G κ) p β * weightedNorm P p β Z ^ p := by
  obtain ⟨U,hu⟩ := stochastic_weighted_exists hw b hz hp hβ hf
  rw [← b.cost hn (zero_lt_two.trans_le hp)] at ha ⊢
  exact ⟨U,hu,stochasticYoung_finite hu hw b hz hp hm hβ ha hf,
    stochasticYoung hu hw b hz hp hβ hf⟩

end BJ2026
