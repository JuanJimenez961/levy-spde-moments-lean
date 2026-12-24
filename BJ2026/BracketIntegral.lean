module

public import BJ2026.CrossBracket

/-!
# Pathwise integral representation of the predictable bracket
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

theorem sample_mem_two (hp : ξ.Predictable H) (hi : LocallySquareIntegrable H P) :
    ∀ᵐ ω ∂P, ∀ t, MemLp (fun y => upTo t H (y,ω)) 2 (base d) := by
  let _ := ξ.isProbability
  filter_upwards [ae_all_iff.mpr fun n : ℕ =>
    (hi.memLp_two hp n).integrable_sq.prod_left_ae] with ω hω
  intro t
  obtain ⟨n,hn⟩ := exists_nat_ge t
  have hm : Measurable (fun y => upTo t H (y,ω)) :=
    (hp.upTo t).measurable.comp measurable_prodMk_right
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
  refine (hω n).mono' (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle : (t:ℝ) ≤ ((n:ℝ≥0):ℝ) := hn
  simp only [upTo,indicator,mem_ofPred_eq]
  split_ifs <;> first | exact le_rfl | (norm_num; positivity) | grind

theorem polarized_sq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F G : α → ℝ} (hf : MemLp F 2 μ) (hg : MemLp G 2 μ) :
    (∫ a, (F a + G a)^2 ∂μ) =
      (∫ a, F a ^ 2 ∂μ) + (∫ a, G a ^ 2 ∂μ) + 2 * ∫ a, F a * G a ∂μ := by
  have hfg : Integrable (fun x => F x * G x) μ := hf.integrable_mul hg
  have hs : Integrable (fun x => F x ^ 2 + G x ^ 2) μ := hf.integrable_sq.add hg.integrable_sq
  rw [← integral_const_mul,← integral_add hf.integrable_sq hg.integrable_sq,
    ← integral_add hs (hfg.const_mul (2:ℝ))]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  ring

omit [MeasurableSpace Ω] in
theorem time_pair_integral (H J : LevyIntegration.Field d Ω) (t : ℝ≥0) (ω : Ω)
    (hi : Integrable (fun y => upTo t H (y,ω) * upTo t J (y,ω)) (base d)) :
    (∫ y, upTo t H (y,ω) * upTo t J (y,ω) ∂base d) =
      ∫ a in Ioc 0 (t:ℝ), ∫ w, H ((a,w),ω) * J ((a,w),ω) := by
  rw [base] at hi ⊢
  rw [integral_prod _ hi]
  have he (a : ℝ) :
      (∫ w, upTo t H ((a,w),ω) * upTo t J ((a,w),ω)) =
        (Ioc 0 (t:ℝ)).indicator (fun u => ∫ w, H ((u,w),ω) * J ((u,w),ω)) a := by
    by_cases ha : a ∈ Ioc 0 (t:ℝ)
    · simp only [upTo,indicator,mem_ofPred_eq,mem_Ioc] at ha ⊢
      simp [ha]
    · simp only [upTo,indicator,mem_ofPred_eq,mem_Ioc] at ha ⊢
      simp [ha]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self]

theorem crossBracket_integral (hp : ξ.Predictable H) (hq : ξ.Predictable J)
    (hi : LocallySquareIntegrable H P) (hj : LocallySquareIntegrable J P) :
    ∀ᵐ ω ∂P, ∀ t, crossBracket ξ H J t ω =
      ξ.variance.toReal * ∫ a in Ioc 0 (t:ℝ), ∫ w, H ((a,w),ω) * J ((a,w),ω) := by
  filter_upwards [sample_mem_two hp hi,sample_mem_two hq hj] with ω h₁ h₂
  intro t
  have hm := polarized_sq_integral (h₁ t) (h₂ t)
  rw [crossBracket,varianceProcess,varianceProcess,varianceProcess,
    upTo_add_fields,← time_pair_integral H J t ω ((h₁ t).integrable_mul (h₂ t))]
  simp only [Pi.add_apply]
  rw [hm]
  ring

end BJ2026
