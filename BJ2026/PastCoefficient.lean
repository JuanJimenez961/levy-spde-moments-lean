module

public import BJ2026.RandomBlock
public import BJ2026.TestStationary

/-!
# Pulling a coefficient measurable in the past out of a white integral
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

variable {I J₀ B₀ : Ω → ℝ} {c : ℝ}

theorem past_product (hh : ξ.Predictable H) (hs : ∀ z, z.1.1 ≤ (s:ℝ) → H z = 0)
    (hb : Measurable[ξ.F s] B₀) : ξ.Predictable (fun z => B₀ z.2 * H z) := by
  let R : LevyIntegration.Field d Ω := fun z => if (s:ℝ) < z.1.1 then B₀ z.2 else 0
  have hr : ξ.Predictable R := by
    constructor
    · exact Measurable.ite (measurableSet_lt measurable_const measurable_fst.fst)
        ((hb.mono (ξ.F.le _) le_rfl).comp measurable_snd) measurable_const
    · exact (predictable_after hb).comp measurable_fst
  have he : (fun z => B₀ z.2 * H z) = R * H := by
    ext1 z
    simp only [Pi.mul_apply,R]
    split
    · rfl
    · next h => rw [hs z (le_of_not_gt h),mul_zero,mul_zero]
  rw [he]
  exact predictable_product hr hh

theorem past_simple (hh : ξ.Predictable H) (hi : ξ.IsIntegral H I)
    (hb : Measurable B₀) (v : SimpleFunc ℝ ℝ)
    (hj : ξ.IsIntegral (fun z => v (B₀ z.2) * H z) J₀) :
    J₀ =ᵐ[P] fun ω => v (B₀ ω) * I ω := by
  have h : ∀ᵐ ω ∂P, ∀ a ∈ Set.range v, v (B₀ ω) = a → J₀ ω = a * I ω := by
    refine v.finite_range.eventually_all.mpr (fun a _ => ?_)
    have hm : MeasurableSet {ω | v (B₀ ω) = a} :=
      (v.measurable.comp hb) (measurableSet_singleton a)
    refine (ae_restrict_iff' hm).mp (hj.locality (hi.smul hh a) hm ?_)
    intro ω hω y
    change v (B₀ ω) * H (y,ω) = a * H (y,ω)
    rw [show v (B₀ ω) = a from hω]
  exact h.mono fun ω hω => hω _ (Set.mem_range_self _) rfl

theorem past_pullout (hh : ξ.Predictable H) (hi : ξ.IsIntegral H I)
    (hs : ∀ z, z.1.1 ≤ (s:ℝ) → H z = 0) (hb : Measurable[ξ.F s] B₀)
    (ha : ξ.admissible (fun z => B₀ z.2 * H z)) :
    ξ.IsIntegral (fun z => B₀ z.2 * H z) (fun ω => B₀ ω * I ω) := by
  let _ := ξ.isProbability
  have hp := past_product hh hs hb
  obtain ⟨J,hJ⟩ := integral_exists hp ha
  let v := SimpleFunc.approxOn (id : ℝ → ℝ) measurable_id univ 0 (mem_univ _)
  let F (n : ℕ) (z : ST d × Ω) := v n (B₀ z.2) * H z
  have hv (n : ℕ) (r : ℝ) : |v n r| ≤ |r| + |r| :=
    SimpleFunc.norm_approxOn_zero_le measurable_id (mem_univ _) r n
  have ht (r : ℝ) : Tendsto (fun n => v n r) atTop (𝓝 r) :=
    SimpleFunc.tendsto_approxOn measurable_id (mem_univ (0:ℝ)) (x := r) (by simp)
  have hF (n) : ξ.Predictable (F n) := past_product hh hs ((v n).measurable.comp hb)
  have hf (n z) : |F n z| ≤ 2 * |B₀ z.2 * H z| := by
    unfold F
    rw [abs_mul,abs_mul,← mul_assoc,two_mul]
    exact mul_le_mul_of_nonneg_right (hv _ _) (abs_nonneg _)
  have hA (n) : ξ.admissible (F n) := by
    apply ξ.admissible_mono (admissible_smul hp ha 2)
    intro z
    simpa only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      using hf n z
  choose K hK using fun n => integral_exists (hF n) (hA n)
  have hlim : TendstoInMeasure P K atTop J := by
    refine hJ.tendsto_of_dominated hp (hp.smul 3) (admissible_smul hp ha 3) hF hK ?_
      (fun z => (ht _).mul_const _)
    intro n z
    change |B₀ z.2 * H z - F n z| ≤ |(3:ℝ) * (B₀ z.2 * H z)|
    rw [abs_mul 3,abs_of_pos (by norm_num : (0:ℝ)<3)]
    exact (abs_sub _ _).trans (by linarith [hf n z])
  have hm := hb.mono (ξ.F.le _) le_rfl
  have he (n) := past_simple hh hi hm (v n) (hK n)
  have hl : TendstoInMeasure P K atTop (fun ω => B₀ ω * I ω) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => ((hK n).aemeasurable (hF n)).aestronglyMeasurable)
    filter_upwards [ae_all_iff.mpr he] with ω hω
    exact ((ht (B₀ ω)).mul_const (I ω)).congr (fun n => (hω n).symm)
  exact ⟨ha,hJ.2.congr_right (tendstoInMeasure_ae_unique hlim hl)⟩

theorem bounded_pullout (hh : ξ.Predictable H) (hi : ξ.IsIntegral H I)
    (hs : ∀ z, z.1.1 ≤ (s:ℝ) → H z = 0) (hb : Measurable[ξ.F s] B₀)
    (hc : ∀ ω, |B₀ ω| ≤ c) :
    ξ.IsIntegral (fun z => B₀ z.2 * H z) (fun ω => B₀ ω * I ω) := by
  refine past_pullout hh hi hs hb (ξ.admissible_mono (admissible_smul hh hi.1 c) ?_)
  intro z
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right ((hc _).trans (le_abs_self _)) (abs_nonneg _)

end BJ2026
