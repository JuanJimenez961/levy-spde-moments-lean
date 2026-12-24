module

public import BJ2026.MeasureProcess
public import BJ2026.CausalLimit
public import BJ2026.IntegralMoments

/-!
# Measurability of the exact spatial supremum in Theorems 3.3 and 3.4
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open TopologicalSpace
open scoped Topology RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {κ f : Space d → ℝ} {h : Space d → ℂ} {Z H J : LevyIntegration.Field d Ω}
  {C : ℝ≥0∞} {s t u v : ℝ≥0} {D E : NoiseSet d} {X Y : ℝ≥0 → Ω → ℝ}
  {A : Set Ω} {B : Set (ST d × Ω)}

variable {S σ : Kernel ℝ (Space d)} {g : ℝ → Space d → ℝ} {Φ : ST d → ℝ}
  {μ τ : Measure (Space d)} {Y₀ : Space d → Ω → ℝ} {g₀ : Space d → ℝ}
variable {p q : ℝ} {M : ℝ → ℝ≥0∞} {I : Ω → ℝ}

theorem Stationary.tendstoInMeasure [IsFiniteMeasure P] (a : Stationary P Y₀ g₀)
    {x : ℕ → Space d} {y : Space d} (hx : Tendsto x atTop (𝓝 y)) :
    TendstoInMeasure P (fun n => Y₀ (x n)) atTop (Y₀ y) := by
  have hv : Tendsto (fun n => x n - y) atTop (𝓝 0) := by
    simpa using hx.sub_const y
  have hm : Tendsto (fun n => BJ2026.moment P 2 (Y₀ (x n) - Y₀ y)) atTop (𝓝 0) := by
    have hg := a.at_zero.tendsto.comp hv
    have hi := ENNReal.tendsto_ofReal (((tendsto_const_nhds (x := g₀ 0)).sub hg).const_mul 2)
    simp only [sub_self,mul_zero,ENNReal.ofReal_zero] at hi
    refine hi.congr (fun n => ?_)
    simpa only [Function.comp_apply,add_sub_cancel] using (a.increment (x n-y) y).symm
  have hy (z) : Measurable (Y₀ z) := a.meas.comp measurable_prodMk_left
  exact tendstoInMeasure_of_tendsto_eLpNorm (ENNReal.ofReal_ne_zero_iff.mpr zero_lt_two)
    (pnorm_zero_limit zero_lt_two (fun n => (hy _).sub (hy _)) hm)

/-- Mean square continuity and Fatou's lemma allow the supremum to be
computed on one fixed countable dense set, even for an infinite p-moment. -/
theorem Stationary.iSup_pnorm [IsFiniteMeasure P] (a : Stationary P Y₀ g₀) (hp : 0 < p) :
    (⨆ y, pnorm P p (Y₀ y)) = ⨆ n, pnorm P p (Y₀ (denseSeq _ n)) := by
  refine le_antisymm (iSup_le fun y => ?_) (iSup_le fun n => le_iSup (fun y => pnorm P p (Y₀ y)) (denseSeq _ n))
  obtain ⟨x,hx,hy⟩ := mem_closure_iff_seq_limit.mp (denseRange_denseSeq (Space d) y)
  have hm (z) := (a.sq z).aestronglyMeasurable.aemeasurable
  apply (pnorm_le hp (hm y)).mpr
  apply moment_fatou (fun n => hm (x n)) (a.tendstoInMeasure hy)
  intro n
  apply (pnorm_le hp (hm _)).mp
  obtain ⟨j,he⟩ := hx n
  rw [← he]
  exact le_iSup (fun j => pnorm P p (Y₀ (denseSeq _ j))) j

def spatialSup (P : Measure Ω) (p : ℝ) (Z : LevyIntegration.Field d Ω) (s : ℝ) :=
  ⨆ y, pnorm P p (timeSlice Z s y)

/-- This gives a Borel version on the time line, including if Hypothesis A
only holds outside a null set. -/
theorem HypothesisA.spatialSup [IsFiniteMeasure P] (a : HypothesisA P Z g)
    (hz : Measurable Z) (hp : 0 < p) : AEMeasurable (BJ2026.spatialSup P p Z) dt := by
  have hm (x : Space d) : Measurable (fun s => pnorm P p (timeSlice Z s x)) := by
    have he (s) := pnorm_eq hp (P := P) (pt_meas hz (s,x)).aemeasurable
    change Measurable (fun s => pnorm P p (pt Z (s,x)))
    simp_rw [he]
    exact (((hz.comp ((measurable_fst.prodMk measurable_const).prodMk
      measurable_snd)).eNorm.pow_const p).lintegral_prod_right').pow_const _
  exact (Measurable.iSup (fun n => hm (denseSeq _ n))).aemeasurable.congr
    (a.mono fun _ ha => (ha.iSup_pnorm hp).symm)

theorem spatialSup_envelope (hz : Measurable Z) (hp : 0 < p)
    (hM : M =ᵐ[dt] spatialSup P p Z) : Envelope P p Z M := by
  filter_upwards [hM] with s h
  intro y
  apply (pnorm_le hp (pt_meas hz (s,y)).aemeasurable).mp
  rw [h]
  exact le_iSup (fun y => pnorm P p (timeSlice Z s y)) y

end BJ2026
