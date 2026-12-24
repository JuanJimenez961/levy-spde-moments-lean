module

public import BJ2026.SpatialShift

/-!
# The extension to a singular spatial measure

Almost all shifts avoid a Lebesgue null set. Simultaneous translation of
the field and the dual variable is continuous at zero in L².
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Space d → ℝ} {μ : Measure (Space d)} [SFinite μ] {Z B Y : Space d → Ω → ℝ}
    {g : Space d → ℝ}

theorem sliceDual_meas (hk : Measurable κ) (hz : Measurable (Function.uncurry Z))
    (hm : Measurable (Function.uncurry Y)) : Measurable (sliceDual P κ Z Y) :=
  ((sliceIntegrand_meas hk hz).mul
    (hm.comp measurable_fst)).stronglyMeasurable.integral_prod_left'.measurable

theorem dual_shift (P : Measure Ω) [SFinite P] (κ : Space d → ℝ)
    (Z Y : Space d → Ω → ℝ) (v y : Space d) :
    sliceDual P κ (spaceShift Z v) (spaceShift Y v) y = sliceDual P κ Z Y (y+v) := by
  have he : MeasurableEmbedding (shiftFirst v : Space d × Ω → Space d × Ω) :=
    (MeasurableEquiv.addRight v).measurableEmbedding.prodMap MeasurableEmbedding.id
  rw [sliceDual,sliceDual,← (shiftFirst_preserving volume P v).integral_comp he
    (fun p => Z (y+v) p.2 * κ (p.1-(y+v)) * Y p.1 p.2)]
  simp only [spaceShift,shiftFirst,add_sub_add_right_eq_sub]

theorem dense_ae_shifts (μ : Measure (Space d)) [SFinite μ]
    {f : Space d → ℝ} (hf : Measurable f) (h : ∀ᵐ y ∂volume, f y = 0) :
    Dense {v : Space d | ∀ᵐ y ∂μ, f (y+v) = 0} := by
  apply Measure.dense_of_ae (μ := volume)
  rw [Measure.ae_ae_comm (p := fun v y => f (y+v) = 0)
    (measurableSet_eq_fun (hf.comp (measurable_snd.add measurable_fst)) measurable_const)]
  exact ae_of_all _ fun y => (measurePreserving_add_left volume y).quasiMeasurePreserving.ae h

theorem singular_slice (a : Stationary P Z g) (hk : Measurable κ)
    (hs : slicePower μ κ ≠ ∞) (hm : Measurable (Function.uncurry Y))
    (hy : MemLp (Function.uncurry Y) 2 (volume.prod P))
    (hd : ∀ᵐ y ∂volume, sliceDual P κ Z Y y = 0) :
    (∫ p, sliceLift μ κ Z p * Y p.1 p.2 ∂volume.prod P) = 0 := by
  let D := {v : Space d | ∀ᵐ y ∂μ, sliceDual P κ Z Y (y+v) = 0}
  have hD : Dense D := dense_ae_shifts μ (sliceDual_meas hk a.meas hm) hd
  let _ := mem_closure_iff_nhdsWithin_neBot.mp (hD 0)
  have ht := (a.shift_lift hk hs).inner (𝕜 := ℝ) (shift_first_L2 hm hy)
  have h₀ : ⟪(a.slice hk hs).vec,hy.toLp _⟫ = 0 := by
    apply tendsto_nhds_unique (ht.mono_left (nhdsWithin_le_nhds (s := D)))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hV : Measurable (Function.uncurry (spaceShift Y v)) :=
      hm.comp (shiftFirst_preserving volume P v).measurable
    have hL : MemLp (Function.uncurry (spaceShift Y v)) 2 (volume.prod P) :=
      hy.comp_measurePreserving (shiftFirst_preserving volume P v)
    change 0 = ⟪((a.shift v).slice hk hs).vec,hL.toLp _⟫
    rw [SlicePlus.dual _ hV hL]
    simp_rw [dual_shift]
    exact (integral_eq_zero_of_ae hv).symm
  rw [SlicePlus.vec,inner_toLp] at h₀
  exact h₀

end BJ2026
