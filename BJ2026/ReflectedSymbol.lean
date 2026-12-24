module

public import BJ2026.ColorOperators
public import BJ2026.PhysicalColumn

/-!
# Translation and reflection of a distributional Fourier transform
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace Topology
variable {d : ℕ} {κ f : Space d → ℝ} {h u v : Space d → ℂ} {g : ℝ → Space d → ℂ}
    {D : ST d → ℝ} {a z : ST d} {x : Space d} {s t : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {V : LevyIntegration.Field d Ω}

theorem schwartz_inverse_neg (φ : 𝓢(Space d,ℂ)) (x : Space d) :
    𝓕⁻ φ x = 𝓕 φ (-x) := by
  rw [fourierInv_coe,Real.fourierInv_eq_fourier_neg,fourier_coe]

theorem schwartz_inverse_twice (φ : 𝓢(Space d,ℂ)) (x : Space d) :
    𝓕⁻ (𝓕⁻ φ) x = φ (-x) := by
  rw [schwartz_inverse_neg,fourier_fourierInv_eq]

theorem local_preserving (hu : LocallyIntegrable u volume) {e : Space d → Space d}
    (hc : Continuous e) (hp : MeasurePreserving e volume volume) :
    LocallyIntegrable (fun x => u (e x)) volume := by
  refine locallyIntegrable_iff.mpr fun K hK => ?_
  have hi := hK.image hc
  have ht := hp.integrable_comp_of_integrable
    ((hu.integrableOn_isCompact hi).integrable_indicator hi.measurableSet)
  refine ht.integrableOn.congr ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact indicator_of_mem (mem_image_of_mem e hx) _

theorem WeakTransform.sub_left (H : WeakTransform u v) (x : Space d) :
    WeakTransform (fun y => u (x-y)) (fun w => phase x w * v (-w)) := by
  refine ⟨local_preserving H.left (continuous_const.sub continuous_id)
    (volume.measurePreserving_sub_left x),
    (local_preserving H.right continuous_neg (Measure.measurePreserving_neg volume)).continuous_mul
      (phase_continuous.comp (continuous_const.prodMk continuous_id)),fun φ => ?_⟩
  have he := H.shift (𝓕⁻ (𝓕⁻ φ)) (-x)
  rw [fourier_fourierInv_eq,← integral_neg_eq_self,← integral_neg_eq_self
    (fun w => phase (-x) w * 𝓕⁻ (𝓕⁻ φ) w * v w)] at he
  simp only [schwartz_inverse_neg,fourier_fourierInv_eq,neg_neg,
    show ∀ y, -y - -x = x-y from fun y => by abel] at he
  refine he.trans (integral_congr_ae (ae_of_all _ fun w => ?_))
  have e : phase (-x) (-w) = phase x w := by simp [phase]
  simp only [e]
  ring

theorem lag_flip_ae {Q : ℝ → Prop} (t : ℝ) (H : ∀ᵐ r ∂dt, Q r) :
    ∀ᵐ s ∂dt, s ∈ Ioo 0 t → Q (t-s) := by
  rw [← ae_restrict_iff' measurableSet_Ioo,during_restrict]
  have hm : MeasurePreserving (fun s : ℝ => t-s) (during t) (during t) := by
    have hflip : Measurable (fun s : ℝ => t - s) := measurable_const.sub measurable_id
    refine ⟨hflip,Measure.ext fun B hb => ?_⟩
    rw [Measure.map_apply hflip hb,
      ← lintegral_indicator_one hb,← during_flip t]
    rw [← lintegral_indicator_one (hflip hb)]
    exact lintegral_congr fun s => by
      by_cases hs : t-s ∈ B <;> simp [indicator,mem_preimage,hs]
  exact hm.quasiMeasurePreserving.ae (ae_mono (during_le t) H)

theorem A2.even_ae (B : A2 κ h f) (A : A1 κ h f) :
    ∀ᵐ w ∂volume, h (-w) = h w := by
  filter_upwards [A.a.hermitian] with w hw
  rw [hw,← show (↑‖h w‖:ℂ) = h w from B.spectral w,Complex.conj_ofReal]

end BJ2026
