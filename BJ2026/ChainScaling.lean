module

public import BJ2026.Similarity

/-!
# Space and time rescaling of every term of the second moment
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open Metric
open scoped Topology
variable {d : ℕ} {m : Measure (Space d)} {W : Space d → Space d → ℝ≥0∞}
  {F H U V : Space d → ℝ≥0∞} {x y : Space d} {c b M ε : ℝ≥0∞} {R S : ℝ}

open FourierTransform SchwartzMap
open scoped ComplexConjugate Real
variable {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
  {α a t s β : ℝ} {μ : Measure (Space d)}

variable {δ u v r q γ T : ℝ} {C : ℝ≥0∞}

theorem during_dilate {B : ℝ → ℝ≥0∞} (ht : 0 < t) (u : ℝ) (hf : Measurable B) :
    (∫⁻ s, B s ∂during (t*u)) = ENNReal.ofReal t * ∫⁻ v, B (t*v) ∂during u := by
  rw [during,during,← lintegral_indicator measurableSet_Ioo,
    ← lintegral_indicator measurableSet_Ioo,
    lintegral_dilate volume (hf.indicator measurableSet_Ioo) ht,Module.finrank_self,
    Nat.cast_one,ENNReal.rpow_one]
  refine congrArg (_ * ·) (lintegral_congr fun v => ?_)
  have hv : t*v ∈ Ioo 0 (t*u) ↔ v ∈ Ioo 0 u := by
    simp only [mem_Ioo,mul_pos_iff_of_pos_left ht,mul_lt_mul_iff_right₀ ht]
  simp [indicator,smul_eq_mul,hv]

theorem dt_dilate {B : ℝ → ℝ≥0∞} (ht : 0 < t) (hf : Measurable B) :
    (∫⁻ s, B s ∂dt) = ENNReal.ofReal t * ∫⁻ v, B (t*v) ∂dt := by
  rw [dt,← lintegral_indicator measurableSet_Ioi,← lintegral_indicator measurableSet_Ioi,
    lintegral_dilate volume (hf.indicator measurableSet_Ioi) ht,Module.finrank_self,
    Nat.cast_one,ENNReal.rpow_one]
  refine congrArg (_ * ·) (lintegral_congr fun v => ?_)
  simp [indicator,smul_eq_mul,mul_pos_iff_of_pos_left ht]

variable [IsSFiniteKernel G]

theorem advance_meas_test (hh : Measurable h) (hf : Measurable F)
    (ρ : Kernel ℝ (Space d)) [IsSFiniteKernel ρ] (t : ℝ) :
    Measurable fun s => ∫⁻ ζ, ∫⁻ ξ, freqWeight (G (t-s)) h ζ ξ * F (ξ+ζ)
      ∂volume ∂ρ s := by
  have hm : Measurable (fun z : (ℝ × Space d) × Space d =>
      freqWeight (G (t-z.1.1)) h z.1.2 z.2 * F (z.2+z.1.2)) :=
    (freqWeight_meas hh (measurable_const.sub measurable_fst.fst) measurable_fst.snd
      measurable_snd).mul (hf.comp (measurable_snd.add measurable_fst.snd))
  exact hm.lintegral_prod_right'.lintegral_kernel_prod_right' (κ := ρ)

theorem Similarity.chain (S : Similarity G h δ) (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ ∀ (n : ℕ) (u : ℝ) (F : Space d → ℝ≥0∞), Measurable F →
      (∫⁻ x, F x ∂freqChain G h n (t*u)) =
        timePower δ t ^ n * ∫⁻ y, F (r • y) ∂freqChain G h n u := by
  obtain ⟨r,hr,he⟩ := S.scale t ht
  refine ⟨r,hr,fun n => ?_⟩
  induction n with
  | zero => intros; simp [freqChain]
  | succ n ih =>
    intro u F hf
    have hf' : Measurable (fun y => F (r • y)) := hf.comp (measurable_const_smul r)
    rw [freqChain,advance_test S.meas hf,advance_test S.meas hf',
      during_dilate ht u (advance_meas_test S.meas hf _ _),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (timePower_finite _ ht))]
    apply lintegral_congr_ae
    filter_upwards [during_mem u] with v hv
    have hm : Measurable (fun z : Space d × Space d =>
        freqWeight (G (t*(u-v))) h z.1 z.2 * F (z.2+z.1)) :=
      (freqWeight_meas S.meas measurable_const measurable_fst measurable_snd).mul
        (hf.comp (measurable_snd.add measurable_fst))
    rw [← mul_sub,ih v _ hm.lintegral_prod_right',← mul_assoc,
      ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.pow_ne_top (timePower_finite _ ht))),
      ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (timePower_finite _ ht))]
    refine lintegral_congr fun ζ => ?_
    have hm' : Measurable (fun y => freqWeight (G (t*(u-v))) h (r • ζ) y * F (y+r • ζ)) :=
      by simpa only [Function.comp_def] using hm.comp (measurable_prodMk_left (x := r • ζ))
    simp only
    rw [spatial_dilate hm' hr,show ENNReal.ofReal r ^ (d:ℝ) = timePower d r by rfl,← mul_assoc,
      ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.pow_ne_top (timePower_finite _ ht))) (timePower_finite _ hr)),
      ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (timePower_finite _ ht))]
    apply lintegral_congr_ae
    filter_upwards [he _ (sub_pos.mpr hv.2) ζ] with ξ hξ
    rw [← smul_add,pow_succ]
    rw [show ∀ x y z w v : ℝ≥0∞, x*y*z*(w*v) = y*(x*z*w)*v from by intros; ring,hξ]
    ring

theorem Similarity.J (S : Similarity G h δ) (ht : 0 < t) (n : ℕ) (u : ℝ) :
    Jterm G h n (t*u) = timePower δ t ^ n * Jterm G h n u := by
  obtain ⟨_,_,he⟩ := S.chain ht
  simpa only [lintegral_one] using! he n u _ (measurable_const (a := (1:ℝ≥0∞)))

end BJ2026
