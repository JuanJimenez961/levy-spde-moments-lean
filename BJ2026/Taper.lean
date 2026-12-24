module

public import BJ2026.SampleSpectrum

/-!
# Spectral measures of a stationary field on compact windows

A taper is a continuous function with compact support. Dividing the
windowed covariance by its overlap gives continuity at the origin.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ}


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Space d → Ω → ℝ}
    {g : Space d → ℝ} {τ μ : Measure (Space d)}

open scoped Topology
structure Taper (b : Space d → ℝ) : Prop where
  cont : Continuous b
  compact : HasCompactSupport b
  zero : b 0 ≠ 0

def overlap (b : Space d → ℝ) (r : Space d) := ∫ x, b (x-r) * b x
def tapered (Z : Space d → Ω → ℝ) (b : Space d → ℝ) (p : Space d × Ω) : ℂ :=
  (b p.1 * Z p.1 p.2 : ℝ)

variable {b : Space d → ℝ}

theorem taper_exists (d : ℕ) : ∃ b : Space d → ℝ, Taper b := by
  let b : ContDiffBump (0 : Space d) := ⟨1,2,by norm_num,by norm_num⟩
  exact ⟨b,b.continuous,b.hasCompactSupport,by
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
    exact one_ne_zero⟩

theorem Taper.sq (hb : Taper b) : Integrable (fun x => b x ^ 2) := by
  simp only [pow_two]
  exact (hb.cont.mul hb.cont).integrable_of_hasCompactSupport hb.compact.mul_right

theorem Taper.pos (hb : Taper b) : 0 < overlap b 0 := by
  simpa only [overlap,sub_zero,pow_two,Pi.mul_apply] using
    integral_pos_of_integrable_nonneg_ne_zero (hb.cont.pow 2) hb.sq
      (fun _ => sq_nonneg _) (pow_ne_zero 2 hb.zero)

theorem Taper.dilate (hb : Taper b) {ε : ℝ} (he : 0 < ε) :
    Taper (fun y => b (ε • y)) :=
  ⟨hb.cont.comp (show Continuous (fun y : Space d => ε • y) by fun_prop),
    hb.compact.comp_homeomorph (Homeomorph.smulOfNeZero ε he.ne'),by simpa using hb.zero⟩

theorem overlap_dilate (b : Space d → ℝ) {ε : ℝ} (he : 0 < ε) (r : Space d) :
    overlap (fun y => b (ε • y)) r =
    (ε ^ Module.finrank ℝ (Space d))⁻¹ * overlap b (ε • r) := by
  simpa only [overlap,smul_sub,smul_eq_mul] using
    (Measure.integral_comp_smul_of_nonneg volume (fun x => b (x - ε • r) * b x) ε
      (hR := he.le))

theorem Taper.overlap_cont (hb : Taper b) : Continuous (overlap b) := by
  obtain ⟨C,hC⟩ := hb.compact.exists_bound_of_continuous hb.cont
  apply continuous_of_dominated (bound := fun x => C * ‖b x‖)
  · intro r
    exact ((hb.cont.comp (continuous_id.sub continuous_const)).mul hb.cont).aestronglyMeasurable
  · exact fun r => ae_of_all _ fun x => (norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
  · exact (hb.cont.integrable_of_hasCompactSupport hb.compact).norm.const_mul _
  · exact ae_of_all _ fun x =>
      (hb.cont.comp (continuous_const.sub continuous_id)).mul continuous_const

theorem Stationary.taper_meas (a : Stationary P Z g) (hb : Taper b) :
    Measurable (tapered Z b) :=
  Complex.continuous_ofReal.measurable.comp
    ((hb.cont.measurable.comp measurable_fst).mul a.meas)

variable [IsFiniteMeasure P]

theorem Stationary.taper_sq (a : Stationary P Z g) (hb : Taper b) :
    MemLp (tapered Z b) 2 (volume.prod P) := by
  have hm := a.taper_meas hb
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  apply (integrable_prod_iff (hm.norm.pow_const 2).aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun y => ?_,?_⟩
  · simpa [tapered,mul_pow] using
      ((a.sq y).integrable_sq.const_mul (b y ^ 2))
  · simp only [tapered,Real.norm_of_nonneg (sq_nonneg _),Complex.norm_real,norm_mul,mul_pow,
      integral_const_mul,a.diagonal]
    simpa using hb.sq.mul_const (g 0)

theorem Stationary.taper_int (a : Stationary P Z g) (hb : Taper b) :
    Integrable (tapered Z b) (volume.prod P) := by
  let D := tsupport b ×ˢ (Set.univ : Set Ω)
  have hs : Function.support (tapered Z b) ⊆ D := by
    intro p hp
    refine ⟨subset_tsupport b ?_,mem_univ _⟩
    exact fun e => hp (by simp [tapered,e])
  have hv : IsCompact (tsupport b) := hb.compact
  have hD : (volume.prod P) D ≠ ∞ := by
    rw [show D = _ from rfl,Measure.prod_prod]
    exact ENNReal.mul_ne_top hv.measure_lt_top.ne (measure_ne_top _ _)
  let _ := isFiniteMeasure_restrict.mpr hD
  exact (integrableOn_iff_integrable_of_support_subset hs).mp
    ((a.taper_sq hb).restrict D |>.integrable (by norm_num))

def windowSpectrum (P : Measure Ω) (Z : Space d → Ω → ℝ) (b : Space d → ℝ) :=
  powerMeasure P (sampleFT (tapered Z b))

theorem Stationary.taper_finite (a : Stationary P Z g) (hb : Taper b) :
    IsFiniteMeasure (windowSpectrum P Z b) :=
  powerMeasure_finite (sampleFT_sq (a.taper_meas hb) (a.taper_int hb) (a.taper_sq hb))

theorem Stationary.taper_transform (a : Stationary P Z g) (hb : Taper b) (r : Space d) :
    (∫ ξ, phase r ξ ∂windowSpectrum P Z b) = ((overlap b r * g r : ℝ) : ℂ) := by
  rw [windowSpectrum,sampleFT_correlation (a.taper_meas hb) (a.taper_int hb) (a.taper_sq hb),
    overlap,← integral_mul_const,← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have e := a.eq (x-r) x
  rw [sub_right_comm,sub_self,zero_sub,a.even] at e
  dsimp only
  rw [← e,← integral_const_mul,← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [tapered,Complex.conj_ofReal,Complex.ofReal_mul,map_mul]
  ring

end BJ2026
