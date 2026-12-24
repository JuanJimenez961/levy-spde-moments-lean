module

public import BJ2026.SobolevParts

/-!
# Approximation of positive spectral tests and lower semicontinuity of the covariance form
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

open scoped RealInnerProductSpace
variable {f k : Space d → ℝ} {φ ψ g j : Space d → ℂ}

def formIntegrand (h : Space d → ℂ) (F : Space d → ℝ≥0∞) (p : Space d × Space d) :=
  symbolDensity h p.1 * (F (p.2-p.1) * F p.2)

theorem formIntegrand_meas (hm : Measurable h) (hf : Measurable F) :
    Measurable (formIntegrand h F) :=
  ((symbolDensity_meas hm).comp measurable_fst).mul
    ((hf.comp (measurable_snd.sub measurable_fst)).mul (hf.comp measurable_snd))

theorem spectralForm_prod (hm : Measurable h) (hf : Measurable F) :
    spectralForm h F = ∫⁻ p, formIntegrand h F p ∂volume.prod volume := by
  rw [lintegral_prod _ (formIntegrand_meas hm hf).aemeasurable]
  refine lintegral_congr fun z => ?_
  exact (lintegral_const_mul' _ _ (show symbolDensity h z ≠ ∞ by
    rw [density_ennreal]; exact ENNReal.ofReal_ne_top)).symm

theorem spectralForm_fatou (hm : Measurable h) (hf : Measurable F) (hi : ∀ x, F x ≠ ∞)
    (u : ℕ → Space d → ℝ≥0∞) (hu : ∀ n, Measurable (u n))
    (ht : ∀ᵐ x ∂volume, Tendsto (fun n => u n x) atTop (𝓝 (F x))) :
    spectralForm h F ≤ liminf (fun n => spectralForm h (u n)) atTop := by
  have he n := spectralForm_prod hm (hu n)
  simp only [spectralForm_prod hm hf,he]
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le
    (f := fun n => formIntegrand h (u n)) fun n => formIntegrand_meas hm (hu n))
  have hx : ∀ᵐ p ∂(volume : Measure (Space d)).prod volume,
      Tendsto (fun n => u n p.2) atTop (𝓝 (F p.2)) :=
    Measure.quasiMeasurePreserving_snd.ae ht
  filter_upwards [hx,(measurePreserving_prod_sub volume volume).quasiMeasurePreserving.ae hx]
    with p hp hq
  have hi' : symbolDensity h p.1 ≠ ∞ := by
    rw [density_ennreal]; exact ENNReal.ofReal_ne_top
  exact (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul hq (Or.inr (hi _))
    hp (Or.inr (hi _))) (Or.inr hi')).liminf_eq.ge

/-- Squaring an L⁴ approximant preserves positivity and gives the required L² mass. -/
def posTest (u : 𝓢(Space d,ℝ)) : 𝓢(Space d,ℂ) :=
  schwartzSq (postcompCLM Complex.ofRealCLM u)

theorem posTest_apply (u : 𝓢(Space d,ℝ)) (x : Space d) : posTest u x = (↑((u x)^2) : ℂ) := by
  rw [posTest,schwartzSq_apply]
  change (↑(‖(↑(u x) : ℂ)‖^2 : ℝ) : ℂ) = _
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem posTest_axis (u : 𝓢(Space d,ℝ)) (x : Space d) : onPositiveAxis (posTest u x) := by
  rw [posTest_apply]
  exact onPositiveAxis.real (sq_nonneg _)

theorem posTest_norm (u : 𝓢(Space d,ℝ)) (x : Space d) :
    ‖posTest u x‖ₑ = ‖u x‖ₑ ^ 2 := by
  rw [posTest_apply,← ofReal_norm,Complex.norm_real,norm_pow,ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm]

theorem square_mass (hm : Measurable k) :
    pairing (sobolevMeasure d) (fun x => ‖k x‖ₑ ^ 2) (fun x => ‖k x‖ₑ ^ 2) =
      eLpNorm k 4 (sobolevMeasure d) ^ (4:ℕ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp)
    hm.aestronglyMeasurable,← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num
  refine lintegral_congr fun x => ?_
  rw [← pow_add,← ENNReal.rpow_natCast]

theorem posTest_energy (u : 𝓢(Space d,ℝ)) :
    sobolevEnergy (posTest u) = eLpNorm ⇑u 4 (sobolevMeasure d) ^ (4:ℕ) := by
  rw [← square_mass u.continuous.measurable]
  simp only [sobolevEnergy,power2,pairing,posTest_norm,ENNReal.rpow_two,sq]

theorem SobolevBound.optimal (H : SobolevBound f C) (hc : C ≠ ∞) (A : A1 κ h f)
    (S : SymmetricStep (greenMeasure d) (greenJump h)) : rho h ≤ C := by
  refine rho_le_of_form A.a S fun F hf hi hF => ?_
  let k := fun x => Real.sqrt (F x).toReal
  have hk : Measurable k := hf.ennreal_toReal.sqrt
  have he : (fun x => ‖k x‖ₑ ^ 2) = F := by
    funext x
    rw [← ofReal_norm,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hi x)]
  have hm := square_mass hk
  rw [he] at hm
  have hk' : MemLp k 4 (sobolevMeasure d) :=
    lt_top_iff_ne_top.mpr fun e => hF (by rw [hm,e]; simp)
  obtain ⟨u,hu,hl,hv⟩ := smooth_weighted (by norm_num) (by norm_num) hk'
  obtain ⟨j,hj,hx⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hl).exists_seq_tendsto_ae
  have hg : ∀ᵐ x ∂volume, Tendsto (fun n => ‖posTest (u (j n)) x‖ₑ) atTop (𝓝 (F x)) := by
    filter_upwards [hx] with x he'
    simp only [posTest_norm]
    rw [← congrFun he x]
    exact ENNReal.Tendsto.pow he'.eNorm
  refine (spectralForm_fatou A.a.symbol.1 hf hi _ (fun n =>
    (posTest (u (j n))).continuous.measurable.eNorm) hg).trans ?_
  have hi' (n) : sobolevEnergy (posTest (u n)) ≠ ∞ := by
    rw [posTest_energy]
    exact ENNReal.pow_ne_top (hu n).eLpNorm_lt_top.ne
  refine (liminf_le_liminf (Eventually.of_forall fun n =>
    H.positive A _ (posTest_axis _) (hi' (j n)))).trans_eq ?_
  simp only [posTest_energy,hm]
  exact (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow (hv.comp hj.tendsto_atTop))
    (Or.inr hc)).liminf_eq

theorem sobolev_bound_iff (A : A1 κ h f) (S : SymmetricStep (greenMeasure d) (greenJump h)) :
    SobolevBound f C ↔ rho h ≤ C := by
  constructor
  · intro H
    by_cases hc : C = ∞
    · rw [hc]; exact le_top
    exact H.optimal hc A S
  · intro hr _ _ T
    exact (T.potential_bound A S).trans (mul_le_mul_left hr _)

end BJ2026
