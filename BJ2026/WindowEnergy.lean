module

public import BJ2026.WindowComparison

/-!
# Equivalence of a positive time window and Dalang’s condition in every dimension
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

variable {L : ℝ → ℝ → ℝ} {R₀ : ℝ}

def realMultiplier (d : ℕ) (L : ℝ → ℝ → ℝ) (t : ℝ) (x : Space d) :=
  (L t (angular x) : ℂ)

def windowCost (g : ℝ → Space d → ℂ) (h : Space d → ℂ) (T : ℝ) :=
   ∫⁻ t, ∫⁻ x, ‖g t x‖ₑ ^ (2:ℝ) * ‖h x‖ₑ ^ (2:ℝ) ∂volume ∂during T

theorem realMultiplier_joint (d : ℕ) (hl : Continuous (Function.uncurry L)) :
    Continuous (Function.uncurry (realMultiplier d L)) :=
  Complex.continuous_ofReal.comp (hl.comp
    (continuous_fst.prodMk (angular_continuous.comp continuous_snd)))

theorem windowCost_eq (hl : Continuous (Function.uncurry L)) (hh : Measurable h)
    (ht : 0 < T) :
    windowCost (realMultiplier d L) h T =
      ∫⁻ x, ENNReal.ofReal (weightedWindow L T (angular x)) *
        (greenWeight 1 x * symbolDensity h x) := by
  have hm : Measurable (Function.uncurry (fun t x =>
      ‖realMultiplier d L t x‖ₑ ^ (2:ℝ) * ‖h x‖ₑ ^ (2:ℝ))) :=
    ((realMultiplier_joint d hl).measurable.eNorm.pow_const _).mul
      ((hh.comp measurable_snd).eNorm.pow_const _)
  rw [windowCost,lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr
  intro x
  have hh' : Measurable (fun t => ‖realMultiplier d L t x‖ₑ ^ (2:ℝ)) :=
    ((realMultiplier_joint d hl).measurable.comp measurable_prodMk_right).eNorm.pow_const _
  rw [lintegral_mul_const _ hh']
  simp only [realMultiplier]
  rw [symbolWindow_energy hl ht,weightedWindow,
    greenWeight,symbolDensity,ENNReal.ofReal_mul (by positivity)]
  have hp : ENNReal.ofReal (1+angular x^2) ≠ 0 := by positivity
  rw [mul_comm (ENNReal.ofReal (1+angular x^2)),mul_assoc,
    ENNReal.mul_inv_cancel_left hp ENNReal.ofReal_ne_top]

theorem WindowComparison.iff (hw : WindowComparison L T) (ht : 0 < T) (hh : Measurable h) :
    windowCost (realMultiplier d L) h T ≠ ∞ ↔ Dalang h := by
  obtain ⟨a,b,ha,_,he⟩ := hw.bounds
  rw [windowCost_eq hw.joint hh ht]
  constructor
  · intro hi
    refine ⟨hh,fun e => ?_⟩
    have hs := lintegral_mono (μ := (volume : Measure (Space d))) (fun x =>
      mul_le_mul_left (ENNReal.ofReal_le_ofReal (he _ (angular_nonneg x)).1)
        (greenWeight 1 x * symbolDensity h x))
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,e,ENNReal.mul_top
      (ENNReal.ofReal_pos.mpr ha).ne'] at hs
    exact hi (top_unique hs)
  · intro hd
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := b)) hd.finite)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun x =>
      mul_le_mul_left (ENNReal.ofReal_le_ofReal (he _ (angular_nonneg x)).2) _

theorem heat_window_iff (ht : 0 < T) (hh : Measurable h) :
    windowCost (heatH d) h T ≠ ∞ ↔ Dalang h :=
  (heat_window_comparison ht).iff ht hh

theorem wave_window_iff (ht : 0 < T) (hh : Measurable h) :
    windowCost (waveH d) h T ≠ ∞ ↔ Dalang h :=
  (wave_window_comparison ht).iff ht hh

theorem SpectralPair.linear_iff (A : SpectralPair κ h)
    (hw : ∀ T, 0 < T → WindowComparison L T) :
    LinearSymbol (realMultiplier d L) h ↔ Dalang h := by
  constructor
  · intro g
    exact ((hw 1 zero_lt_one).iff zero_lt_one A.symbol.1).mp (g.linear 1 zero_lt_one)
  intro hd
  refine ⟨(realMultiplier_joint d (hw 1 zero_lt_one).joint).measurable,A.symbol.1,
    ae_of_all _ fun t => ?_,fun T ht => ((hw T ht).iff ht A.symbol.1).mpr hd⟩
  filter_upwards [A.hermitian] with x hx
  simp only [hx,realMultiplier,angular,norm_neg,map_mul,Complex.conj_ofReal]

theorem SpectralPair.heat_iff (A : SpectralPair κ h) :
    LinearSymbol (heatH d) h ↔ Dalang h :=
  A.linear_iff (L := heatFactor) (fun _ => heat_window_comparison)

theorem SpectralPair.wave_iff (A : SpectralPair κ h) :
    LinearSymbol (waveH d) h ↔ Dalang h :=
  A.linear_iff (L := waveFactor) (fun _ => wave_window_comparison)

end BJ2026
