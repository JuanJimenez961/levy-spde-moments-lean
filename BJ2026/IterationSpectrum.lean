module

public import BJ2026.Advance
public import BJ2026.PhysicalSeries

/-!
# The representing measure of every physical iterate
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexConjugate
variable {d : ℕ} {κ : Space d → ℝ} {h : Space d → ℂ} {G : Kernel ℝ (Space d)}
    {μ τ : Measure (Space d)} {x y r ζ : Space d}

variable {ρ : Kernel ℝ (Space d)} {t s : ℝ}

theorem integrate_character {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {ν : Measure A} [SFinite ν] {K : Kernel A B} [IsSFiniteKernel K]
    {H : A × B → ℂ} (hm : Measurable H) (hi : Integrable H (ν ⊗ₘ K)) :
    Integrable (fun s => ∫ p, H (s,p) ∂K s) ν := by
  have h := (Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi
  exact h.2.mono' (hm.stronglyMeasurable.integral_kernel_prod_right').aestronglyMeasurable
    (ae_of_all _ fun _ => norm_integral_le_integral_norm _)

variable [IsSFiniteKernel G] [IsSFiniteKernel ρ]
variable {A : ℝ → Space d → ℝ≥0∞}

theorem advance_representation (a : SpectralPair κ h)
    (b : ∀ t, 0 < t → RapidMeasure (G t)) (hn : ∀ v, 0 ≤ κ v)
    (hJ : LocMoment G κ 2) (ha : Measurable (Function.uncurry A))
    (c : ∀ s, Represented (A s) (ρ s)) (t : ℝ) (hfin : IsFiniteMeasure (advance G h ρ t)) :
    Represented (propagate G κ A t) (advance G h ρ t) := by
  have hs := a.symbol.1
  have hg := propagate_meas (G := G) a.kernel.1 ha
  have hw : Measurable (moveWeight G h t) := (moveWeight_meas hs).comp measurable_prodMk_left
  have he (r : Space d) :
      propagate G κ A t r ≠ ∞ ∧ (∫ ζ, phase r ζ ∂advance G h ρ t) =
        ((propagate G κ A t r).toReal : ℂ) := by
    let H (z : FreqVariables d) := phase r (newFreq z) * ((moveWeight G h t z).toReal : ℂ)
    have hφ := phase_meas₂ (measurable_const (a := r)) (newFreq_meas (d := d))
    have hm : Measurable H :=
      hφ.mul (Complex.continuous_ofReal.measurable.comp hw.ennreal_toReal)
    have hi : Integrable H (during t ⊗ₘ freqSpace ρ) :=
      bounded_character hw hφ (fun _ => phase_norm _ _)
        ((move_integral (G := G) hs ρ t).trans_ne (measure_ne_top _ _))
    have heq : (∫ ζ, phase r ζ ∂advance G h ρ t) =
        ∫ s, ∫ p, H (s,p) ∂freqSpace ρ s ∂during t := by
      have hφ' : Measurable (phase r) := phase_meas₂ measurable_const measurable_id
      rw [advance_apply hs,integral_map newFreq_meas.aemeasurable hφ'.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hw
          (ae_of_all _ fun z => lt_top_iff_ne_top.mpr (moveWeight_finite _ _ _ z)),
        ← Measure.integral_compProd hi]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      exact Complex.real_smul.trans (mul_comm _ _)
    rw [heq]
    have hsp : Measurable (fun s => spatialStep (G (t-s)) κ (A s) r) :=
      spatialStep_meas a.kernel.1 ha (measurable_const.sub measurable_id) measurable_id measurable_const
    refine represented_integral hsp (integrate_character hm hi) ?_
    have hsplit := (Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi
    filter_upwards [during_mem t,lag_cost_finite a.kernel.1 hJ t,hsplit.1] with s ht hc hi'
    rw [freqSpace_apply] at hi' ⊢
    rw [integral_prod _ hi']
    exact spatial_mix (b _ (sub_pos.mpr ht.2)) a hn hc (c s) r
  exact ⟨hfin,hg.comp measurable_prodMk_left,fun r => (he r).1,fun r => (he r).2⟩

theorem iterate_representation (a : SpectralPair κ h)
    (b : ∀ t, 0 < t → RapidMeasure (G t)) (hn : ∀ v, 0 ≤ κ v)
    (hJ : LocMoment G κ 2) (n : ℕ) (t : ℝ) :
    Represented (iteratePair G κ n t) (freqChain G h n t) := by
  induction n generalizing t with
  | zero => exact Represented.one d
  | succ n ih =>
    exact advance_representation a b hn hJ (iteratePair_meas G a.kernel.1 n) ih t
      (freqChain_finite a b hJ (n+1) t)

def Jterm (G : Kernel ℝ (Space d)) (h : Space d → ℂ) (n : ℕ) (t : ℝ) :=
  freqChain G h n t univ

theorem Jterm_meas (G : Kernel ℝ (Space d)) (h : Space d → ℂ) (n : ℕ) :
    Measurable (Jterm G h n) := (freqChain G h n).measurable_coe MeasurableSet.univ

theorem Jterm_zero (G : Kernel ℝ (Space d)) (h : Space d → ℂ) (t : ℝ) :
    Jterm G h 0 t = 1 := by simp [Jterm,freqChain]

theorem physical_series_eq (a : SpectralPair κ h)
    (b : ∀ t, 0 < t → RapidMeasure (G t)) (hn : ∀ v, 0 ≤ κ v)
    (hJ : LocMoment G κ 2) (c : ℝ≥0∞) (t : ℝ) :
    physicalSeries G κ c t = ∑' j : ℕ, c^j * Jterm G h j t := by
  refine tsum_congr fun j => congrArg (c^j * ·) ?_
  exact (iterate_representation a b hn hJ j t).mass.symm

open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {Z Y U : LevyIntegration.Field d Ω}
    {p q T β η : ℝ} {C : ℝ≥0∞} {a : ST d}

variable {ν : Measure ℝ} {μ μ' : Measure ℝ} {α : ℝ}

variable {e : Equation} {V : LevyIntegration.Field d Ω} {L : ℝ≥0} {f : ℝ → ℝ} {D : ℝ≥0∞}


/-- Corollary 7.4, with the simplex expressed as successive integrations.
The coefficient does not include the power of λ or of the mark variance. -/
theorem anderson_second (s : Mild ξ G κ e Z) (hu : UniformMoment P 2 Z)
    (hw : ξ.White) (b : KernelData G κ) (a : SpectralPair κ h)
    (br : ∀ t, 0 < t → RapidMeasure (G t)) (hn : ∀ v, 0 ≤ κ v)
    (hb : e.b = 0) {l : ℝ} (hl : ∀ r, e.σ r = l*r) (t : ℝ) (x : Space d) :
    moment P 2 (pt Z (t,x)) =
      ‖e.η‖ₑ^2 * ∑' j : ℕ, (ξ.variance * ‖l‖ₑ^2)^j * Jterm G h j t := by
  rw [s.second_linear hu hw b hn hb hl,physical_series_eq a br hn b.linear]

theorem nonlinear_second (s : Mild ξ G κ e Z) (hu : UniformMoment P 2 Z)
    (hw : ξ.White) (b : KernelData G κ) (a : SpectralPair κ h)
    (br : ∀ t, 0 < t → RapidMeasure (G t)) (hn : ∀ v, 0 ≤ κ v)
    (hb : e.b = 0) {l : ℝ} (hl : Dominates e.σ l) (t : ℝ) (x : Space d) :
    ‖e.η‖ₑ^2 * (∑' j : ℕ, (ξ.variance * ‖l‖ₑ^2)^j * Jterm G h j t) ≤
      moment P 2 (pt Z (t,x)) := by
  rw [← physical_series_eq a br hn b.linear]
  exact s.second_lower hu hw b hn hb hl t x

end BJ2026
