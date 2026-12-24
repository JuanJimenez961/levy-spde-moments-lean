module

public import BJ2026.ResolventCost

/-!
# Equation (6.7). The spectral representation after taking the Laplace transform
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

variable {β : ℝ} {F : Space d → ℝ≥0∞} {c C : ℝ≥0∞}

variable {A : ℝ → Space d → ℝ≥0∞}

variable [IsSFiniteKernel G]

theorem spatialCost_ae (hk : Measurable κ) (hc : laplace dt β (kPower G κ 2) ≠ ∞) :
    ∀ᵐ t ∂dt, spatialCost (G t) κ ≠ ∞ := by
  have hm : Measurable (fun t => expo (-β) t * kPower G κ 2 t) :=
    (expo_meas _).mul (kPower_meas G hk 2)
  filter_upwards [ae_lt_top hm hc] with t ht
  change kPower G κ 2 t ≠ ∞
  exact fun e => ht.ne (by rw [e,ENNReal.mul_top (expo_pos _ _).ne'])

theorem physicalResolvent_fourier (a : SpectralPair κ h)
    (br : ∀ t, 0 < t → RapidMeasure (G t)) (hn : ∀ v, 0 ≤ κ v)
    (hc : laplace dt β (kPower G κ 2) ≠ ∞) (hf : Represented F τ) (r : Space d) :
    physicalResolvent G κ β F r ≠ ∞ ∧
      (∫ ζ, ∫ u, phase r (u+ζ) *
        ((resolvent G β (u+ζ) * symbolDensity h u).toReal : ℂ) ∂volume ∂τ) =
        ((physicalResolvent G κ β F r).toReal : ℂ) := by
  let _ := hf.finite
  let m := τ.prod (volume : Measure (Space d))
  let H (z : FreqVariables d) := phase r (z.2.2+z.2.1) * ((phaseWeight G h β z).toReal : ℂ)
  let J (p : Space d × Space d) :=
    phase r (p.2+p.1) * ((resolventWeight G h β p).toReal : ℂ)
  have hi : Integrable H (dt.prod m) :=
    bounded_character (phaseWeight_meas a.symbol.1)
      (phase_meas₂ measurable_const (measurable_snd.snd.add measurable_snd.fst))
      (fun _ => phase_norm _ _) (phaseWeight_finite a br hc τ)
  have hj : Integrable J m :=
    bounded_character (resolventWeight_meas a.symbol.1)
      (phase_meas₂ measurable_const (measurable_snd.add measurable_fst))
      (fun _ => phase_norm _ _) (resolventWeight_finite a br hc τ)
  have he : (∫ p, J p ∂m) = ∫ t, ∫ p, H (t,p) ∂m ∂dt := by
    rw [← integral_prod H hi,integral_prod_symm H hi]
    exact integral_congr_ae (ae_of_all _ fun p => (phaseWeight_integral p
      ((phaseWeight_meas a.symbol.1).comp measurable_prodMk_right) r).symm)
  have hm : Measurable (fun t => spatialStep (G t) κ F r) :=
    spatialStep_meas a.kernel.1 (A := fun _ => F) (hf.meas.comp measurable_snd)
      measurable_id (measurable_const (a := 0)) measurable_const
  change _ ∧ (∫ ζ, ∫ u, J (ζ,u) ∂volume ∂τ) = _
  rw [← integral_prod J hj,he]
  refine represented_integral ((expo_meas _).mul hm) hi.integral_prod_left ?_
  filter_upwards [show ∀ᵐ t ∂dt, 0 < t from ae_restrict_mem measurableSet_Ioi,
    spatialCost_ae a.kernel.1 hc,hi.prod_right_ae] with t ht hk hi'
  obtain ⟨hc',hsp⟩ := spatial_mix (br t ht) a hn hk hf r
  refine ⟨ENNReal.mul_ne_top (expo_fin _ _) hc',?_⟩
  change (∫ p, H (t,p) ∂τ.prod volume) =
    (((expo (-β) t * spatialStep (G t) κ F r).toReal) : ℂ)
  rw [integral_prod _ hi',ENNReal.toReal_mul,Complex.ofReal_mul,← hsp,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun u => by
    simp only [H,phaseWeight,ENNReal.toReal_mul,Complex.ofReal_mul]
    ring)

def resolveMeasure (G : Kernel ℝ (Space d)) (h : Space d → ℂ) (β : ℝ)
    (τ : Measure (Space d)) :=
  ((τ.prod volume).withDensity (resolventWeight G h β)).map (fun p => p.2+p.1)

theorem Represented.next (hf : Represented F τ) (a : SpectralPair κ h)
    (br : ∀ t, 0 < t → RapidMeasure (G t)) (hn : ∀ v, 0 ≤ κ v)
    (hc : laplace dt β (kPower G κ 2) ≠ ∞) :
    Represented (physicalResolvent G κ β F) (resolveMeasure G h β τ) := by
  let _ := hf.finite
  have hi := resolventWeight_finite a br hc τ
  have hm : Measurable (resolventWeight G h β) := resolventWeight_meas a.symbol.1
  have hs : Measurable (fun p : Space d × Space d => p.2+p.1) :=
    measurable_snd.add measurable_fst
  have he := physicalResolvent_fourier a br hn hc hf
  refine ⟨⟨?_⟩,physicalResolvent_meas a.kernel.1 hf.meas,fun r => (he r).1,fun r => ?_⟩
  · rw [resolveMeasure,Measure.map_apply hs MeasurableSet.univ,preimage_univ,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact hi.lt_top
  · have hφ : Measurable (phase r) := phase_meas₂ measurable_const measurable_id
    have hu := bounded_character hm (hφ.comp hs) (fun _ => phase_norm _ _) hi
    rw [resolveMeasure,integral_map hs.aemeasurable hφ.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hm (ae_lt_top hm hi),← (he r).2]
    refine Eq.trans ?_ (integral_prod _ hu)
    exact integral_congr_ae (ae_of_all _ fun p => by
      simp only [Function.comp_apply,Complex.real_smul,mul_comm])

theorem represented_iterate (a : SpectralPair κ h)
    (br : ∀ t, 0 < t → RapidMeasure (G t)) (hn : ∀ v, 0 ≤ κ v)
    (hc : laplace dt β (kPower G κ 2) ≠ ∞) (n : ℕ) :
    Represented ((physicalResolvent G κ β)^[n] (fun _ => 1))
      ((resolveMeasure G h β)^[n] (Measure.dirac 0)) := by
  induction n with
  | zero => exact Represented.one _
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ih.next a br hn hc

end BJ2026
