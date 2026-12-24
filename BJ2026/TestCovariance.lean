module

public import BJ2026.ComplexProcess
public import BJ2026.LinearSymbol

/-!
# Covariance in physical and spectral variables for complex Schwartz tests
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {f g κ : Space d → ℝ} {u v h : Space d → ℂ} {X Y : ℝ≥0 → Ω → ℝ}
  {Z W : ℝ≥0 → Ω → ℂ} {φ ψ : 𝓢(Space d,ℂ)}

theorem A1.even (A : A1 κ h f) : ∀ᵐ y ∂volume, f (-y) = f y := by
  have hn : tempered (fun y => complexify f (-y)) := by
    obtain ⟨hm,l,hl,hi⟩ := A.c.kernel.ofReal
    refine ⟨hm.comp measurable_neg,l,hl,?_⟩
    simpa only [complexify,Function.comp_def,norm_neg] using
      (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hi
  suffices e : (fun y => complexify f (-y)) =ᵐ[volume] complexify f from
    e.mono fun _ hy => Complex.ofReal_injective hy
  refine schwartz_unique hn.local A.c.eq.left (fun φ => ?_)
  have e (x : Space d) : 𝓕 (𝓕 φ) x = φ (-x) := by
    have he := congrArg (fun u : 𝓢(Space d,ℂ) => u (-x)) (show 𝓕⁻ (𝓕 φ : 𝓢(Space d,ℂ)) = φ by rw [fourierInv_fourier_eq])
    simpa only [fourierInv_coe,Real.fourierInv_eq_fourier_neg,neg_neg,fourier_coe] using he
  calc
    _ = ∫ x, 𝓕 (𝓕 φ) x * complexify f x := by
      rw [← integral_neg_eq_self]
      simp only [neg_neg,e]
    _ = _ := by
      simp only [complexify]
      rw [A.c.eq.test,A.c.eq.inverse,← integral_neg_eq_self]
      refine integral_congr_ae ?_
      filter_upwards [A.a.hermitian] with x hx
      simp only [fourierInv_coe,Real.fourierInv_eq_fourier_neg,fourier_coe,hx,Complex.norm_conj]

theorem A1.even_sub (A : A1 κ h f) (y : Space d) :
    ∀ᵐ x ∂volume, f (y-x) = f (x-y) := by
  filter_upwards [(measurePreserving_sub_right volume y).quasiMeasurePreserving.ae A.even]
    with x hx
  simpa only [neg_sub] using hx

theorem spatial_covariance_pair (A : A1 κ h f) (φ ψ : 𝓢(Space d,ℂ)) :
    (∫ z, 𝓕 φ z * conj (𝓕 ψ z) ∂spectralLaw h) =
      ∫ y, ∫ x, φ x * conj (ψ y) * (f (x-y) : ℂ) := by
  rw [← spectralLaw_pair A.a.symbol.1]
  calc
    _ = ∫ x, conj (𝓕 ψ x * h x) * (𝓕 φ x * h x) :=
      integral_congr_ae (ae_of_all _ (fun _ => mul_comm _ _))
    _ = _ := by
      rw [← covariance_schwartz A]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only [cConv]
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [A.even_sub y] with x hx
      simp only [complexify,hx]
      ring

theorem colored_physical_pair (hw : ξ.White) (A : A1 κ h f)
    (hz : ComplexTestIntegral ξ (cConv volume φ (complexify κ)) Z)
    (hw' : ComplexTestIntegral ξ (cConv volume ψ (complexify κ)) W) (t s : ℝ≥0) :
    (∫ ω, Z t ω * conj (W s ω) ∂P) =
      ↑(ξ.variance.toReal * min (t:ℝ) (s:ℝ)) *
        ∫ y, ∫ x, φ x * conj (ψ y) * (f (x-y) : ℂ) := by
  rw [← spatial_covariance_pair A]
  exact colored_spectral_pair hw A ⟨_,hz,A.a.test φ⟩ ⟨_,hw',A.a.test ψ⟩ t s

theorem covariance_integrable (A : A1 κ h f) (φ ψ : 𝓢(Space d,ℂ)) :
    Integrable (fun p : Space d × Space d => φ p.2 * conj (ψ p.1) * (f (p.2-p.1) : ℂ))
      (volume.prod volume) := by
  have ha : ∀ᵐ p : Space d × Space d ∂volume.prod volume, f (p.1-p.2) = f (p.2-p.1) :=
    (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun
      (A.c.kernel.1.comp (measurable_fst.sub measurable_snd))
      (A.c.kernel.1.comp (measurable_snd.sub measurable_fst))))).mpr
        (ae_of_all _ fun y => A.even_sub y)
  refine (cConv_test (rapid_schwartz φ) A.c.kernel.ofReal (barTest ψ)).congr ?_
  filter_upwards [ha] with p hp
  simp only [barTest_apply,hp]
  ring

end BJ2026
