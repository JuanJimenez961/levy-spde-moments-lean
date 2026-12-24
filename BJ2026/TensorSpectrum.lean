module

public import BJ2026.TranslatedPair
public import BJ2026.SpatialRepresentative

/-!
# Example 7. The distributional transform of a product of tempered functions
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap Metric
open scoped Real ComplexConjugate RealInnerProductSpace Topology
variable {d : ℕ} {k f : Fin d → Space 1 → ℝ} {h g : Fin d → Space 1 → ℂ}
  {K F G H : Space d → ℂ} {u : ℕ → 𝓢(Space 1,ℂ)}

theorem tensor_average (p : Fin d → 𝓢(Space 1,ℂ)) (hh : ∀ i, tempered (h i))
    (hg : ∀ i, tempered (g i)) (he : ∀ i, WeakTransform (h i) (g i))
    (hc : Function.support (tensorTest p) ⊆ ball 0 1) (φ : 𝓢(Space d,ℂ)) :
    (∫ x, tensorFT p x * (𝓕 φ x * tensorFn h x)) =
      ∫ z, tensorTest p z * testedShift (tensorFn g) φ z := by
  have et (y : Space d) : 𝓕 (fun x => tensorFT p x * tensorFn h x) y =
      ∫ x, tensorTest p (x-y) * tensorFn g x := by
    rw [← massFT_volume,massFT,← tensor_translation p he y]
    simp only [phase_symm y,mul_assoc]
  have e := (ft_weak (tensorFT_integrable p hh)).test φ
  simp only [et] at e
  rw [shift_smooth_pair (tensorFn_tempered hg) φ (tensorTest_meas _) (tensorTest_integrable _) hc]
    at e
  simpa only [mul_left_comm (tensorFT p _) (𝓕 φ _)] using e

theorem tensor_transform (hh : ∀ i, tempered (h i)) (hg : ∀ i, tempered (g i))
    (he : ∀ i, WeakTransform (h i) (g i)) :
    WeakTransform (tensorFn h) (tensorFn g) := by
  have hk := tensorFn_tempered hh
  have hl := tensorFn_tempered hg
  refine ⟨hk.local,hl.local,fun φ => ?_⟩
  obtain ⟨u,hu⟩ := doubleBump 1
  let M (x : Space d) := 𝓕 φ x * tensorFn h x
  have hi : Integrable M := by simpa only [M,mul_comm] using hk.mul_test (𝓕 φ)
  have ht : Tendsto (fun n => ∫ x, tensorBumpFT d u n x * M x) atTop (𝓝 (∫ x, M x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖M x‖) (fun n => ?_) hi.norm
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · exact (tensorFT_meas (fun _ : Fin d => u n)).aestronglyMeasurable.mul hi.aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hu.tensor_bound n x)
    · simpa only [one_mul] using (hu.tensor_limit x).mul_const (M x)
  have ht' := hu.tensor_pairing (testedShift_meas hl φ) (testedShift_cont hl φ)
  have e : (∫ x, M x) = testedShift (tensorFn g) φ 0 := by
    refine tendsto_nhds_unique ht (ht'.congr' ?_)
    filter_upwards [hu.tensor_support (ball_mem_nhds (0:Space d) zero_lt_one)] with n hn
    exact (tensor_average (fun _ => u n) hh hg he hn φ).symm
  simpa only [M,testedShift,sub_zero] using e

theorem tensor_spectral (ha : ∀ i, SpectralPair (k i) (h i)) :
    SpectralPair (tensorFn k) (tensorFn h) := by
  refine ⟨tensorFn_tempered (fun i => (ha i).kernel),
    tensorFn_tempered (fun i => (ha i).symbol),?_⟩
  have eq := tensor_transform (fun i => (ha i).kernel.ofReal)
    (fun i => (ha i).symbol) (fun i => (ha i).eq)
  rw [show (fun x => Complex.ofReal (tensorFn k x)) = tensorFn (fun i x => Complex.ofReal (k i x)) by
    funext x; simp only [tensorFn,Complex.ofReal_prod]]
  exact eq

theorem tensor_A1 (ha : ∀ i, A1 (k i) (h i) (f i)) :
    A1 (tensorFn k) (tensorFn h) (tensorFn f) := by
  refine ⟨tensor_spectral (fun i => (ha i).a),?_,?_,
    fun x => Finset.prod_nonneg fun i _ => (ha i).pos _⟩
  · rw [show (fun x => ‖tensorFn h x‖ ^ 2) = tensorFn (fun i x => ‖h i x‖ ^ 2) by
      funext x; simp only [tensorFn,norm_prod,Finset.prod_pow]]
    exact tensorFn_tempered (fun i => (ha i).b)
  · rw [show (fun x => ((‖tensorFn h x‖ ^ 2 : ℝ) : ℂ)) =
        tensorFn (fun i x => ((‖h i x‖ ^ 2 : ℝ) : ℂ)) by
      funext x; simp only [tensorFn,norm_prod,Finset.prod_pow,← Complex.ofReal_prod]]
    exact tensor_spectral (fun i => (ha i).c)

theorem tensor_autocorrelation (ha : ∀ i, A1 (k i) (h i) (f i))
    (hb : ∀ i, A2 (k i) (h i) (f i)) :
    auto (tensorFn k) =ᵐ[volume] fun x => ENNReal.ofReal (tensorFn f x) :=
  (tensor_A1 ha).autocorrelation (fun _ => Finset.prod_nonneg fun i _ => (hb i).nonneg _)

end BJ2026
