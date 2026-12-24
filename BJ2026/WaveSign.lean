module

public import BJ2026.KernelDistribution
public import BJ2026.RealGreen

/-!
# The sign condition in Theorem 4.1(a)

In any dimension at least four, a positive wave measure would have
the three-dimensional spherical law on every triple of coordinates.
The four triples in the first four coordinates would put the first
coordinate on a set of two points, contrary to the one-dimensional law.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace BJ2026
open FourierTransform SchwartzMap
variable {d n : ℕ} {t : ℝ} {μ : Measure (Space d)}

/-- The heat kernel always meets the sign condition. -/
theorem heat_positive_on_tests (hd : 0 < d) (ht : 0 < t) :
    PositiveOnTests (realRestriction (heat_spectral d ht).kernel.ofReal.distribution) := by
  rw [heat_distribution_measure hd ht]
  exact (heatG_rapid hd t ht).positive

private def restrictAxes (e : Fin n ↪ Fin d) (x : Space d) : Space n :=
  WithLp.toLp 2 (fun i => x (e i))

private theorem restrictAxes_meas (e : Fin n ↪ Fin d) : Measurable (restrictAxes e) :=
  ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => PiLp.continuous_apply 2 _ (e i))).measurable

private def includeAxes (e : Fin n ↪ Fin d) (u : Space n) : Space d :=
  ∑ i, EuclideanSpace.single (e i) (u i)

private theorem restrictAxes_inner (e : Fin n ↪ Fin d) (u : Space n) (x : Space d) :
    ⟪x,includeAxes e u⟫ = ⟪restrictAxes e x,u⟫ := by
  rw [includeAxes,inner_sum,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.inner_single_right,Real.inner_apply]
  rw [mul_comm]
  simp [restrictAxes]

private theorem restrictAxes_include (e : Fin n ↪ Fin d) (u : Space n) :
    restrictAxes e (includeAxes e u) = u := by
  ext i
  change (∑ j, EuclideanSpace.single (e j) (u j)) (e i) = u i
  simp [EuclideanSpace.single,Pi.single_apply]

private theorem includeAxes_norm (e : Fin n ↪ Fin d) (u : Space n) :
    ‖includeAxes e u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,restrictAxes_inner,restrictAxes_include,
      real_inner_self_eq_norm_sq]

/-- A coordinate projection of a positive wave measure would have the
same sine transform in the lower dimension. -/
private theorem projected_wave [IsFiniteMeasure μ] (hm : measureFT μ = waveH d t)
    (e : Fin n ↪ Fin d) {τ : Measure (Space n)} [IsFiniteMeasure τ]
    (hτ : measureFT τ = waveH n t) : μ.map (restrictAxes e) = τ := by
  have he : measureFT (μ.map (restrictAxes e)) = measureFT τ := by
    rw [hτ]
    funext u
    have h : Measurable (fun y : Space n => phase y u * 1) :=
      (phase_meas₂ measurable_id measurable_const).mul measurable_const
    rw [measureFT,massFT,integral_map (restrictAxes_meas e).aemeasurable h.aestronglyMeasurable]
    change (∫ x, phase (restrictAxes e x) u * (1:ℂ) ∂μ) = _
    have eq : (∫ x, phase (restrictAxes e x) u * (1:ℂ) ∂μ) = measureFT μ (includeAxes e u) := by
      simp only [measureFT,massFT,phase,restrictAxes_inner]
    rw [eq,hm,waveH,waveH,angular,angular,includeAxes_norm]
  apply measure_eq_of_schwartz
  intro φ
  have h := measureFT_test (μ.map (restrictAxes e)) (𝓕⁻ φ)
  rw [he,← measureFT_test,fourier_fourierInv_eq] at h
  exact h

private theorem wave_radius_three (ht : 0 < t) :
    ∀ᵐ y ∂waveG3 t, ‖y‖ = t := by
  have hm : Measurable (fun u : Sphere3 => t • (u : Space 3)) := by fun_prop
  rw [waveG3_apply]
  refine Measure.ae_smul_measure ?_ _
  rw [ae_map_iff hm.aemeasurable (show MeasurableSet {y : Space 3 | ‖y‖ = t} from
    measurableSet_eq_fun measurable_id.norm measurable_const)]
  exact ae_of_all _ fun u => by rw [radius_norm,abs_of_pos ht]

private theorem wave_no_atoms_one (ht : 0 < t) (r : ℝ) :
    ∀ᵐ y ∂waveG1 t, ‖y‖ ≠ r := by
  rw [waveG1_apply ht,spatialLaw]
  have h : ∀ᵐ y : Space 1, ‖y‖ ≠ r := by
    rw [ae_iff]
    simpa only [ne_eq,not_not,Metric.sphere,dist_zero_right] using
      (volume : Measure (Space 1)).addHaar_sphere 0 r
  rw [ae_iff] at h ⊢
  exact withDensity_absolutelyContinuous _ _ h

private theorem triple_radius [IsFiniteMeasure μ] (hm : measureFT μ = waveH d t)
    (ht : 0 < t) (i j k : Fin d) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∀ᵐ x ∂μ, x i ^ 2 + x j ^ 2 + x k ^ 2 = t^2 := by
  let e : Fin 3 ↪ Fin d := ⟨![i,j,k], by
    intro a b h
    fin_cases a <;> fin_cases b <;>
      simp [hij,hik,hjk,hij.symm,hik.symm,hjk.symm] at h ⊢⟩
  let _ := (waveG3_rapid t ht).finite
  have he := projected_wave hm e (τ := waveG3 t) (funext (waveG3_symbol t ht))
  have h : ∀ᵐ y ∂μ.map (restrictAxes e), ‖y‖ = t := he.symm ▸ wave_radius_three ht
  filter_upwards [ae_of_ae_map (restrictAxes_meas e).aemeasurable h] with x hx
  have hsq : ‖restrictAxes e x‖^2 = t^2 := congrArg (fun z : ℝ => z^2) hx
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Real.norm_eq_abs,restrictAxes,e] at hsq
  exact hsq

private theorem no_positive_wave_measure [IsFiniteMeasure μ] (hm : measureFT μ = waveH d t)
    (hd : 3 < d) (ht : 0 < t) : False := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  let k : Fin d := ⟨2,by omega⟩
  let l : Fin d := ⟨3,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  have hik : i ≠ k := by simp [i,k]
  have hil : i ≠ l := by simp [i,l]
  have hjk : j ≠ k := by simp [j,k]
  have hjl : j ≠ l := by simp [j,l]
  have hkl : k ≠ l := by simp [k,l]
  let e : Fin 1 ↪ Fin d := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim ..⟩
  let _ := (waveG1_rapid t ht).finite
  have he := projected_wave hm e (τ := waveG1 t) (funext (waveG1_symbol t ht))
  have hμ : μ ≠ 0 := by
    intro hz
    have hmass := waveG1_mass t ht
    rw [mass,← he,hz,Measure.map_zero,FunLike.coe_zero,Pi.zero_apply] at hmass
    exact (ENNReal.ofReal_pos.mpr ht).ne hmass
  have h : ∀ᵐ y ∂μ.map (restrictAxes e), ‖y‖ ≠ Real.sqrt (t^2/3) := by
    rw [he]
    exact wave_no_atoms_one ht _
  have impossible : ∀ᵐ x ∂μ, False := by
    filter_upwards [ae_of_ae_map (restrictAxes_meas e).aemeasurable h,
      triple_radius hm ht i j k hij hik hjk, triple_radius hm ht i j l hij hil hjl,
      triple_radius hm ht i k l hik hil hkl, triple_radius hm ht j k l hjk hjl hkl]
      with x hx h₁ h₂ h₃ h₄
    apply hx
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity),EuclideanSpace.norm_sq_eq,Fintype.sum_unique]
    change ‖x i‖^2 = t^2/3
    rw [Real.norm_eq_abs,sq_abs]
    linarith only [h₁,h₂,h₃,h₄]
  let _ := ae_neBot.mpr hμ
  exact impossible.exists.choose_spec

/-- The wave fundamental solution at a positive time satisfies the sign
condition of Theorem 4.1(a) precisely in spatial dimensions one to three. -/
theorem wave_positive_on_tests_iff (hd : 0 < d) (ht : 0 < t) :
    PositiveOnTests (realRestriction (waveDistribution d t)) ↔ d ≤ 3 := by
  constructor
  · intro hp
    by_contra! hdim
    obtain ⟨μ,_,b,he⟩ := (waveDistribution_symbol d t).rapid.measure
      (waveDistribution_real d t) hp
    let _ := b.finite
    exact no_positive_wave_measure ((waveDistribution_symbol d t).measureFT_eq he) hdim ht
  · intro hdim
    exact (wave_positive_family hd hdim ⟨t,ht.le⟩).positive t ⟨ht,le_rfl⟩

end BJ2026
