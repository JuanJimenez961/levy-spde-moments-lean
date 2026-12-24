module

public import BJ2026.Indicators
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-!
# Positive distributions as Radon measures on compact tests
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open SchwartzMap
open scoped CompactlySupported ContDiff Topology
variable {d : ℕ} {μ : Measure (Space d)} {T : 𝓢(Space d, ℝ) →L[ℝ] ℝ}
  {φ : 𝓢(Space d,ℝ)} {b : Space d → ℝ}

def smoothCompact (d : ℕ) : Submodule ℝ C_c(Space d, ℝ) where
  carrier := {f | ContDiff ℝ ∞ (f : Space d → ℝ)}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : Space d => (0:ℝ))
    exact contDiff_const
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ (fun x => f x + g x)
    exact ContDiff.add hf hg
  smul_mem' := by
    intro c f hf
    change ContDiff ℝ ∞ (fun x => c * f x)
    exact contDiff_const.mul hf

def smoothToSchwartz (d : ℕ) : smoothCompact d →ₗ[ℝ] 𝓢(Space d, ℝ) where
  toFun f := f.val.hasCompactSupport.toSchwartzMap f.property
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem smooth_majorant (u : C_c(Space d, ℝ)) :
    ∃ v : smoothCompact d, 0 ≤ v.val + u := by
  have hc : IsCompact (tsupport u) := u.hasCompactSupport
  obtain ⟨R,hR⟩ := hc.exists_bound_of_continuousOn u.continuous.continuousOn
  obtain ⟨b,hb,hk,hp,he⟩ := nonneg_cutoff hc.isBounded
  let v : C_c(Space d, ℝ) := ⟨⟨b,hb.continuous⟩,hk⟩
  refine ⟨|R| • (⟨v,hb⟩ : smoothCompact d),CompactlySupportedContinuousMap.le_def.mpr fun x => ?_⟩
  change 0 ≤ |R| * b x + u x
  by_cases hx : x ∈ tsupport u
  · have h : -u x ≤ |R| := (neg_le_abs (u x)).trans ((hR x hx).trans (le_abs_self R))
    rw [he x hx,mul_one]
    linarith
  · have e : u x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
    rw [e,add_zero]
    exact mul_nonneg (abs_nonneg _) (hp x)

def PositiveOnTests (T : 𝓢(Space d, ℝ) →L[ℝ] ℝ) : Prop :=
  ∀ φ : 𝓢(Space d, ℝ), HasCompactSupport (⇑φ) → (∀ x, 0 ≤ φ x) → 0 ≤ T φ

/-- Riesz extension on the cone of nonnegative continuous functions of
compact support, followed by Riesz–Markov representation. -/
theorem PositiveOnTests.radon (hT : PositiveOnTests T) :
    ∃ μ : Measure (Space d), μ.Regular ∧
      ∀ φ : 𝓢(Space d,ℝ), HasCompactSupport (⇑φ) → T φ = ∫ x, φ x ∂μ := by
  let L : C_c(Space d,ℝ) →ₗ.[ℝ] ℝ :=
    ⟨smoothCompact d,T.toLinearMap.comp (smoothToSchwartz d)⟩
  let _ : PosSMulMono ℝ C_c(Space d,ℝ) :=
    ⟨fun _ ha _ _ huv => CompactlySupportedContinuousMap.le_def.mpr fun x =>
      mul_le_mul_of_nonneg_left (CompactlySupportedContinuousMap.le_def.mp huv x) ha⟩
  let K := PointedCone.positive ℝ C_c(Space d,ℝ)
  have hp : ∀ x : L.domain, (x : C_c(Space d,ℝ)) ∈ K → 0 ≤ L x := by
    intro x hx
    exact hT (smoothToSchwartz d x) x.val.hasCompactSupport
      (CompactlySupportedContinuousMap.le_def.mp ((PointedCone.mem_positive ℝ C_c(Space d,ℝ)).mp hx))
  have hd : ∀ y, ∃ x : L.domain, x.val + y ∈ K := by
    intro y
    obtain ⟨v,hv⟩ := smooth_majorant y
    exact ⟨v,(PointedCone.mem_positive ℝ C_c(Space d,ℝ)).mpr hv⟩
  obtain ⟨g,he,hg⟩ := riesz_extension K L hp hd
  let Λ := PositiveLinearMap.mk₀ g (fun u hu => hg u ((PointedCone.mem_positive ℝ C_c(Space d,ℝ)).mpr hu))
  refine ⟨RealRMK.rieszMeasure Λ,RealRMK.regular_rieszMeasure Λ,fun φ hc => ?_⟩
  let v : C_c(Space d, ℝ) := ⟨⟨φ,φ.continuous⟩,hc⟩
  let w : smoothCompact d := ⟨v,φ.smooth ⊤⟩
  exact (he w).symm.trans (RealRMK.integral_rieszMeasure Λ v).symm

end BJ2026
