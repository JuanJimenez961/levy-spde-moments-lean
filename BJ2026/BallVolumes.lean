module

public import BJ2026.WaveDifferentiation

/-!
# Volume and surface area constants for spherical means
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open FourierTransform SchwartzMap Metric
open scoped RealInnerProductSpace ComplexConjugate Topology Real
variable {d n : ℕ} {t s a b r : ℝ} {f g : ℝ → ℂ} {φ : 𝓢(Space d,ℂ)}
  {x : Space d} {u : Space d → ℂ} {k : Space d → ℝ}

def ballVolume (d : ℕ) : ℝ := √π ^ d / Real.Gamma ((d:ℝ)/2+1)

def sphereArea (d : ℕ) := (volume : Measure (Space d)).toSphere.real univ

theorem ballVolume_pos (d : ℕ) : 0 < ballVolume d :=
  div_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))

theorem ball_volume (hd : 0 < d) (ht : 0 ≤ t) :
    volume.real (ball (0 : Space d) t) = t^d * ballVolume d := by
  let _ : NeZero d := ⟨hd.ne'⟩
  rw [measureReal_def,EuclideanSpace.volume_ball,Fintype.card_fin,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal ht]
  exact congrArg (t^d * ·) (ENNReal.toReal_ofReal (ballVolume_pos d).le)

theorem ballVolume_rec (d : ℕ) :
    ((d:ℝ)+2) * ballVolume (d+2) = 2*π * ballVolume d := by
  rw [ballVolume,ballVolume,pow_add,Real.sq_sqrt Real.pi_pos.le]
  push_cast
  rw [show ((d:ℝ)+2)/2 = (d:ℝ)/2+1 by ring,
    Real.Gamma_add_one (by positivity : (d:ℝ)/2+1 ≠ 0)]
  have hp : 0 < Real.Gamma ((d:ℝ)/2+1) := Real.Gamma_pos_of_pos (by positivity)
  field_simp

theorem sphereArea_eq (hd : 0 < d) : sphereArea d = (d:ℝ) * ballVolume d := by
  rw [sphereArea,Measure.toSphere_real_apply_univ,finrank_euclideanSpace_fin,
    ball_volume hd zero_le_one,one_pow,one_mul]

theorem sphereArea_pos (hd : 0 < d) : 0 < sphereArea d := by
  rw [sphereArea_eq hd]
  exact mul_pos (by positivity) (ballVolume_pos _)

theorem sphereArea_succ (d : ℕ) : sphereArea (d+2) = 2*π * ballVolume d := by
  rw [sphereArea_eq (by omega : 0 < d+2)]
  push_cast
  exact ballVolume_rec d

def chordConstant (n : ℕ) := ballVolume (2*n) / ballVolume (2*n+1)

theorem chordConstant_odd (n : ℕ) :
    (sphereArea (2*n+3))⁻¹ * (ballVolume (2*n+2) * (2*((n:ℝ)+1))) =
      chordConstant n := by
  rw [chordConstant,sphereArea_succ (2*n+1),show 2*((n:ℝ)+1) = ((2*n:ℕ):ℝ)+2 by
    push_cast; ring,mul_comm (ballVolume _),ballVolume_rec,inv_mul_eq_div]
  field_simp

theorem chordConstant_even (n : ℕ) :
    2 / sphereArea (2*n+3) * (π * ballVolume (2*n)) = chordConstant n := by
  rw [chordConstant,sphereArea_succ (2*n+1)]
  field_simp

end BJ2026
