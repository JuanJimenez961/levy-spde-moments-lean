module

public import BJ2026.SliceLift

/-!
# Continuity at zero of the stationary random field and its integral
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace Topology
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Space d → ℝ} {μ : Measure (Space d)} [SFinite μ] {Z B Y : Space d → Ω → ℝ}
    {g : Space d → ℝ}

def spaceShift (Z : Space d → Ω → ℝ) (v y : Space d) := Z (y+v)

omit [IsProbabilityMeasure P] in
theorem Stationary.shift (a : Stationary P Z g) (v) : Stationary P (spaceShift Z v) g := by
  refine ⟨a.meas.comp ((measurable_fst.add measurable_const).prodMk measurable_snd),
    fun _ => a.sq _,fun y z => ?_⟩
  simpa only [spaceShift,add_sub_add_right_eq_sub] using a.eq (y+v) (z+v)

theorem Stationary.slice (a : Stationary P Z g) (hk : Measurable κ)
    (hs : slicePower μ κ ≠ ∞) : SlicePlus P μ κ Z :=
  .of_bound hk a.meas (fun y => (a.moment y).le) ENNReal.ofReal_ne_top hs

omit [IsProbabilityMeasure P] in
theorem Stationary.increment (a : Stationary P Z g) (v y : Space d) :
    BJ2026.moment P 2 (Z (y+v)-Z y) = ENNReal.ofReal (2*(g 0 - g v)) := by
  have h₁ := a.sq (y+v)
  have h₂ := a.sq y
  have h₃ := h₁.integrable_mul h₂
  have he : (∫ ω, (Z (y+v) ω-Z y ω)^2 ∂P) = 2*(g 0 - g v) := by
    simp_rw [show ∀ x y : ℝ, (x-y)^2 = x*x+y*y-2*(x*y) from fun x y => by ring]
    have hx (u : Space d) : Integrable (fun ω => Z u ω * Z u ω) P := (a.sq u).integrable_mul (a.sq u)
    have hu : Integrable (fun ω => Z (y+v) ω * Z (y+v) ω + Z y ω * Z y ω) P := (hx _).add (hx _)
    have hv : Integrable (fun ω => 2 * (Z (y+v) ω * Z y ω)) P := h₃.const_mul _
    rw [integral_sub hu hv,integral_add (hx _) (hx _),integral_const_mul,
      a.eq,a.eq,a.eq,sub_self,sub_self,add_sub_cancel_left]
    ring
  have hi : Integrable (fun ω => (Z (y+v) ω-Z y ω)^2) P := (h₁.sub h₂).integrable_sq
  rw [← he,ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ => sq_nonneg _)]
  exact (lintegral_congr fun ω => square_to_enorm _).symm

theorem Stationary.shift_le (a : Stationary P Z g) (hk : Measurable κ)
    (hs : slicePower μ κ ≠ ∞) (v : Space d) :
    BJ2026.moment (volume.prod P) 2 (sliceLift μ κ (spaceShift Z v) - sliceLift μ κ Z) ≤
      ENNReal.ofReal (2*(g 0-g v)) * slicePower μ κ := by
  refine le_trans ?_ (sliceMass_energy (P := P) (Z := spaceShift Z v - Z) hk ((a.shift v).meas.sub a.meas)
    (fun y => (a.increment v y).le))
  apply lintegral_mono_ae
  filter_upwards [((a.shift v).slice hk hs).absolute,(a.slice hk hs).absolute] with p hp hq
  rw [Pi.sub_apply,sliceLift,sliceLift,← integral_sub hp hq]
  apply ENNReal.rpow_le_rpow _ (by norm_num : (0:ℝ) ≤ 2)
  refine le_trans (eNorm_integral_le_lintegral_eNorm _) (lintegral_mono fun y => ?_)
  simp only [sliceIntegrand,Pi.sub_apply,sub_mul]
  exact le_rfl

theorem Stationary.shift_lift (a : Stationary P Z g) (hk : Measurable κ)
    (hs : slicePower μ κ ≠ ∞) :
    Tendsto (fun v => ((a.shift v).slice hk hs).vec) (𝓝 0) (𝓝 (a.slice hk hs).vec) := by
  apply tendsto_toLp (fun v => ((a.shift v).slice hk hs).sq) (a.slice hk hs).sq
  have ht : Tendsto (fun v => ENNReal.ofReal (2*(g 0-g v))) (𝓝 0) (𝓝 0) := by
    simpa only [sub_self,mul_zero,ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (((tendsto_const_nhds (x := g 0)).sub a.at_zero.tendsto).const_mul 2)
  have hu := ENNReal.Tendsto.mul_const ht (Or.inr hs)
  rw [zero_mul] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => bot_le)
    (a.shift_le hk hs)

end BJ2026
