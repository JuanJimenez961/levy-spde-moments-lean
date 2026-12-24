module

public import BJ2026.OrderedMass

/-!
# The spatial factor of the ordered chaos kernel, up to intensity-null sets
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
    {n : ℕ} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)} {η l : ℝ} {a : ST d}
    {Z : LevyIntegration.Field d Ω} {e : Equation}
variable {A : Type*} [MeasurableSpace A] {Q : Measure A} [SigmaFinite Q]
    {Y : LevyIntegration.Field d A} {h : Space d → ℂ} {x y : Space d} {t β : ℝ}

theorem tensor_last_ae {R : (Fin n → A) → A → Prop}
    (hm : MeasurableSet {p : (Fin n → A) × A | R p.1 p.2})
    (hr : ∀ᵐ z ∂Q, ∀ᵐ x ∂tensorMeasure Q n, R x z) :
    ∀ᵐ q ∂tensorMeasure Q (n+1), R (q ∘ Fin.castSucc) (q (Fin.last n)) := by
  have he : ∀ᵐ p ∂(tensorMeasure Q n).prod Q, R p.1 p.2 :=
    (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr hr)
  filter_upwards [(splitLast_mp Q n).quasiMeasurePreserving.ae he] with q hq
  simpa only [splitLast_apply] using hq

theorem Plus.finite_sections {S : Kernel ℝ (Space d)} [IsSFiniteKernel S] (H : Plus Q S κ Y) :
    ∀ᵐ z ∂base d, ∀ᵐ q ∂Q, liftMass S κ Y (z,q) ≠ ∞ := by
  filter_upwards [H.mass_ae] with z hz
  have hm : Measurable (fun q => liftMass S κ Y (z,q) ^ (2:ℝ)) :=
    ((liftMass_meas S H.kernel H.meas).comp measurable_prodMk_left).pow_const _
  exact (ae_lt_top hm hz).mono fun _ h e => h.ne (by rw [e,ENNReal.top_rpow_of_pos zero_lt_two])

variable [IsSFiniteKernel G]

def orderedSection (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) (a : ST d)
    (q : MarkTuple d n) (w : Mark d) :=
  ∫⁻ y, orderedMass G κ n ((stamp w,y),q) * ‖κ (w.1.2-y)‖ₑ ∂lag G a (stamp w)

theorem orderedSection_meas (b : LinearData G κ) (a : ST d) :
    Measurable (fun p : MarkTuple d n × Mark d => orderedSection G κ a p.1 p.2) := by
  have he (p : MarkTuple d n × Mark d) :
      orderedSection G κ a p.1 p.2 = orderedMass G κ (n+1) (a,(splitLast _ n).symm p) := by
    have hs := (splitLast (Mark d) n).apply_symm_apply p
    rw [splitLast_apply] at hs
    rw [orderedMass]
    dsimp only
    have hf := congrArg Prod.fst hs
    have hl := congrArg Prod.snd hs
    dsimp only at hf hl
    rw [hf,hl]
    rfl
  simp_rw [he]
  exact (orderedMass_meas G b.meas _).comp
    (measurable_const.prodMk (splitLast _ n).symm.measurable)

theorem ordered_section_factor (hw : ξ.White) (b : LinearData G κ) (hn : ∀ v, 0 ≤ κ v)
    (η l : ℝ) (n : ℕ) (a : ST d)
    (ih : ∀ u : ST d, ∀ᵐ q ∂tensorMeasure ξ.intensity n,
      SignedFactor (orderedScalar η l q) (orderedMass G κ n (u,q))
        (orderedFn G κ η l n (u,q))) :
    ∀ᵐ w ∂ξ.intensity, ∀ᵐ q ∂tensorMeasure ξ.intensity n,
      SignedFactor (l*w.2 * orderedScalar η l q) (orderedSection G κ a q w)
        (nextField G κ l (orderedFn G κ η l n) a (q,w)) := by
  have hy := orderedFn_meas G b.meas η l n
  have hh := orderedMass_meas G b.meas n
  have hs := (lag_plus_sigma b hy (orderedFn_bound hw b η l n) a).finite_sections
  let _ := ξ.sigmaFinite
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := ξ.ν)).ae hs] with w hw'
  have he : ∀ᵐ q ∂tensorMeasure ξ.intensity n, ∀ᵐ y ∂lag G a (stamp w),
      SignedFactor (orderedScalar η l q) (orderedMass G κ n ((stamp w,y),q))
        (orderedFn G κ η l n ((stamp w,y),q)) := by
    have hm : Measurable (fun p : MarkTuple d n × Space d => ((stamp w,p.2),p.1)) :=
      (measurable_const.prodMk measurable_snd).prodMk measurable_fst
    rw [Measure.ae_ae_comm (p := fun q y =>
      SignedFactor (orderedScalar η l q) (orderedMass G κ n ((stamp w,y),q))
        (orderedFn G κ η l n ((stamp w,y),q)))
      (signedFactor_meas ((orderedScalar_meas η l).comp measurable_fst) (hh.comp hm) (hy.comp hm))]
    exact ae_of_all _ fun y => ih (stamp w,y)
  filter_upwards [he,hw'] with q hq hq'
  rw [nextField_eq]
  apply SignedFactor.scale
  have hm : Measurable (fun y => orderedMass G κ n ((stamp w,y),q) * ‖κ (w.1.2-y)‖ₑ) :=
    (hh.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)).mul
      (b.meas.comp (measurable_const.sub measurable_id)).eNorm
  exact signedFactor_integral hm hq' (hq.mono fun _ hy => hy.kernel (hn _))

theorem ordered_factor_ae (hw : ξ.White) (b : LinearData G κ) (hn : ∀ v, 0 ≤ κ v)
    (η l : ℝ) (n : ℕ) (a : ST d) :
    ∀ᵐ q ∂tensorMeasure ξ.intensity n, SignedFactor (orderedScalar η l q)
      (orderedMass G κ n (a,q)) (orderedFn G κ η l n (a,q)) := by
  induction n generalizing a with
  | zero => simp [orderedScalar,orderedMass,orderedFn,SignedFactor]
  | succ n ih =>
    have hs := ordered_section_factor hw b hn η l n a ih
    have hm := (nextField_joint (G := G) b.meas (orderedFn_meas G b.meas η l n) l).comp
      (measurable_prodMk_left (x := a))
    have hq := tensor_last_ae (signedFactor_meas
      ((measurable_const.mul measurable_snd.snd).mul ((orderedScalar_meas η l).comp measurable_fst))
      (orderedSection_meas b a) hm) hs
    filter_upwards [hq] with q hq
    simp only [orderedScalar_succ,orderedFn,splitLast_apply]
    exact hq

end BJ2026
