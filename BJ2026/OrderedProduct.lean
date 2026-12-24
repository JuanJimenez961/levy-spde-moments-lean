module

public import BJ2026.OrderedFactor
public import BJ2026.AndersonRate

/-!
# The spatial product in the ordered Anderson kernel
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

variable {g : ℝ → Space d → ℝ≥0∞} {L : Dynamics} {q : MarkTuple d n}

structure DensityOf (G : Kernel ℝ (Space d)) (g : ℝ → Space d → ℝ≥0∞) : Prop where
  meas : ∀ r, Measurable (g r)
  law : ∀ r, 0 < r → G r = spatialLaw (g r)

theorem FundamentalModel.density (b : FundamentalModel G L) :
    ∃ g, DensityOf G g := by
  cases b with
  | @heat d _ => exact ⟨fun r y => ‖BJ2026.heat d r y‖ₑ,fun r => (heat_continuous d r).measurable.eNorm,
      fun _ hr => heatG_apply _ hr⟩
  | wave1 => exact ⟨fun r y => ‖WavePLC.greenOne r y‖ₑ,
      fun _ => (greenOne_joint.comp measurable_prodMk_left).eNorm,fun _ hr => waveG1_apply hr⟩
  | wave2 => exact ⟨fun r y => ‖WavePLC.greenTwo r y‖ₑ,
      fun _ => (greenTwo_joint.comp measurable_prodMk_left).eNorm,fun _ hr => waveG2_apply hr⟩

theorem DensityOf.lag_integral (hg : DensityOf G g) {s : ℝ} (hs : s ∈ Ioo 0 a.1)
    {H : Space d → ℝ≥0∞} (hm : Measurable H) :
    (∫⁻ y, H y ∂lag G a s) = ∫⁻ y, g (a.1-s) (a.2-y) * H y := by
  rw [lag_in hs,hg.law _ (sub_pos.mpr hs.2),
    lintegral_map hm (show Measurable (fun y => a.2-y) from measurable_const.sub measurable_id),spatialLaw,
    lintegral_withDensity_eq_lintegral_mul _ (hg.meas _)
      (show Measurable (fun y => H (a.2-y)) from hm.comp (measurable_const.sub measurable_id)),
    ← lintegral_sub_left_eq_self (fun y => g (a.1-s) (a.2-y) * H y) a.2]
  simp only [Pi.mul_apply,sub_sub_cancel]

def nextSpace (v : Fin n → Space d) (x : Space d) (i : Fin n) :=
  Fin.snoc (α := fun _ => Space d) v x i.succ

theorem nextSpace_last (v : Fin (n+1) → Space d) (x : Space d) :
    nextSpace v x (Fin.last n) = x := by rw [nextSpace,Fin.succ_last,Fin.snoc_last]

theorem nextSpace_castSucc (v : Fin (n+1) → Space d) (x : Space d) (i : Fin n) :
    nextSpace v x i.castSucc = nextSpace (v ∘ Fin.castSucc) (v (Fin.last n)) i := by
  rw [nextSpace,← Fin.castSucc_succ,Fin.snoc_castSucc,nextSpace]
  change v i.succ = Fin.snoc (Fin.init v) _ _
  rw [Fin.snoc_init_self]

theorem nextSpace_meas {v : A → Fin n → Space d} {x : A → Space d}
    (hv : Measurable v) (hx : Measurable x) (i : Fin n) :
    Measurable (fun u => nextSpace (v u) (x u) i) := by
  unfold nextSpace
  generalize i.succ = j
  cases j using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact hx
  | cast j => simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply _).comp hv

def orderedProduct (g : ℝ → Space d → ℝ≥0∞) (κ : Space d → ℝ) (q : MarkTuple d n)
    (t : ℝ) (x : Space d) (v : Fin n → Space d) :=
  ∏ i, g (nextTime (stamp ∘ q) t i - stamp (q i)) (nextSpace v x i - v i) *
    ‖κ ((q i).1.2 - v i)‖ₑ

theorem orderedProduct_meas (hg : DensityOf G g) (hk : Measurable κ)
    (q : MarkTuple d n) (t : ℝ) {v : A → Fin n → Space d} {u : A → Space d}
    (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a => orderedProduct g κ q t (u a) (v a)) :=
  Finset.measurable_fun_prod _ fun i _ => ((hg.meas _).comp
    ((nextSpace_meas hv hu i).sub ((measurable_pi_apply i).comp hv))).mul
      (hk.comp (measurable_const.sub ((measurable_pi_apply i).comp hv))).eNorm

theorem orderedProduct_succ (g : ℝ → Space d → ℝ≥0∞) (κ : Space d → ℝ)
    (q : MarkTuple d (n+1)) (t : ℝ) (x : Space d) (v : Fin (n+1) → Space d) :
    orderedProduct g κ q t x v =
      orderedProduct g κ (q ∘ Fin.castSucc) (stamp (q (Fin.last n))) (v (Fin.last n))
        (v ∘ Fin.castSucc) *
      (g (t-stamp (q (Fin.last n))) (x-v (Fin.last n)) *
        ‖κ ((q (Fin.last n)).1.2-v (Fin.last n))‖ₑ) := by
  simp only [orderedProduct,Fin.prod_univ_castSucc,nextTime_castSucc,nextSpace_castSucc,
    nextTime_last,nextSpace_last,Function.comp_apply,Function.comp_assoc]

theorem orderedProduct_integral (hg : DensityOf G g) (hk : Measurable κ) (t : ℝ) (x : Space d)
    (q : MarkTuple d (n+1)) :
    (∫⁻ v, orderedProduct g κ q t x v ∂tensorMeasure volume (n+1)) =
      ∫⁻ y, g (t-stamp (q (Fin.last n))) (x-y) *
        ((∫⁻ v, orderedProduct g κ (q ∘ Fin.castSucc) (stamp (q (Fin.last n)))
          y v ∂tensorMeasure volume n) * ‖κ ((q (Fin.last n)).1.2-y)‖ₑ) := by
  let w := q (Fin.last n)
  let H (p : (Fin n → Space d) × Space d) :=
    orderedProduct g κ (q ∘ Fin.castSucc) (stamp w) p.2 p.1 *
      (g (t-stamp w) (x-p.2) * ‖κ (w.1.2-p.2)‖ₑ)
  have hm : Measurable H :=
    (orderedProduct_meas hg hk _ _ measurable_snd measurable_fst).mul
      (((hg.meas _).comp (measurable_const.sub measurable_snd)).mul
        (hk.comp (measurable_const.sub measurable_snd)).eNorm)
  refine Eq.trans (lintegral_congr (orderedProduct_succ g κ q t x))
    ((tensor_last_outer (m := volume) hm).trans (lintegral_congr fun y => ?_))
  have hv : Measurable (orderedProduct g κ (q ∘ Fin.castSucc) (stamp w) y) :=
    orderedProduct_meas hg hk _ _ measurable_const measurable_id
  dsimp only [H]
  rw [lintegral_mul_const _ hv]
  dsimp only [w]
  ring

variable [IsSFiniteKernel G]

theorem orderedMass_product (hg : DensityOf G g) (hk : Measurable κ) (t : ℝ) (x : Space d)
    (q : MarkTuple d n) (ht : stamp ∘ q ∈ timeSimplex n t) :
    orderedMass G κ n ((t,x),q) =
      ∫⁻ v, orderedProduct g κ q t x v ∂tensorMeasure volume n := by
  induction n generalizing t x with
  | zero => simp [orderedMass,orderedProduct,tensorMeasure]
  | succ n ih =>
    let w := q (Fin.last n)
    obtain ⟨hs,ht⟩ := (timeSimplex_succ (stamp ∘ q) t).mp ht
    have hm : Measurable (fun y => orderedMass G κ n ((stamp w,y),q ∘ Fin.castSucc) *
        ‖κ (w.1.2-y)‖ₑ) :=
      ((orderedMass_meas G hk _).comp
        ((measurable_const.prodMk measurable_id).prodMk measurable_const)).mul
        (hk.comp (measurable_const.sub measurable_id)).eNorm
    rw [orderedMass,orderedProduct_integral hg hk]
    dsimp only
    rw [hg.lag_integral (a := (t,x)) (s := stamp w) hs hm]
    refine lintegral_congr fun y => ?_
    rw [ih (stamp w) y (q ∘ Fin.castSucc) ht]

theorem orderedFn_product (hw : ξ.White) (b : LinearData G κ)
    (hn : ∀ v, 0 ≤ κ v) (hg : DensityOf G g) (η l : ℝ) (n : ℕ) (t : ℝ) (x : Space d) :
    ∀ᵐ q ∂tensorMeasure ξ.intensity n, pt (orderedFn G κ η l n) (t,x) q =
      (timeSimplex n t).indicator (fun _ => η * l^n * (∏ i, (q i).2) *
        (∫⁻ v, orderedProduct g κ q t x v ∂tensorMeasure volume n).toReal) (stamp ∘ q) := by
  filter_upwards [ordered_factor_ae hw b hn η l n (t,x)] with q hq
  by_cases ht : stamp ∘ q ∈ timeSimplex n t
  · rw [indicator_of_mem ht,← orderedMass_product hg b.meas _ _ q ht]
    exact hq.1
  · rw [indicator_of_notMem ht]
    exact not_ne_iff.mp fun h => ht (orderedFn_support h)

omit [IsSFiniteKernel G] in
theorem FundamentalModel.real_density (b : FundamentalModel G L) :
    ∃ g : ℝ → Space d → ℝ, (∀ r y, 0 ≤ g r y) ∧
      DensityOf G (fun r y => ENNReal.ofReal (g r y)) := by
  cases b with
  | @heat d _ =>
    refine ⟨fun r y => ‖BJ2026.heat d r y‖,fun _ _ => norm_nonneg _,fun r =>
      (heat_continuous d r).measurable.norm.ennreal_ofReal,fun r hr => ?_⟩
    simp only [ofReal_norm,heatG_apply d hr]
  | wave1 =>
    refine ⟨fun r y => ‖WavePLC.greenOne r y‖,fun _ _ => norm_nonneg _,fun _ =>
      (greenOne_joint.comp measurable_prodMk_left).norm.ennreal_ofReal,fun r hr => ?_⟩
    simp only [ofReal_norm,waveG1_apply hr]
  | wave2 =>
    refine ⟨fun r y => ‖WavePLC.greenTwo r y‖,fun _ _ => norm_nonneg _,fun _ =>
      (greenTwo_joint.comp measurable_prodMk_left).norm.ennreal_ofReal,fun r hr => ?_⟩
    simp only [ofReal_norm,waveG2_apply hr]

omit [IsSFiniteKernel G] in
theorem orderedProduct_real {g : ℝ → Space d → ℝ} (hg : ∀ r y, 0 ≤ g r y)
    (hd : DensityOf G (fun r y => ENNReal.ofReal (g r y))) (hk : Measurable κ)
    (hn : ∀ v, 0 ≤ κ v) (q : MarkTuple d n) (t : ℝ) (x : Space d) :
    (∫⁻ v, orderedProduct (fun r y => ENNReal.ofReal (g r y)) κ q t x v
        ∂tensorMeasure volume n).toReal =
      ∫ v, ∏ i, g (nextTime (stamp ∘ q) t i - stamp (q i)) (nextSpace v x i - v i) *
        κ ((q i).1.2-v i) ∂tensorMeasure volume n := by
  have hm := orderedProduct_meas hd hk q t (measurable_const (a := x)) measurable_id
  simp only [id_eq] at hm
  have hf (v : Fin n → Space d) : orderedProduct (fun r y => ENNReal.ofReal (g r y))
      κ q t x v ≠ ∞ :=
    ENNReal.prod_ne_top (fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top)
  rw [← integral_toReal hm.aemeasurable (ae_of_all _ fun v => (hf v).lt_top)]
  exact integral_congr_ae (ae_of_all _ fun v => by
    simp only [orderedProduct,ENNReal.toReal_prod,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (hg _ _),Real.eNorm_of_nonneg (hn _),ENNReal.toReal_ofReal (hn _)])

open scoped Classical in
theorem orderedFn_integral (hw : ξ.White) (b : LinearData G κ) (hn : ∀ v, 0 ≤ κ v)
    {g : ℝ → Space d → ℝ} (hg : ∀ r y, 0 ≤ g r y)
    (hd : DensityOf G (fun r y => ENNReal.ofReal (g r y)))
    (η l : ℝ) (n : ℕ) (t : ℝ) (x : Space d) :
    ∀ᵐ q ∂tensorMeasure ξ.intensity n, pt (orderedFn G κ η l n) (t,x) q =
      if stamp ∘ q ∈ timeSimplex n t then
        η * l^n * (∏ i, (q i).2) *
        ∫ v, ∏ i, g (nextTime (stamp ∘ q) t i - stamp (q i)) (nextSpace v x i - v i) *
          κ ((q i).1.2-v i) ∂tensorMeasure volume n
      else 0 := by
  filter_upwards [orderedFn_product hw b hn hd η l n t x] with q hq
  rw [hq,orderedProduct_real hg hd b.meas hn]
  rfl

theorem orderedMass_finite (hw : ξ.White) (b : LinearData G κ) (hn : ∀ v, 0 ≤ κ v)
    (n : ℕ) (a : ST d) :
    ∀ᵐ q ∂tensorMeasure ξ.intensity n, orderedMass G κ n (a,q) ≠ ∞ := by
  let _ := ξ.sigmaFinite
  have hm : ∀ᵐ w ∂ξ.intensity, w.2 ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae (show ∀ᵐ z ∂ξ.ν, z ≠ 0 from
      ae_iff.mpr (by simpa using ξ.noZero))
  have hh : ∀ᵐ q ∂tensorMeasure ξ.intensity n, ∀ i, (q i).2 ≠ 0 :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval (fun _ => ξ.intensity) i).ae hm
  filter_upwards [ordered_factor_ae hw b hn 1 1 n a,hh] with q hq hq'
  have hs : orderedScalar 1 1 q ≠ 0 := by
    simpa only [orderedScalar,one_pow,one_mul] using Finset.prod_ne_zero_iff.mpr
      (fun i (_ : i ∈ Finset.univ) => hq' i)
  intro ht
  exact eNorm_ne_top (hq.2.trans (by rw [ht,ENNReal.mul_top (by simpa using hs)]))

theorem orderedProduct_integrable (hw : ξ.White) (b : LinearData G κ) (hn : ∀ v, 0 ≤ κ v)
    (hg : DensityOf G g) (n : ℕ) (t : ℝ) (x : Space d) :
    ∀ᵐ q ∂tensorMeasure ξ.intensity n, stamp ∘ q ∈ timeSimplex n t →
      Integrable (fun v => (orderedProduct g κ q t x v).toReal) (tensorMeasure volume n) := by
  filter_upwards [orderedMass_finite hw b hn n (t,x)] with q hq
  intro ht
  rw [orderedMass_product hg b.meas t x q ht] at hq
  have hm : Measurable (orderedProduct g κ q t x) :=
    orderedProduct_meas hg b.meas q t measurable_const measurable_id
  refine ⟨hm.ennreal_toReal.aestronglyMeasurable,(hasFiniteIntegral_def _ _).mpr ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun v => ?_) hq.lt_top
  rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

end BJ2026
