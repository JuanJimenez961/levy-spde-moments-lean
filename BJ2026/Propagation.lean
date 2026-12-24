module

public import BJ2026.TwoPoint

/-!
# The deterministic recursion for the two-point kernels
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

variable {d : ℕ} {κ : Space d → ℝ} {G : Kernel ℝ (Space d)}
    {t s : ℝ} {x y r : Space d} {A B : ℝ → Space d → ℝ≥0∞}
    {C c : ℝ≥0∞}

/-- One spatial step at a fixed lag, allowing the autocorrelation to be infinite. -/
def spatialStep (μ : Measure (Space d)) (κ : Space d → ℝ) (F : Space d → ℝ≥0∞)
    (r : Space d) :=
  ∫⁻ v, ∫⁻ w, F (r-v+w) * auto κ (r-v+w) ∂μ ∂μ

def propagate (G : Kernel ℝ (Space d)) (κ : Space d → ℝ)
    (A : ℝ → Space d → ℝ≥0∞) (t : ℝ) (r : Space d) :=
  ∫⁻ s, spatialStep (G (t-s)) κ (A s) r ∂during t

def iteratePair (G : Kernel ℝ (Space d)) (κ : Space d → ℝ) :
    ℕ → ℝ → Space d → ℝ≥0∞
  | 0 => fun _ _ => 1
  | n+1 => propagate G κ (iteratePair G κ n)

theorem spatialStep_map {μ : Measure (Space d)} [SFinite μ] {F : Space d → ℝ≥0∞}
    (hk : Measurable κ) (hf : Measurable F) (x y : Space d) :
    (∫⁻ u, ∫⁻ v, F (u-v) * auto κ (u-v) ∂μ.map (y-·) ∂μ.map (x-·)) =
      spatialStep μ κ F (x-y) := by
  have h : Measurable (fun q : Space d × Space d => F (q.1-q.2) * auto κ (q.1-q.2)) :=
    (hf.mul (auto_meas hk)).comp (measurable_fst.sub measurable_snd)
  have ha (x : Space d) : Measurable (x-·) := measurable_const.sub measurable_id
  rw [lintegral_map h.lintegral_prod_right' (ha x)]
  refine lintegral_congr fun u => ?_
  have h' : Measurable (fun v => F (x-u-v)*auto κ (x-u-v)) := h.comp measurable_prodMk_left
  rw [lintegral_map h' (ha y)]
  refine lintegral_congr fun v => ?_
  rw [show x-u-(y-v) = x-y-u+v by abel]

theorem pairIntegral_lag [IsSFiniteKernel G] (hk : Measurable κ)
    (ha : ∀ s, Measurable (A s)) (t : ℝ) (x y : Space d) :
    pairIntegral (lag G (t,x)) (lag G (t,y)) κ (fun s u v => A s (u-v)) =
      propagate G κ A t (x-y) := by
  rw [pairIntegral,propagate,← during_restrict,← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun s => ?_
  by_cases h : s ∈ Ioo 0 t
  · rw [indicator_of_mem h,lag_in (a := (t,x)) h,lag_in (a := (t,y)) h]
    exact spatialStep_map hk (ha s) x y
  · simp only [indicator_of_notMem h,lag_out (a := (t,x)) h,lintegral_zero_measure]

variable [IsSFiniteKernel G]

theorem spatialStep_meas {I : Type*} [MeasurableSpace I] {b f : I → ℝ} {g : I → Space d}
    (hk : Measurable κ) (ha : Measurable (Function.uncurry A)) (hb : Measurable b)
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun i => spatialStep (G (b i)) κ (A (f i)) (g i) := by
  let q (z : (I × Space d) × Space d) := g z.1.1 - z.1.2 + z.2
  have hq : Measurable q :=
    ((hg.comp measurable_fst.fst).sub measurable_fst.snd).add measurable_snd
  have h : Measurable (fun z => A (f z.1.1) (q z) * auto κ (q z)) :=
    (ha.comp ((hf.comp measurable_fst.fst).prodMk hq)).mul ((auto_meas hk).comp hq)
  exact (h.lintegral_kernel_prod_right' (κ := G.comap (b ∘ Prod.fst)
    (hb.comp measurable_fst))).lintegral_kernel_prod_right' (κ := G.comap b hb)

theorem propagate_meas (hk : Measurable κ) (ha : Measurable (Function.uncurry A)) :
    Measurable (Function.uncurry (propagate G κ A)) := by
  have h : Measurable (fun z : ST d × ℝ => spatialStep (G (z.1.1-z.2)) κ (A z.2) z.1.2) :=
    spatialStep_meas hk ha (measurable_fst.fst.sub measurable_snd) measurable_snd measurable_fst.snd
  have h' : Measurable (fun z : ST d × ℝ => if z.2 < z.1.1 then
      spatialStep (G (z.1.1-z.2)) κ (A z.2) z.1.2 else 0) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst.fst) h measurable_const
  convert h'.lintegral_prod_right' (ν := dt) using 1
  symm
  funext z
  change (∫⁻ s, if s < z.1 then spatialStep (G (z.1-s)) κ (A s) z.2 else 0 ∂dt) =
    propagate G κ A z.1 z.2
  rw [propagate,← during_restrict,← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr_ae ?_
  filter_upwards [show ∀ᵐ s ∂dt, s ∈ Ioi 0 from ae_restrict_mem measurableSet_Ioi] with s hs
  simp only [indicator,mem_Ioo,show 0 < s from hs,true_and]

theorem iteratePair_meas (G : Kernel ℝ (Space d)) [IsSFiniteKernel G] (hk : Measurable κ)
    (j : ℕ) : Measurable (Function.uncurry (iteratePair G κ j)) := by
  induction j with
  | zero => exact measurable_const
  | succ n ih => exact propagate_meas hk ih

end BJ2026
