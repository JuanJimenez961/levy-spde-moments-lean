module

public import BJ2026.CellEnergy

/-!
# Lemma 3.1 and the elementary-field completion for a random weight

Take the closed linear span in the image space. The vanishing of every
dual pairing on rectangles implies vanishing on all predictable cells,
then on every integrable multiple.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set LevyIntegration LevyIntegration.Noise
open scoped ENNReal NNReal
noncomputable section
namespace BJ2026

open scoped RealInnerProductSpace
variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {Z H : LevyIntegration.Field d Ω} {κ : Space d → ℝ}
    {S : Kernel ℝ (Space d)} [IsSFiniteKernel S]

open MeasurableSpace

def CellDomain (ξ : Noise d P) (κ : Space d → ℝ) (Z : LevyIntegration.Field d Ω) :=
  ∀ B ∈ cells ξ, Plus P (spaceVolume d) κ (B.indicator Z)

def CellDomain.generator (h : CellDomain ξ κ Z) (B : ↥(cells ξ)) : WhiteL2 d P :=
  (h B.val B.property).vec

def CellDomain.completion (h : CellDomain ξ κ Z) := closedSpan h.generator

omit m in
theorem dual_indicator (B : Set (ST d × Ω)) (Y : LevyIntegration.Field d Ω) :
    dualForm κ (B.indicator Z) Y = (source ⁻¹' B).indicator (dualForm κ Z Y) := by
  funext p
  by_cases h : source p ∈ B
  · rw [indicator_of_mem (show p ∈ source ⁻¹' B from h)]
    change B.indicator Z (source p) * _ * _ = Z (source p) * _ * _
    rw [indicator_of_mem h]
  rw [indicator_of_notMem (show p ∉ source ⁻¹' B from h)]
  change B.indicator Z (source p) * _ * _ = 0
  rw [indicator_of_notMem h,zero_mul,zero_mul]

theorem source_meas : Measurable (source (d := d) (Ω := Ω)) :=
  (measurable_fst.fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd

theorem source_pos [SFinite P] : ∀ᵐ p ∂testVolume d P, 0 < (source p).1.1 :=
  Measure.quasiMeasurePreserving_fst.ae
    (Measure.quasiMeasurePreserving_fst.ae (base_positive d))

theorem source_cover [SFinite P] :
    ∀ᵐ p ∂testVolume d P, ∃ n, p ∈ source ⁻¹' cellWindow d Ω n := by
  filter_upwards [source_pos] with p hp
  obtain ⟨n,hn⟩ := exists_nat_ge (max p.1.1.1 ‖p.2‖)
  refine ⟨n,⟨⟨Real.toNNReal_pos.mpr hp,?_⟩,mem_univ _⟩,?_⟩
  · change p.1.1.1.toNNReal ≤ n
    rw [Real.toNNReal_le_iff_le_coe,NNReal.coe_natCast]
    exact (le_max_left _ _).trans hn
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (le_max_right _ _).trans hn

theorem CellDomain.density (h : CellDomain ξ κ Z) (hh : ξ.Predictable H)
    (ha : Plus P (spaceVolume d) κ (H * Z)) : ha.vec ∈ h.completion := by
  let _ := ξ.isProbability
  apply closedSpan_test
  intro Y hY
  obtain ⟨H',hm',he⟩ := cells_rep hh
  let C := preimage (source (d := d) (Ω := Ω)) '' cells ξ
  have hg : generateFrom C ≤ (inferInstance : MeasurableSpace (TestPoint d Ω)) := by
    change generateFrom (preimage source '' cells ξ) ≤ _
    rw [← comap_generateFrom]
    exact measurable_iff_comap_le.mp (source_meas.mono le_rfl (cells_meas ξ))
  have hu : Measurable[generateFrom C] (H' ∘ source) := by
    rw [show generateFrom C = (generateFrom (cells ξ)).comap source by rw [comap_generateFrom]]
    exact hm'.comp (measurable_iff_comap_le.mpr le_rfl)
  have ht : ∀ A ∈ C, IntegrableOn (dualForm κ Z Y) A (testVolume d P) ∧
      (∫ p in A, dualForm κ Z Y p ∂testVolume d P) = 0 := by
    rintro _ ⟨B,hb,rfl⟩
    have hm := (cells_meas ξ _ (measurableSet_generateFrom hb)).preimage source_meas
    rw [← integrable_indicator_iff hm,← integral_indicator hm,← dual_indicator]
    exact ⟨dualForm_int (h _ hb) Y,(dualForm_eq (h _ hb) Y).trans (hY ⟨B,hb⟩)⟩
  have e : dualForm κ (H * Z) Y =ᵐ[testVolume d P]
      fun p => (H' ∘ source) p * dualForm κ Z Y p := by
    filter_upwards [source_pos] with p hp
    rw [Function.comp_apply,he _ hp]
    simp only [dualForm,liftIntegrand,Pi.mul_apply,source,mul_assoc]
  rw [← dualForm_eq ha Y,integral_congr_ae e]
  exact local_weight_zero (W := fun n => source ⁻¹' cellWindow d Ω n)
    hg ((cells_pi ξ).comap source) (fun n => ⟨_,cellWindow_mem ξ n,rfl⟩)
    (fun _ _ hn => preimage_mono (cellWindow_mono d Ω hn)) source_cover ht hu
    ((dualForm_int ha Y).congr e)

theorem cellDomain_of_envelope (ξ : Noise d P) (hk : Measurable κ) (hf : SpatialFinite κ)
    (hz : Measurable Z) {C : ℝ≥0∞} (hC : C ≠ ∞) (he : Envelope P 2 Z (fun _ => C)) :
    CellDomain ξ κ Z := fun _ h => plus_cell ξ hk hf hz hC he h

theorem ordinary_cells (ξ : Noise d P) (hk : Measurable κ) (hf : SpatialFinite κ) :
    CellDomain ξ κ (fun _ => 1) := by
  let _ := ξ.isProbability
  apply cellDomain_of_envelope ξ hk hf measurable_const (C := 1) ENNReal.one_ne_top
  exact ae_of_all _ fun _ _ => by simp [moment]

theorem coloredDensity (hf : SpatialFinite κ) (hh : ξ.Predictable H)
    (a : Plus P (spaceVolume d) κ H) :
    a.vec ∈ (ordinary_cells ξ a.kernel hf).completion := by
  have he : H * (fun _ => (1:ℝ) : LevyIntegration.Field d Ω) = H := mul_one _
  have hb : Plus P (spaceVolume d) κ (H * (fun _ => 1)) := he.symm ▸ a
  have hm := (ordinary_cells ξ a.kernel hf).density hh hb
  have hq : hb.vec = a.vec := by
    apply Lp.ext
    exact hb.memLp.coeFn_toLp.trans ((EventuallyEq.of_eq (congrArg (lift (spaceVolume d) κ)
      he)).trans a.memLp.coeFn_toLp.symm)
  rwa [hq] at hm

end BJ2026
