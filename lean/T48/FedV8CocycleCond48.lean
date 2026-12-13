import FedV8.FedV8CocycleSlice

/-!
Corollary `cor:singular` of the paper: the corollary's own step `hCond` of
`FedV8CocycleSlice`, proved. A nonzero finite `𝒟`-invariant measure `η ≪ ν = m × θ` gives a measurable family
of fibre probabilities, with no mass on any line through 0, equivariant under the projective derivative over an
invariant set of positive measure ("Its normalized conditional probabilities on {w > 0} are nonatomic and
equivariant", l.819).

Construction: `g = dη/dν`, `w x = ∫ g(x,·) dθ`, `ξ x = w(x)⁻¹ · g(x,·) θ`. Then `ξ x ≪ θ` for every `x`, so
`θnolines` gives the line condition; `η = η₁ ⊗ ξ` with `η₁ = m·w` the base marginal; pushing forward by `𝒟` gives
`η = η₁ ⊗ ξ'` with `ξ' y = (ξ (f⁻¹ y))_* projAct`, and uniqueness of disintegration
(`ProbabilityTheory.eq_condKernel_of_measure_eq_compProd`) gives `ξ = ξ'` `η₁`-a.e. The set `{0 < w < ∞}` is
invariant up to null sets (the fibre masses match), and is replaced by an exactly invariant set.
`cor_singular_from_cited` is the corollary from `lem:projectivemetric` and `prop:nometric` alone.
-/

namespace FedV8CocycleCond48

open MeasureTheory Measure ProbabilityTheory FedV8CocycleSlice
open scoped ENNReal

variable {M : Type*} [MeasurableSpace M]

theorem projAct_measurable (B : Matrix (Fin 2) (Fin 2) ℝ) : Measurable (projAct B) := by
  unfold projAct
  have hc : Continuous fun v : V => B.mulVec v := Continuous.matrix_mulVec continuous_const continuous_id
  first
  | fun_prop
  | exact ((continuous_norm.measurable).div hc.norm.measurable).smul hc.measurable

theorem inv_mul_self_le_one (a : ℝ≥0∞) : a⁻¹ * a ≤ 1 := by
  rcases eq_or_ne a 0 with h | h
  · simp [h]
  rcases eq_or_ne a ⊤ with h' | h'
  · simp [h']
  rw [ENNReal.inv_mul_cancel h h']

theorem pos_lt_top_of_inv_mul_eq_one {a : ℝ≥0∞} (h : a⁻¹ * a = 1) : 0 < a ∧ a < ⊤ := by
  refine ⟨pos_iff_ne_zero.mpr ?_, lt_top_iff_ne_top.mpr ?_⟩ <;> rintro rfl <;> simp at h

theorem meas_sec (κ : Kernel M V) [IsSFiniteKernel κ] {t : Set (M × V)} (ht : MeasurableSet t) :
    Measurable fun a => κ a (Prod.mk a ⁻¹' t) := by
  first
  | exact κ.measurable_kernel_prodMk_left ht
  | exact Kernel.measurable_kernel_prod_mk_left ht

theorem meas_mk (x : M) {t : Set (M × V)} (ht : MeasurableSet t) : MeasurableSet (Prod.mk x ⁻¹' t) := by
  first
  | exact measurable_prodMk_left ht
  | exact measurable_prod_mk_left ht

section
variable (S : Setting M) (η : Measure (M × V))

/-- The density `g = dη/dν`. -/
noncomputable def dens : M × V → ℝ≥0∞ := η.rnDeriv (S.m.prod S.θ)

/-- The fibre mass `w x = ∫ g(x,·) dθ`. -/
noncomputable def wt (x : M) : ℝ≥0∞ := ∫⁻ v, dens S η (x, v) ∂S.θ

/-- The normalized fibre measure `ξ x = w(x)⁻¹ · g(x,·) θ`. -/
noncomputable def fib (x : M) : Measure V := (wt S η x)⁻¹ • S.θ.withDensity (fun v => dens S η (x, v))

/-- The set `{0 < w < ∞}`. -/
def goodSet : Set M := {x | 0 < wt S η x ∧ wt S η x < ⊤}

theorem mem_goodSet {x : M} : x ∈ goodSet S η ↔ 0 < wt S η x ∧ wt S η x < ⊤ := Iff.rfl

theorem measurable_dens : Measurable (dens S η) := Measure.measurable_rnDeriv _ _

theorem measurable_wt : Measurable (wt S η) := by
  haveI := S.θfin
  exact (measurable_dens S η).lintegral_prod_right'

theorem measurableSet_goodSet : MeasurableSet (goodSet S η) :=
  (measurableSet_lt measurable_const (measurable_wt S η)).inter
    (measurableSet_lt (measurable_wt S η) measurable_const)

theorem fib_apply (x : M) {s : Set V} (hs : MeasurableSet s) :
    fib S η x s = (wt S η x)⁻¹ * ∫⁻ v in s, dens S η (x, v) ∂S.θ := by
  rw [fib, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs]

theorem measurable_fib_coe {s : Set V} (hs : MeasurableSet s) : Measurable fun x => fib S η x s := by
  haveI := S.θfin
  have e : (fun x => fib S η x s) = fun x => (wt S η x)⁻¹ * ∫⁻ v in s, dens S η (x, v) ∂S.θ :=
    funext fun x => fib_apply S η x hs
  rw [e]
  exact (measurable_wt S η).inv.mul (measurable_dens S η).lintegral_prod_right'

/-- `ξ` as a kernel. -/
noncomputable def fibK : Kernel M V where
  toFun := fib S η
  measurable' := Measure.measurable_of_measurable_coe _ fun _ hs => measurable_fib_coe S η hs

theorem fibK_apply (x : M) : fibK S η x = fib S η x := rfl

theorem fib_univ (x : M) : fib S η x Set.univ = (wt S η x)⁻¹ * wt S η x := by
  rw [fib_apply S η x MeasurableSet.univ, Measure.restrict_univ, wt]

instance fibK_finite : IsFiniteKernel (fibK S η) :=
  ⟨⟨1, ENNReal.one_lt_top, fun x => by rw [fibK_apply, fib_univ]; exact inv_mul_self_le_one _⟩⟩

/-- No fibre measure charges a line through the origin: `ξ x ≪ θ`. -/
theorem fib_line (x : M) (v : V) : fib S η x (Set.range fun t : ℝ => t • v) = 0 := by
  rw [fib, Measure.smul_apply, withDensity_absolutelyContinuous S.θ _ (S.θnolines v), smul_zero]

/-- The pushed fibre measures `ξ' y = (ξ (f⁻¹ y))_* projAct(A (f⁻¹ y))`. -/
noncomputable def push (y : M) : Measure V :=
  (fib S η (S.f.symm y)).map (projAct (S.A (S.f.symm y)))

theorem preimage_projAct (x : M) (t : Set V) :
    projAct (S.A x) ⁻¹' t = Prod.mk x ⁻¹' (S.D ⁻¹' (Prod.snd ⁻¹' t)) := by
  ext v; simp [S.D_spec]

theorem measurable_push_coe {t : Set V} (ht : MeasurableSet t) : Measurable fun y => push S η y t := by
  have e : (fun y => push S η y t) = fun y =>
      fibK S η (S.f.symm y) (Prod.mk (S.f.symm y) ⁻¹' (S.D ⁻¹' (Prod.snd ⁻¹' t))) := by
    funext y
    rw [push, Measure.map_apply (projAct_measurable _) ht, preimage_projAct, fibK_apply]
  rw [e]
  have hU : MeasurableSet (S.D ⁻¹' (Prod.snd ⁻¹' t)) := S.D.measurable (measurable_snd ht)
  exact (meas_sec (fibK S η) hU).comp S.f.symm.measurable

noncomputable def pushK : Kernel M V where
  toFun := push S η
  measurable' := Measure.measurable_of_measurable_coe _ fun _ ht => measurable_push_coe S η ht

theorem pushK_apply (y : M) : pushK S η y = push S η y := rfl

theorem push_univ (y : M) : push S η y Set.univ = fib S η (S.f.symm y) Set.univ := by
  rw [push, Measure.map_apply (projAct_measurable _) MeasurableSet.univ, Set.preimage_univ]

instance pushK_finite : IsFiniteKernel (pushK S η) :=
  ⟨⟨1, ENNReal.one_lt_top, fun y => by
    rw [pushK_apply, push_univ, fib_univ]; exact inv_mul_self_le_one _⟩⟩

/-- Pushing `μ ⊗ ξ` forward by the skew product `𝒟` gives `(f_* μ) ⊗ ξ'`. -/
theorem map_compProd (μ : Measure M) [SFinite μ] :
    (μ ⊗ₘ fibK S η).map S.D = (μ.map S.f) ⊗ₘ pushK S η := by
  ext s hs
  rw [Measure.map_apply S.D.measurable hs, Measure.compProd_apply (S.D.measurable hs),
    Measure.compProd_apply hs, lintegral_map_equiv]
  refine lintegral_congr fun x => ?_
  rw [fibK_apply, pushK_apply, push, MeasurableEquiv.symm_apply_apply,
    Measure.map_apply (projAct_measurable _) (meas_mk _ hs)]
  congr 1
  ext v; simp [S.D_spec]

/-- The base marginal of `η` is `m · w`. -/
theorem fst_eq [IsFiniteMeasure η] (hac : η ≪ S.m.prod S.θ) : η.fst = S.m.withDensity (wt S η) := by
  haveI := S.prob; haveI := S.θfin
  have hη : η = (S.m.prod S.θ).withDensity (dens S η) := (Measure.withDensity_rnDeriv_eq η _ hac).symm
  ext s hs
  rw [Measure.fst_apply hs, withDensity_apply _ hs]
  conv_lhs => rw [hη]
  rw [withDensity_apply _ (measurable_fst hs), ← Set.prod_univ, ← Measure.prod_restrict,
    Measure.restrict_univ, lintegral_prod (dens S η) (measurable_dens S η).aemeasurable]
  rfl

theorem lintegral_wt [IsFiniteMeasure η] (hac : η ≪ S.m.prod S.θ) : ∫⁻ x, wt S η x ∂S.m = η Set.univ := by
  have h := congrArg (fun μ : Measure M => μ Set.univ) (fst_eq S η hac)
  simp only [Measure.fst_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  exact h.symm

theorem ae_wt_lt_top [IsFiniteMeasure η] (hac : η ≪ S.m.prod S.θ) : ∀ᵐ x ∂S.m, wt S η x < ⊤ :=
  ae_lt_top (measurable_wt S η) (by rw [lintegral_wt S η hac]; exact measure_ne_top η _)

/-- The disintegration `η = η₁ ⊗ ξ`. -/
theorem eq_compProd [IsFiniteMeasure η] (hac : η ≪ S.m.prod S.θ) : η = η.fst ⊗ₘ fibK S η := by
  haveI := S.prob; haveI := S.θfin
  have hη : η = (S.m.prod S.θ).withDensity (dens S η) := (Measure.withDensity_rnDeriv_eq η _ hac).symm
  ext s hs
  rw [Measure.compProd_apply hs, fst_eq S η hac,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_wt S η) (meas_sec (fibK S η) hs)]
  conv_lhs => rw [hη]
  have hind : ∫⁻ p in s, dens S η p ∂(S.m.prod S.θ) = ∫⁻ p, s.indicator (dens S η) p ∂(S.m.prod S.θ) := by
    first
    | exact (lintegral_indicator hs _).symm
    | exact (lintegral_indicator _ hs).symm
  rw [withDensity_apply _ hs, hind, lintegral_prod _ ((measurable_dens S η).indicator hs).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_wt_lt_top S η hac] with x hx
  have hsec : ∫⁻ v, s.indicator (dens S η) (x, v) ∂S.θ =
      ∫⁻ v in Prod.mk x ⁻¹' s, dens S η (x, v) ∂S.θ := by
    have h2 : ∫⁻ v in Prod.mk x ⁻¹' s, dens S η (x, v) ∂S.θ =
        ∫⁻ v, (Prod.mk x ⁻¹' s).indicator (fun v => dens S η (x, v)) v ∂S.θ := by
      first
      | exact (lintegral_indicator (meas_mk x hs) _).symm
      | exact (lintegral_indicator _ (meas_mk x hs)).symm
    rw [h2]
    refine lintegral_congr fun v => ?_
    first
    | rfl
    | simp only [Set.indicator_apply, Set.mem_preimage]
    | simp [Set.indicator_apply]
  simp only [Pi.mul_apply]
  rw [hsec, fibK_apply, fib_apply S η x (meas_mk x hs)]
  rcases eq_or_ne (wt S η x) 0 with h0 | h0
  · have hle : ∫⁻ v in Prod.mk x ⁻¹' s, dens S η (x, v) ∂S.θ ≤ wt S η x := setLIntegral_le_lintegral _ _
    rw [h0] at hle ⊢
    simp [le_zero_iff.mp hle]
  · rw [← mul_assoc, ENNReal.mul_inv_cancel h0 hx.ne, one_mul]

theorem fst_map_inv (h1 : η.map S.D = η) : η.fst.map S.f = η.fst := by
  have hcomm : S.f ∘ Prod.fst = Prod.fst ∘ S.D := by
    funext p; obtain ⟨x, v⟩ := p; simp [S.D_spec]
  show (η.map Prod.fst).map S.f = η.map Prod.fst
  rw [Measure.map_map S.f.measurable measurable_fst, hcomm,
    ← Measure.map_map measurable_fst S.D.measurable, h1]

/-- The step `hCond` of `FedV8CocycleSlice.cor_singular` (l.819), proved. -/
theorem cond_step (hfin : IsFiniteMeasure η) (h1 : η.map S.D = η) (hac : η ≪ S.m.prod S.θ)
    (h3 : η ≠ 0) : EquivariantFamily S := by
  haveI := hfin; haveI := S.prob; haveI := S.θfin
  have hmp : MeasurePreserving S.f S.m S.m := ⟨S.f.measurable, S.inv⟩
  have hmps : MeasurePreserving S.f.symm S.m S.m := MeasurePreserving.symm S.f hmp
  have hw := measurable_wt S η
  have hE0 := measurableSet_goodSet S η
  -- equivariance η₁-a.e., by uniqueness of disintegration
  have hdis := eq_compProd S η hac
  have hdis2 : η = η.fst ⊗ₘ pushK S η := by
    calc η = η.map S.D := h1.symm
      _ = (η.fst ⊗ₘ fibK S η).map S.D := by rw [← hdis]
      _ = (η.fst.map S.f) ⊗ₘ pushK S η := map_compProd S η _
      _ = η.fst ⊗ₘ pushK S η := by rw [fst_map_inv S η h1]
  have hk1 := eq_condKernel_of_measure_eq_compProd (fibK S η) hdis
  have hk2 := eq_condKernel_of_measure_eq_compProd (pushK S η) hdis2
  have hk : ∀ᵐ y ∂η.fst, fibK S η y = pushK S η y := by
    filter_upwards [hk1, hk2] with y e1 e2
    rw [e1, e2]
  rw [fst_eq S η hac] at hk
  have hkm : ∀ᵐ y ∂S.m, wt S η y ≠ 0 → fib S η y = push S η y := (ae_withDensity_iff hw).mp hk
  -- {0 < w < ∞} is invariant up to null sets
  have hsub : goodSet S η ≤ᵐ[S.m] S.f.symm ⁻¹' goodSet S η := by
    filter_upwards [hkm] with y hy hyE
    have hyE' := (mem_goodSet S η).mp hyE
    have e : fib S η y Set.univ = push S η y Set.univ := by rw [hy hyE'.1.ne']
    rw [fib_univ, push_univ, fib_univ, ENNReal.inv_mul_cancel hyE'.1.ne' hyE'.2.ne] at e
    exact (mem_goodSet S η).mpr (pos_lt_top_of_inv_mul_eq_one e.symm)
  have hmeas : S.m (S.f.symm ⁻¹' goodSet S η) = S.m (goodSet S η) := by
    first
    | exact hmps.measure_preimage hE0.nullMeasurableSet
    | exact hmps.measure_preimage hE0
  have hae : goodSet S η =ᵐ[S.m] S.f.symm ⁻¹' goodSet S η :=
    ae_eq_of_ae_subset_of_measure_ge hsub hmeas.le hE0.nullMeasurableSet (measure_ne_top _ _)
  obtain ⟨E, hEm, hEE0, hEinv'⟩ :=
    hmps.quasiMeasurePreserving.exists_preimage_eq_of_preimage_ae hE0.nullMeasurableSet hae.symm
  have hEinv : S.f ⁻¹' E = E := by
    conv_lhs => rw [← hEinv']
    ext x; simp
  have hEmem : ∀ᵐ x ∂S.m, x ∈ E → x ∈ goodSet S η := hEE0.mem_iff.mono fun x h => h.mp
  -- the good set has positive measure, since η ≠ 0
  have hE0pos : S.m (goodSet S η) ≠ 0 := by
    intro hz
    apply h3
    have hnm : ∀ᵐ x ∂S.m, x ∉ goodSet S η := by
      first
      | exact measure_zero_iff_ae_nmem.mp hz
      | exact measure_eq_zero_iff_ae_notMem.mp hz
      | exact ae_iff.mpr (by simpa using hz)
    have hzero : ∀ᵐ x ∂S.m, wt S η x = 0 := by
      filter_upwards [hnm, ae_wt_lt_top S η hac] with x hx hlt
      by_contra hne
      exact hx ((mem_goodSet S η).mpr ⟨pos_iff_ne_zero.mpr hne, hlt⟩)
    have hu : η Set.univ = 0 := by
      rw [← lintegral_wt S η hac]
      exact (lintegral_eq_zero_iff hw).mpr hzero
    exact Measure.measure_univ_eq_zero.mp hu
  refine ⟨E, fib S η, hEm, ?_, hEinv, fun s hs => measurable_fib_coe S η hs, ?_⟩
  · rw [measure_congr hEE0]; exact hE0pos
  · have hcomp : ∀ᵐ x ∂S.m, S.f x ∈ E → S.f x ∈ goodSet S η := hmp.quasiMeasurePreserving.ae hEmem
    have hkf : ∀ᵐ x ∂S.m, wt S η (S.f x) ≠ 0 → fib S η (S.f x) = push S η (S.f x) :=
      hmp.quasiMeasurePreserving.ae hkm
    filter_upwards [hEmem, hcomp, hkf] with x hxE hfx hkx hx
    have hx0 := (mem_goodSet S η).mp (hxE hx)
    have hfxE : S.f x ∈ E := by
      have : x ∈ S.f ⁻¹' E := by rw [hEinv]; exact hx
      exact this
    refine ⟨⟨by rw [fib_univ]; exact ENNReal.inv_mul_cancel hx0.1.ne' hx0.2.ne⟩,
      fun v => fib_line S η x v, ?_⟩
    rw [hkx ((mem_goodSet S η).mp (hfx hfxE)).1.ne', push, MeasurableEquiv.symm_apply_apply]

end

/-- `cor:singular` from `lem:projectivemetric` (`hPM`) and `prop:nometric` (`hNo`) alone: every finite
`𝒟`-invariant measure on `M × V` is singular with respect to projective volume. -/
theorem cor_singular_from_cited (S : Setting M) (hPM : EquivariantFamily S → HasMetric S)
    (hNo : ¬ HasMetric S) (μ : Measure (M × V)) [IsFiniteMeasure μ] (hμ : μ.map S.D = μ) :
    μ ⟂ₘ S.m.prod S.θ :=
  cor_singular S (fun η hf h1 h2 h3 => cond_step S η hf h1 h2 h3) hPM hNo μ hμ

end FedV8CocycleCond48

