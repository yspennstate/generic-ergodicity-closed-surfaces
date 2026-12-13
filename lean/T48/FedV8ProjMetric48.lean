import FedV8.FedV8CocycleSlice

/-!
Lemma `lem:projectivemetric` of the paper, over the objects of `FedV8CocycleSlice`.
Every statement here is proved; no `sorry` remains.

Pointwise: for a probability `ξ` on `V = ℝ²` charging no line through `0`, the functional
`𝒱_ξ(Q) = ∫ log (vᵀ Q v / |v|²) dξ` (Euclidean `|v|²`) has a unique minimizer over symmetric positive definite
`Q` of determinant one (`exists_unique_min`, l.803-806). The integrand is homogeneous of degree 0, so pushing `ξ`
by `projAct B` is the linear change of variables of l.808-810 (`Vfun_push`). Hence the minimizer is equivariant
(`argmin_push`). The family of minimizers is measurable (`measurable_argmin`, l.807), and an a.e. family is
replaced by one good along whole orbits on an invariant set (`shrink`). `projective_metric` is the lemma.
-/

namespace FedV8ProjMetric48

open MeasureTheory FedV8CocycleSlice

variable {M : Type*} [MeasurableSpace M]

/-- `vᵀ Q v`. -/
def qform (Q : Matrix (Fin 2) (Fin 2) ℝ) (v : V) : ℝ := v ⬝ᵥ Q.mulVec v

/-- The Euclidean `|v|²`. -/
def esq (v : V) : ℝ := v 0 ^ 2 + v 1 ^ 2

/-- `𝒱_ξ(Q)`. -/
noncomputable def Vfun (ξ : Measure V) (Q : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∫ v, Real.log (qform Q v / esq v) ∂ξ

/-- Admissible metrics: symmetric positive definite of determinant one. -/
def Adm (Q : Matrix (Fin 2) (Fin 2) ℝ) : Prop := Q.PosDef ∧ Q.det = 1

def LineNull (ξ : Measure V) : Prop := ∀ v : V, ξ (Set.range fun t : ℝ => t • v) = 0

def IsMin (ξ : Measure V) (Q : Matrix (Fin 2) (Fin 2) ℝ) : Prop := Adm Q ∧ ∀ Q', Adm Q' → Vfun ξ Q ≤ Vfun ξ Q'

theorem mulVec_inj {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det = 1 ∨ B.det = -1) :
    Function.Injective B.mulVec := by
  have hdet : B.det ≠ 0 := by rcases hB with h | h <;> rw [h] <;> norm_num
  first
  | exact Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hdet))
  | exact (Matrix.mulVec_injective_iff_isUnit (A := B)).2 ((Matrix.isUnit_iff_isUnit_det B).2 (isUnit_iff_ne_zero.mpr hdet))

/-- Conjugating by `B` with `det B = ±1` keeps a metric admissible. -/
theorem conj_adm {Q B : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Adm Q) (hB : B.det = 1 ∨ B.det = -1) :
    Adm (B.transpose * Q * B) := by
  refine ⟨?_, ?_⟩
  · have h := hQ.1.conjTranspose_mul_mul_same (mulVec_inj hB)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hQ.2]
    rcases hB with h | h <;> rw [h] <;> norm_num

theorem adm_one : Adm (1 : Matrix (Fin 2) (Fin 2) ℝ) := ⟨Matrix.PosDef.one, Matrix.det_one⟩

theorem qform_expand (Q : Matrix (Fin 2) (Fin 2) ℝ) (x : V) :
    qform Q x = Q 0 0 * x 0 ^ 2 + (Q 0 1 + Q 1 0) * x 0 * x 1 + Q 1 1 * x 1 ^ 2 := by
  first
  | (simp only [qform, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)
  | (simp only [qform, Matrix.mulVec, Matrix.dotProduct, Fin.sum_univ_two]; ring)
  | (simp [qform, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)
  | (simp [qform, Matrix.mulVec, Matrix.dotProduct, Fin.sum_univ_two]; ring)

theorem qform_conj (Q B : Matrix (Fin 2) (Fin 2) ℝ) (v : V) :
    qform (B.transpose * Q * B) v = qform Q (B.mulVec v) := by
  rw [qform_expand, qform_expand]
  first
  | (simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.mulVec, dotProduct]; ring)
  | (simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.mulVec,
      Matrix.dotProduct]; ring)
  | (simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.mulVec, dotProduct]; ring)

theorem qform_one (v : V) : qform 1 v = esq v := by
  rw [qform_expand]; simp [esq, Matrix.one_apply]

theorem esq_mulVec (B : Matrix (Fin 2) (Fin 2) ℝ) (v : V) :
    esq (B.mulVec v) = qform (B.transpose * 1 * B) v := by
  rw [qform_conj, qform_one]

theorem qpos {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Adm Q) {x : V} (hx : x ≠ 0) : 0 < qform Q x := by
  first
  | (have h := hQ.1.dotProduct_mulVec_pos hx; simpa [qform, star_trivial] using h)
  | (have h := hQ.1.2 x hx; simpa [qform, star_trivial] using h)
  | (have h := hQ.1.2 hx; simpa [qform, star_trivial] using h)

theorem esq_pos {v : V} (hv : v ≠ 0) : 0 < esq v := by
  unfold esq
  by_contra hc
  push_neg at hc
  have h0 : v 0 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have h1 : v 1 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  apply hv
  funext i
  fin_cases i
  · simpa using h0
  · simpa using h1

theorem entries {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Adm Q) :
    0 < Q 0 0 ∧ 0 < Q 1 1 ∧ Q 0 1 = Q 1 0 ∧ Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := qpos hQ (x := Pi.single 0 1) (fun h => by simpa using congrFun h 0)
    rw [qform_expand] at h; simpa using h
  · have h := qpos hQ (x := Pi.single 1 1) (fun h => by simpa using congrFun h 1)
    rw [qform_expand] at h; simpa using h
  · have h := hQ.1.1.apply 0 1
    simp only [star_trivial] at h
    first | exact h | exact h.symm
  · have h := hQ.2
    rw [Matrix.det_fin_two] at h
    exact h

/-- For an admissible `Q` the ratio `vᵀQv / |v|²` lies in `[1/tr Q, tr Q]`, so its logarithm is bounded. -/
theorem log_ratio_bound {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Adm Q) (v : V) :
    |Real.log (qform Q v / esq v)| ≤ Real.log (Q 0 0 + Q 1 1) := by
  obtain ⟨ha, hd, hs, hdet⟩ := entries hQ
  have htr : 2 ≤ Q 0 0 + Q 1 1 := by
    rw [hs] at hdet
    nlinarith [sq_nonneg (Q 0 0 - Q 1 1), sq_nonneg (Q 1 0), mul_pos ha hd]
  have htr0 : 0 < Q 0 0 + Q 1 1 := by linarith
  by_cases hv : v = 0
  · subst hv
    have h0 : qform Q 0 = 0 := by rw [qform_expand]; simp
    have h1 : esq (0 : V) = 0 := by simp [esq]
    rw [h0, h1, div_zero, Real.log_zero, abs_zero]
    exact Real.log_nonneg (by linarith)
  have he := esq_pos hv
  have hq := qpos hQ hv
  set a := Q 0 0
  set b := Q 0 1
  set c := Q 1 0
  set d := Q 1 1
  set x := v 0
  set y := v 1
  have hqe : qform Q v = a * x ^ 2 + (b + c) * x * y + d * y ^ 2 := qform_expand Q v
  have hee : esq v = x ^ 2 + y ^ 2 := rfl
  have key1 : a * ((a + d) * esq v - qform Q v) = (a * y - c * x) ^ 2 + x ^ 2 := by
    rw [hqe, hee]; linear_combination x ^ 2 * hdet + (c * x ^ 2 - a * x * y) * hs
  have key2 : (a + d) * qform Q v - esq v = (a * x + c * y) ^ 2 + (c * x + d * y) ^ 2 := by
    rw [hqe, hee]; linear_combination (x ^ 2 + y ^ 2) * hdet + (c * (x ^ 2 + y ^ 2) + (a + d) * x * y) * hs
  have up : qform Q v ≤ (a + d) * esq v := by
    nlinarith [key1, sq_nonneg (a * y - c * x), sq_nonneg x, ha]
  have lo : esq v ≤ (a + d) * qform Q v := by
    nlinarith [key2, sq_nonneg (a * x + c * y), sq_nonneg (c * x + d * y)]
  rw [Real.log_div hq.ne' he.ne', abs_le]
  have l1 : Real.log (qform Q v) ≤ Real.log (a + d) + Real.log (esq v) := by
    rw [← Real.log_mul htr0.ne' he.ne']; exact Real.log_le_log hq up
  have l2 : Real.log (esq v) ≤ Real.log (a + d) + Real.log (qform Q v) := by
    rw [← Real.log_mul htr0.ne' hq.ne']; exact Real.log_le_log he lo
  constructor <;> linarith

theorem measurable_logratio (P : Matrix (Fin 2) (Fin 2) ℝ) :
    Measurable fun v : V => Real.log (qform P v / esq v) := by
  have e : (fun v : V => qform P v) =
      fun v => P 0 0 * v 0 ^ 2 + (P 0 1 + P 1 0) * v 0 * v 1 + P 1 1 * v 1 ^ 2 := funext (qform_expand P)
  have h1 : Measurable fun v : V => qform P v := by
    rw [e]
    first
    | fun_prop
    | exact (by continuity : Continuous fun v : V =>
        P 0 0 * v 0 ^ 2 + (P 0 1 + P 1 0) * v 0 * v 1 + P 1 1 * v 1 ^ 2).measurable
  have h2 : Measurable fun v : V => esq v := by
    unfold esq
    first
    | fun_prop
    | exact (by continuity : Continuous fun v : V => v 0 ^ 2 + v 1 ^ 2).measurable
  exact (h1.div h2).log

theorem integrable_logratio {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : Adm P) (ξ : Measure V) [IsFiniteMeasure ξ] :
    Integrable (fun v : V => Real.log (qform P v / esq v)) ξ :=
  (integrable_const (Real.log (P 0 0 + P 1 1))).mono' (measurable_logratio P).aestronglyMeasurable
    (ae_of_all _ fun v => by rw [Real.norm_eq_abs]; exact log_ratio_bound hP v)

theorem projAct_meas (B : Matrix (Fin 2) (Fin 2) ℝ) : Measurable (projAct B) := by
  unfold projAct
  have hc : Continuous fun v : V => B.mulVec v := Continuous.matrix_mulVec continuous_const continuous_id
  first
  | fun_prop
  | exact ((continuous_norm.measurable).div hc.norm.measurable).smul hc.measurable

/-- The pointwise identity behind l.808-810; the rescaling in `projAct` cancels (degree-0 homogeneity). -/
theorem push_pointwise {Q B : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Adm Q) (hB : B.det = 1 ∨ B.det = -1) (v : V) :
    Real.log (qform Q (projAct B v) / esq (projAct B v)) =
      Real.log (qform (B.transpose * Q * B) v / esq v) - Real.log (esq (B.mulVec v) / esq v) := by
  by_cases hv : v = 0
  · subst hv
    have h0 : ∀ P : Matrix (Fin 2) (Fin 2) ℝ, qform P 0 = 0 := fun P => by rw [qform_expand]; simp
    have h1 : esq (0 : V) = 0 := by simp [esq]
    have h2 : projAct B 0 = 0 := by simp [projAct]
    rw [h2, h0, h0, h1, Matrix.mulVec_zero, h1]
    simp
  have hBv : B.mulVec v ≠ 0 := fun h => hv (mulVec_inj hB (by rw [h, Matrix.mulVec_zero]))
  have he := esq_pos hv
  have heB := esq_pos hBv
  have hq := qpos hQ hBv
  have hc : ‖v‖ / ‖B.mulVec v‖ ≠ 0 := div_ne_zero (norm_ne_zero_iff.mpr hv) (norm_ne_zero_iff.mpr hBv)
  set c := ‖v‖ / ‖B.mulVec v‖ with hcdef
  have e1 : projAct B v = c • B.mulVec v := rfl
  have e2 : ∀ w : V, qform Q (c • w) = c ^ 2 * qform Q w := fun w => by
    rw [qform_expand, qform_expand]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have e3 : ∀ w : V, esq (c • w) = c ^ 2 * esq w := fun w => by
    simp only [esq, Pi.smul_apply, smul_eq_mul]; ring
  rw [e1, e2, e3, mul_div_mul_left _ _ (pow_ne_zero 2 hc), qform_conj,
    Real.log_div hq.ne' heB.ne', Real.log_div hq.ne' he.ne', Real.log_div heB.ne' he.ne']
  ring

/-- l.808-810: change of variables under `projAct B`, `det B = ±1`. -/
theorem Vfun_push (ξ : Measure V) [IsProbabilityMeasure ξ] (hξ : LineNull ξ)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det = 1 ∨ B.det = -1) (Q : Matrix (Fin 2) (Fin 2) ℝ) (hQ : Adm Q) :
    Vfun (ξ.map (projAct B)) Q =
      Vfun ξ (B.transpose * Q * B) - ∫ v, Real.log (esq (B.mulVec v) / esq v) ∂ξ := by
  have i1 := integrable_logratio (conj_adm hQ hB) ξ
  have i2 : Integrable (fun v : V => Real.log (esq (B.mulVec v) / esq v)) ξ :=
    (integrable_logratio (conj_adm adm_one hB) ξ).congr (ae_of_all _ fun v => by
      simp only [esq_mulVec])
  unfold Vfun
  rw [integral_map (projAct_meas B).aemeasurable (measurable_logratio Q).aestronglyMeasurable]
  simp_rw [push_pointwise hQ hB]
  exact integral_sub i1 i2

/-! ### Uniqueness of the minimizer (l.805-806) by the midpoint `P = (Q + Q') / √det(Q + Q')`. -/

theorem qsym {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Adm Q) (v : V) :
    qform Q v = Q 0 0 * v 0 ^ 2 + 2 * Q 0 1 * v 0 * v 1 + Q 1 1 * v 1 ^ 2 := by
  rw [qform_expand, ← (entries hQ).2.2.1]; ring

theorem det_sym {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Adm Q) : Q 0 0 * Q 1 1 - Q 0 1 * Q 0 1 = 1 := by
  have h := (entries hQ).2.2.2
  rw [← (entries hQ).2.2.1] at h
  exact h

/-- The identity behind the midpoint inequality: `(2 + τ) q q' = (q + q')² + φ²`. -/
theorem key_alg (a b d a' b' d' x y : ℝ) (h1 : a * d - b * b = 1) (h2 : a' * d' - b' * b' = 1) :
    (2 + (a * d' + a' * d - 2 * b * b')) * (a * x ^ 2 + 2 * b * x * y + d * y ^ 2)
        * (a' * x ^ 2 + 2 * b' * x * y + d' * y ^ 2)
      = ((a * x ^ 2 + 2 * b * x * y + d * y ^ 2) + (a' * x ^ 2 + 2 * b' * x * y + d' * y ^ 2)) ^ 2
        + ((a * x + b * y) * (b' * x + d' * y) - (b * x + d * y) * (a' * x + b' * y)) ^ 2 := by
  linear_combination (a' * x ^ 2 + 2 * b' * x * y + d' * y ^ 2) ^ 2 * h1
    + (a * x ^ 2 + 2 * b * x * y + d * y ^ 2) ^ 2 * h2

theorem qform_smul_add (c : ℝ) (Q Q' : Matrix (Fin 2) (Fin 2) ℝ) (v : V) :
    qform (c • (Q + Q')) v = c * (qform Q v + qform Q' v) := by
  rw [qform_expand, qform_expand, qform_expand]
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- The zero set of a binary quadratic form with a nonzero coefficient is null for a line-null measure. -/
theorem quad_zero_null (ξ : Measure V) (hξ : LineNull ξ) (A B C : ℝ) (hne : ¬ (A = 0 ∧ B = 0 ∧ C = 0)) :
    ξ {v : V | A * v 0 ^ 2 + B * v 0 * v 1 + C * v 1 ^ 2 = 0} = 0 := by
  classical
  set p : Polynomial ℝ := Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C
    with hp
  have hev : ∀ t : ℝ, p.eval t = A * t ^ 2 + B * t + C := fun t => by simp [hp]
  have hp0 : p ≠ 0 := by
    intro h
    apply hne
    have c2 : p.coeff 2 = A := by simp [hp]
    have c1 : p.coeff 1 = B := by simp [hp]
    have c0 : p.coeff 0 = C := by simp [hp]
    rw [h] at c2 c1 c0
    simp only [Polynomial.coeff_zero] at c2 c1 c0
    exact ⟨c2.symm, c1.symm, c0.symm⟩
  have hsub : {v : V | A * v 0 ^ 2 + B * v 0 * v 1 + C * v 1 ^ 2 = 0} ⊆
      (Set.range fun s : ℝ => s • (![1, 0] : V)) ∪
        ⋃ t ∈ (p.roots.toFinset : Set ℝ), Set.range fun s : ℝ => s • (![t, 1] : V) := by
    intro v hv
    simp only [Set.mem_setOf_eq] at hv
    by_cases hy : v 1 = 0
    · apply Set.mem_union_left
      refine ⟨v 0, ?_⟩
      funext i
      fin_cases i <;> simp [hy]
    · apply Set.mem_union_right
      have hroot : p.eval (v 0 / v 1) = 0 := by
        rw [hev]
        field_simp
        linear_combination hv
      have hmem : v 0 / v 1 ∈ (p.roots.toFinset : Set ℝ) :=
        Finset.mem_coe.2 (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hp0).2 hroot))
      refine Set.mem_iUnion₂.2 ⟨v 0 / v 1, hmem, v 1, ?_⟩
      funext i
      fin_cases i
      · simp; field_simp
      · simp
  refine measure_mono_null hsub (measure_union_null (hξ _) ?_)
  exact (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun t _ => hξ _

set_option maxHeartbeats 1600000 in
/-- Uniqueness of the minimizer (l.805-806). -/
theorem min_unique (ξ : Measure V) [IsProbabilityMeasure ξ] (hξ : LineNull ξ) (Q Q' : Matrix (Fin 2) (Fin 2) ℝ)
    (hQ : IsMin ξ Q) (hQ' : IsMin ξ Q') : Q = Q' := by
  classical
  by_contra hne
  obtain ⟨ha, hd, hs, -⟩ := entries hQ.1
  obtain ⟨ha', hd', hs', -⟩ := entries hQ'.1
  have h1 := det_sym hQ.1
  have h2 := det_sym hQ'.1
  set τ := Q 0 0 * Q' 1 1 + Q' 0 0 * Q 1 1 - 2 * Q 0 1 * Q' 0 1 with hτ
  let φ : V → ℝ := fun v => (Q 0 0 * v 0 + Q 0 1 * v 1) * (Q' 0 1 * v 0 + Q' 1 1 * v 1)
      - (Q 0 1 * v 0 + Q 1 1 * v 1) * (Q' 0 0 * v 0 + Q' 0 1 * v 1)
  have key : ∀ v : V, (2 + τ) * qform Q v * qform Q' v = (qform Q v + qform Q' v) ^ 2 + φ v ^ 2 := by
    intro v
    rw [qsym hQ.1 v, qsym hQ'.1 v]
    exact key_alg _ _ _ _ _ _ (v 0) (v 1) h1 h2
  -- 2 + τ > 0, read off at v = (1, 0)
  have hτ0 : 0 < 2 + τ := by
    have k := key ![1, 0]
    have q1 : qform Q ![1, 0] = Q 0 0 := by rw [qsym hQ.1]; simp
    have q2 : qform Q' ![1, 0] = Q' 0 0 := by rw [qsym hQ'.1]; simp
    rw [q1, q2] at k
    have hpos : 0 < (Q 0 0 + Q' 0 0) ^ 2 := by positivity
    have hm : 0 < Q 0 0 * Q' 0 0 := mul_pos ha ha'
    nlinarith [sq_nonneg (φ ![1, 0])]
  set c := (Real.sqrt (2 + τ))⁻¹ with hc
  have hsq : 0 < Real.sqrt (2 + τ) := Real.sqrt_pos.mpr hτ0
  have hc0 : 0 < c := inv_pos.mpr hsq
  set P := c • (Q + Q') with hP
  have hPq : ∀ v, qform P v = c * (qform Q v + qform Q' v) := fun v => qform_smul_add c Q Q' v
  -- P is admissible
  have hPadm : Adm P := by
    refine ⟨?_, ?_⟩
    · first
      | exact (hQ.1.1.add hQ'.1.1).smul hc0
      | exact Matrix.PosDef.smul (hQ.1.1.add hQ'.1.1) hc0
    · rw [hP, Matrix.det_smul, Matrix.det_fin_two]
      simp only [Matrix.add_apply, Fintype.card_fin]
      rw [← hs, ← hs']
      have hcc : c ^ 2 * (2 + τ) = 1 := by
        rw [hc, inv_pow, Real.sq_sqrt hτ0.le, inv_mul_cancel₀ hτ0.ne']
      rw [hτ] at hcc
      linear_combination hcc + c ^ 2 * h1 + c ^ 2 * h2
  -- the pointwise function h = (f Q - f P) + (f Q' - f P)
  let f : Matrix (Fin 2) (Fin 2) ℝ → V → ℝ := fun R v => Real.log (qform R v / esq v)
  let h : V → ℝ := fun v => (f Q v - f P v) + (f Q' v - f P v)
  have hlogc : Real.log c = -(Real.log (2 + τ) / 2) := by
    rw [hc, Real.log_inv, Real.log_sqrt hτ0.le]
  have hform : ∀ v : V, v ≠ 0 →
      h v = Real.log ((2 + τ) * qform Q v * qform Q' v / (qform Q v + qform Q' v) ^ 2) := by
    intro v hv
    have he := esq_pos hv
    have hq := qpos hQ.1 hv
    have hq' := qpos hQ'.1 hv
    have hs0 : 0 < qform Q v + qform Q' v := add_pos hq hq'
    simp only [h, f, hPq]
    rw [Real.log_div hq.ne' he.ne', Real.log_div hq'.ne' he.ne',
      Real.log_div (mul_pos hc0 hs0).ne' he.ne', Real.log_mul hc0.ne' hs0.ne', hlogc,
      Real.log_div (mul_pos (mul_pos hτ0 hq) hq').ne' (pow_pos hs0 2).ne',
      Real.log_mul (mul_pos hτ0 hq).ne' hq'.ne',
      Real.log_mul hτ0.ne' hq.ne', Real.log_pow]
    push_cast
    ring
  have hzero_v : ∀ v : V, v = 0 → h v = 0 := by
    intro v hv
    subst hv
    have q0 : ∀ R : Matrix (Fin 2) (Fin 2) ℝ, qform R 0 = 0 := fun R => by rw [qform_expand]; simp
    simp [h, f, q0]
  have hnonneg : ∀ v, 0 ≤ h v := by
    intro v
    by_cases hv : v = 0
    · rw [hzero_v v hv]
    rw [hform v hv]
    apply Real.log_nonneg
    have hs0 : 0 < qform Q v + qform Q' v := add_pos (qpos hQ.1 hv) (qpos hQ'.1 hv)
    rw [le_div_iff₀ (pow_pos hs0 2), one_mul, key v]
    nlinarith [sq_nonneg (φ v)]
  -- integrability and the integral of h
  have iQ := integrable_logratio hQ.1 ξ
  have iQ' := integrable_logratio hQ'.1 ξ
  have iP := integrable_logratio hPadm ξ
  have hint : Integrable h ξ := (iQ.sub iP).add (iQ'.sub iP)
  have e1 : ∫ v, h v ∂ξ = ∫ v, (f Q v - f P v) ∂ξ + ∫ v, (f Q' v - f P v) ∂ξ :=
    integral_add (iQ.sub iP) (iQ'.sub iP)
  have e2 : ∫ v, (f Q v - f P v) ∂ξ = Vfun ξ Q - Vfun ξ P := integral_sub iQ iP
  have e3 : ∫ v, (f Q' v - f P v) ∂ξ = Vfun ξ Q' - Vfun ξ P := integral_sub iQ' iP
  have hI : ∫ v, h v ∂ξ = (Vfun ξ Q - Vfun ξ P) + (Vfun ξ Q' - Vfun ξ P) := by
    rw [e1, e2, e3]
  have hle1 := hQ.2 P hPadm
  have hle2 := hQ'.2 P hPadm
  have hI0 : ∫ v, h v ∂ξ = 0 :=
    le_antisymm (by rw [hI]; linarith) (integral_nonneg hnonneg)
  have hae : h =ᵐ[ξ] 0 := (integral_eq_zero_iff_of_nonneg hnonneg hint).1 hI0
  -- so φ = 0 almost everywhere
  have hφae : ∀ᵐ v ∂ξ, φ v = 0 := by
    filter_upwards [hae] with v hv
    by_cases h0 : v = 0
    · subst h0; simp [φ]
    have hv' : h v = 0 := hv
    rw [hform v h0] at hv'
    have hs0 : 0 < qform Q v + qform Q' v := add_pos (qpos hQ.1 h0) (qpos hQ'.1 h0)
    have hpos : 0 < (2 + τ) * qform Q v * qform Q' v / (qform Q v + qform Q' v) ^ 2 :=
      div_pos (mul_pos (mul_pos hτ0 (qpos hQ.1 h0)) (qpos hQ'.1 h0)) (pow_pos hs0 2)
    have hone : (2 + τ) * qform Q v * qform Q' v / (qform Q v + qform Q' v) ^ 2 = 1 := by
      rcases Real.log_eq_zero.1 hv' with h' | h' | h'
      · linarith
      · exact h'
      · linarith
    rw [div_eq_one_iff_eq (pow_pos hs0 2).ne', key v] at hone
    have hφ2 : φ v ^ 2 = 0 := by linarith
    first
    | exact pow_eq_zero_iff (two_ne_zero) |>.1 hφ2
    | exact pow_eq_zero hφ2
    | exact (sq_eq_zero_iff).1 hφ2
  -- the zero set of φ is null
  have hcoef : ¬ (Q 0 0 * Q' 0 1 - Q 0 1 * Q' 0 0 = 0 ∧ Q 0 0 * Q' 1 1 - Q 1 1 * Q' 0 0 = 0 ∧
      Q 0 1 * Q' 1 1 - Q 1 1 * Q' 0 1 = 0) := by
    rintro ⟨e1, e2, e3⟩
    apply hne
    -- Q' = k Q with k = Q' 0 0 / Q 0 0, and det forces k = 1
    set k := Q' 0 0 / Q 0 0 with hk
    have hk0 : Q' 0 0 = k * Q 0 0 := by rw [hk, div_mul_cancel₀ _ ha.ne']
    have hb : Q' 0 1 = k * Q 0 1 := by
      rw [hk, div_mul_eq_mul_div, eq_div_iff ha.ne']; linarith
    have hdd : Q' 1 1 = k * Q 1 1 := by
      rw [hk, div_mul_eq_mul_div, eq_div_iff ha.ne']; linarith
    have hkk : k ^ 2 = 1 := by
      have h2' := h2
      rw [hk0, hb, hdd] at h2'
      linear_combination h2' - k ^ 2 * h1
    have hkpos : 0 < k := by rw [hk]; exact div_pos ha' ha
    have hk1 : k = 1 := by nlinarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hk0, hb, hdd, hk1, ← hs, ← hs']
  have hφform : ∀ v : V, φ v = (Q 0 0 * Q' 0 1 - Q 0 1 * Q' 0 0) * v 0 ^ 2
      + (Q 0 0 * Q' 1 1 - Q 1 1 * Q' 0 0) * v 0 * v 1 + (Q 0 1 * Q' 1 1 - Q 1 1 * Q' 0 1) * v 1 ^ 2 := by
    intro v; simp only [φ]; ring
  have hnull := quad_zero_null ξ hξ _ _ _ hcoef
  have hset : {v : V | φ v = 0} = {v : V | (Q 0 0 * Q' 0 1 - Q 0 1 * Q' 0 0) * v 0 ^ 2
      + (Q 0 0 * Q' 1 1 - Q 1 1 * Q' 0 0) * v 0 * v 1 + (Q 0 1 * Q' 1 1 - Q 1 1 * Q' 0 1) * v 1 ^ 2 = 0} := by
    ext v; simp only [Set.mem_setOf_eq, hφform v]
  have hall : ξ Set.univ = 0 := by
    have hnot : ξ {v : V | φ v ≠ 0} = 0 := ae_iff.1 hφae
    have hu : (Set.univ : Set V) ⊆ {v | φ v = 0} ∪ {v | φ v ≠ 0} := fun v _ => by
      by_cases hv : φ v = 0
      · exact Or.inl hv
      · exact Or.inr hv
    exact measure_mono_null hu (measure_union_null (by rw [hset]; exact hnull) hnot)
  simp at hall

/-! ### Existence of a minimizer (l.803-804): cones around a line, properness, compactness. -/

/-- `v × u`. -/
def crs (u v : V) : ℝ := v 0 * u 1 - v 1 * u 0

/-- The closed lcone of opening `η` around the line through `u`. -/
def lcone (u : V) (η : ℝ) : Set V := {v | crs u v ^ 2 ≤ η * esq v * esq u}

theorem esq_nonneg (v : V) : 0 ≤ esq v := by unfold esq; positivity

theorem cross_cont (u : V) : Continuous fun v : V => crs u v := by
  unfold crs
  first
  | fun_prop
  | exact ((continuous_apply 0).mul continuous_const).sub ((continuous_apply 1).mul continuous_const)

theorem esq_cont : Continuous fun v : V => esq v := by
  unfold esq
  first
  | fun_prop
  | exact ((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)

theorem cone_meas (u : V) (η : ℝ) : MeasurableSet (lcone u η) :=
  measurableSet_le ((cross_cont u).pow 2).measurable
    ((continuous_const.mul esq_cont).mul continuous_const).measurable

theorem cone_mono (u : V) {η η' : ℝ} (h : η ≤ η') : lcone u η ⊆ lcone u η' := by
  intro v hv
  simp only [lcone, Set.mem_setOf_eq] at hv ⊢
  have hn : 0 ≤ esq v * esq u := mul_nonneg (esq_nonneg v) (esq_nonneg u)
  calc crs u v ^ 2 ≤ η * esq v * esq u := hv
    _ = η * (esq v * esq u) := by ring
    _ ≤ η' * (esq v * esq u) := mul_le_mul_of_nonneg_right h hn
    _ = η' * esq v * esq u := by ring

theorem zero_mem_cone (u : V) (η : ℝ) : (0 : V) ∈ lcone u η := by
  simp [lcone, crs, esq]

theorem cross_zero_mem_line {u v : V} (hu : u ≠ 0) (h : crs u v = 0) :
    v ∈ Set.range fun t : ℝ => t • u := by
  have he := esq_pos hu
  refine ⟨(v 0 * u 0 + v 1 * u 1) / esq u, funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩
  · show (v 0 * u 0 + v 1 * u 1) / esq u * u 0 = v 0
    rw [div_mul_eq_mul_div, div_eq_iff he.ne']
    unfold esq; unfold crs at h
    linear_combination (-(u 1)) * h
  · show (v 0 * u 0 + v 1 * u 1) / esq u * u 1 = v 1
    rw [div_mul_eq_mul_div, div_eq_iff he.ne']
    unfold esq; unfold crs at h
    linear_combination (u 0) * h

/-- A lcone around a line has small measure once its opening is small (continuity from above). -/
theorem cone_small (ξ : Measure V) [IsProbabilityMeasure ξ] (hξ : LineNull ξ) {u : V} (hu : u ≠ 0) :
    ∃ η > 0, ξ (lcone u η) < ENNReal.ofReal (1 / 3) := by
  let s : ℕ → Set V := fun n => lcone u (1 / ((n : ℝ) + 1))
  have hanti : Antitone s := by
    intro m n hmn
    apply cone_mono
    have hm : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hinter : ξ (⋂ n, s n) = 0 := by
    apply measure_mono_null _ (hξ u)
    intro v hv
    simp only [Set.mem_iInter] at hv
    apply cross_zero_mem_line hu
    have hC : ∀ n : ℕ, crs u v ^ 2 ≤ 1 / ((n : ℝ) + 1) * (esq v * esq u) := fun n => by
      have h := hv n
      simp only [s, lcone, Set.mem_setOf_eq] at h
      linarith
    have ht : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * (esq v * esq u)) Filter.atTop (nhds 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (esq v * esq u)
    have hle : crs u v ^ 2 ≤ 0 := by
      first
      | exact ge_of_tendsto ht (Filter.Eventually.of_forall hC)
      | exact ge_of_tendsto ht (Filter.eventually_of_forall hC)
    have h0 : crs u v ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
    first
    | exact pow_eq_zero_iff two_ne_zero |>.1 h0
    | exact pow_eq_zero h0
  have hT : Filter.Tendsto (ξ ∘ s) Filter.atTop (nhds (ξ (⋂ n, s n))) := by
    first
    | exact tendsto_measure_iInter_atTop (fun n => (cone_meas _ _).nullMeasurableSet) hanti
        ⟨0, measure_ne_top _ _⟩
    | exact tendsto_measure_iInter (fun n => cone_meas _ _) hanti ⟨0, measure_ne_top _ _⟩
    | exact tendsto_measure_iInter (fun n => (cone_meas _ _).nullMeasurableSet) hanti
        ⟨0, measure_ne_top _ _⟩
  rw [hinter] at hT
  have h3 : (0 : ENNReal) < ENNReal.ofReal (1 / 3) := ENNReal.ofReal_pos.2 (by norm_num)
  obtain ⟨n, hn⟩ := (hT.eventually (gt_mem_nhds h3)).exists
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩

theorem cross_sub (u u' v : V) : crs u v = crs u' v + crs (u - u') v := by
  unfold crs; simp only [Pi.sub_apply]; ring

theorem coord_sq_le_norm (w : V) (i : Fin 2) : w i ^ 2 ≤ ‖w‖ ^ 2 := by
  have h : |w i| ≤ ‖w‖ := by
    first
    | simpa [Real.norm_eq_abs] using norm_le_pi_norm w i
    | exact norm_le_pi_norm w i
  have h2 := sq_abs (w i)
  have h3 := mul_le_mul h h (abs_nonneg _) (norm_nonneg _)
  nlinarith [abs_nonneg (w i), norm_nonneg w]

theorem cross_sq_le (w v : V) : crs w v ^ 2 ≤ 2 * ‖w‖ ^ 2 * esq v := by
  have a0 := coord_sq_le_norm w 0
  have a1 := coord_sq_le_norm w 1
  unfold crs esq
  have e1 : (v 0 * w 1 - v 1 * w 0) ^ 2 ≤ 2 * (v 0 ^ 2 * w 1 ^ 2) + 2 * (v 1 ^ 2 * w 0 ^ 2) := by
    nlinarith [sq_nonneg (v 0 * w 1 + v 1 * w 0)]
  have e2 : v 0 ^ 2 * w 1 ^ 2 ≤ v 0 ^ 2 * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_left a1 (sq_nonneg _)
  have e3 : v 1 ^ 2 * w 0 ^ 2 ≤ v 1 ^ 2 * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_left a0 (sq_nonneg _)
  nlinarith [e1, e2, e3]

/-- Cones around nearby unit directions are nested. -/
theorem cone_shift {u u' : V} (hu : esq u = 1) (hu' : esq u' = 1) {η : ℝ} (hη : 0 ≤ η)
    (hd : ‖u - u'‖ ^ 2 ≤ η) : lcone u' η ⊆ lcone u (8 * η) := by
  intro v hv
  simp only [lcone, Set.mem_setOf_eq] at hv ⊢
  rw [hu'] at hv
  rw [hu, cross_sub u u' v]
  have he := esq_nonneg v
  have h2 := cross_sq_le (u - u') v
  have hsq : (crs u' v + crs (u - u') v) ^ 2 ≤ 2 * crs u' v ^ 2 + 2 * crs (u - u') v ^ 2 := by
    nlinarith [sq_nonneg (crs u' v - crs (u - u') v)]
  have h3 := mul_le_mul_of_nonneg_right hd he
  nlinarith [mul_nonneg hη he]

/-- One opening `η` works for every direction (compactness of the unit circle). -/
theorem cone_uniform (ξ : Measure V) [IsProbabilityMeasure ξ] (hξ : LineNull ξ) :
    ∃ η > 0, η ≤ 1 ∧ ∀ u : V, u ≠ 0 → ξ (lcone u η) ≤ ENNReal.ofReal (1 / 3) := by
  classical
  set S : Set V := {u | esq u = 1} with hS
  have hSc : IsCompact S := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_eq esq_cont continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : V)) (r := 1)).subset ?_
      intro u hu
      have hu' : u 0 ^ 2 + u 1 ^ 2 = 1 := hu
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · rw [Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      · rw [Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have hS1 : ∀ u ∈ S, u ≠ 0 := fun u hu h => by
    have h1 : esq u = 1 := hu
    rw [h] at h1
    simp [esq] at h1
  have hη : ∀ u ∈ S, ∃ η > 0, η ≤ 1 ∧ ξ (lcone u (8 * η)) < ENNReal.ofReal (1 / 3) := by
    intro u hu
    obtain ⟨η, hη0, hη⟩ := cone_small ξ hξ (hS1 u hu)
    refine ⟨min (η / 8) 1, by positivity, min_le_right _ _, lt_of_le_of_lt (measure_mono ?_) hη⟩
    apply cone_mono
    have := min_le_left (η / 8) 1
    linarith
  choose! ηf hηpos hη1 hηsmall using hη
  obtain ⟨t, htS, hcov⟩ := hSc.elim_nhds_subcover (fun u => Metric.ball u (ηf u))
    (fun u hu => Metric.ball_mem_nhds u (hηpos u hu))
  have hS0 : (![1, 0] : V) ∈ S := by
    show esq ![1, 0] = 1
    simp [esq]
  have htne : t.Nonempty := by
    obtain ⟨u, hu, -⟩ := Set.mem_iUnion₂.1 (hcov hS0)
    exact ⟨u, hu⟩
  have hηle : ∀ u ∈ t, t.inf' htne ηf ≤ ηf u := fun u hu => Finset.inf'_le _ hu
  have hηpos' : 0 < t.inf' htne ηf := (Finset.lt_inf'_iff htne).2 fun u hu => hηpos u (htS u hu)
  obtain ⟨u1, hu1⟩ := id htne
  have hη1' : t.inf' htne ηf ≤ 1 := (hηle u1 hu1).trans (hη1 u1 (htS u1 hu1))
  refine ⟨t.inf' htne ηf, hηpos', hη1', fun u hu => ?_⟩
  set η := t.inf' htne ηf with hηdef
  have he := esq_pos hu
  have hcpos : 0 < (Real.sqrt (esq u))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 he)
  set c := (Real.sqrt (esq u))⁻¹ with hc
  have e2 : esq (c • u) = c ^ 2 * esq u := by simp only [esq, Pi.smul_apply, smul_eq_mul]; ring
  have hcS : c • u ∈ S := by
    show esq (c • u) = 1
    rw [e2, hc, inv_pow, Real.sq_sqrt he.le, inv_mul_cancel₀ he.ne']
  have hcone : lcone u η = lcone (c • u) η := by
    ext v
    simp only [lcone, Set.mem_setOf_eq]
    have e1 : crs (c • u) v = c * crs u v := by
      simp only [crs, Pi.smul_apply, smul_eq_mul]; ring
    rw [e1, e2]
    have hc2 : 0 < c ^ 2 := pow_pos hcpos 2
    constructor
    · intro h; nlinarith [hc2]
    · intro h; nlinarith [hc2]
  rw [hcone]
  obtain ⟨w, hw, hwball⟩ := Set.mem_iUnion₂.1 (hcov hcS)
  have hwS := htS w hw
  refine le_trans (measure_mono ?_) (hηsmall w hwS).le
  refine (cone_mono _ (hηle w hw)).trans (cone_shift hwS hcS (hηpos w hwS).le ?_)
  have hd : ‖w - c • u‖ < ηf w := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact hwball
  have h0 : 0 ≤ ‖w - c • u‖ := norm_nonneg _
  nlinarith [hη1 w hwS, hηpos w hwS]

/-- Properness (l.803-804): `𝒱_ξ` is positive on admissible metrics of large trace. -/
theorem proper (ξ : Measure V) [IsProbabilityMeasure ξ] {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hcone : ∀ u : V, u ≠ 0 → ξ (lcone u η) ≤ ENNReal.ofReal (1 / 3))
    {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Adm Q) (htr : (2 / η) ^ 2 < Q 0 0 + Q 1 1) :
    0 < Vfun ξ Q := by
  obtain ⟨ha, hd, -, -⟩ := entries hQ
  have hdet := det_sym hQ
  set T := Q 0 0 + Q 1 1 with hT
  -- a direction outside whose lcone the ratio is at least η T / 2
  have hu : ∃ u : V, u ≠ 0 ∧ ∀ v, v ∉ lcone u η → η * (T / 2) * esq v ≤ qform Q v := by
    rcases le_total (Q 1 1) (Q 0 0) with hda | had
    · refine ⟨![-(Q 0 1), Q 0 0], fun h => by have := congrFun h 1; simp at this; linarith, fun v hv => ?_⟩
      simp only [lcone, Set.mem_setOf_eq, not_le] at hv
      have hcr : crs ![-(Q 0 1), Q 0 0] v = Q 0 0 * v 0 + Q 0 1 * v 1 := by
        first
        | (simp only [crs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring)
        | (simp [crs]; ring)
        | simp [crs]
      have heu : esq ![-(Q 0 1), Q 0 0] = Q 0 1 ^ 2 + Q 0 0 ^ 2 := by
        first
        | (simp [esq]; ring)
        | simp [esq]
      rw [hcr, heu] at hv
      have hid : Q 0 0 * qform Q v = (Q 0 0 * v 0 + Q 0 1 * v 1) ^ 2 + v 1 ^ 2 := by
        rw [qsym hQ]; linear_combination (v 1) ^ 2 * hdet
      have he := esq_nonneg v
      have h1 : η * esq v * Q 0 0 ^ 2 ≤ Q 0 0 * qform Q v := by
        nlinarith [sq_nonneg (v 1), mul_nonneg (mul_nonneg hη0.le he) (sq_nonneg (Q 0 1))]
      have h2 : η * esq v * Q 0 0 ≤ qform Q v := by
        by_contra hc
        push_neg at hc
        nlinarith [mul_lt_mul_of_pos_left hc ha]
      have h3 : η * esq v * (T / 2) ≤ η * esq v * Q 0 0 :=
        mul_le_mul_of_nonneg_left (by rw [hT]; linarith) (mul_nonneg hη0.le he)
      nlinarith
    · refine ⟨![Q 1 1, -(Q 0 1)], fun h => by have := congrFun h 0; simp at this; linarith, fun v hv => ?_⟩
      simp only [lcone, Set.mem_setOf_eq, not_le] at hv
      have hcr : crs ![Q 1 1, -(Q 0 1)] v = -(Q 0 1 * v 0 + Q 1 1 * v 1) := by
        first
        | (simp only [crs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring)
        | (simp [crs]; ring)
        | simp [crs]
      have heu : esq ![Q 1 1, -(Q 0 1)] = Q 1 1 ^ 2 + Q 0 1 ^ 2 := by
        first
        | (simp [esq]; ring)
        | simp [esq]
      rw [hcr, heu] at hv
      have hid : Q 1 1 * qform Q v = (Q 0 1 * v 0 + Q 1 1 * v 1) ^ 2 + v 0 ^ 2 := by
        rw [qsym hQ]; linear_combination (v 0) ^ 2 * hdet
      have he := esq_nonneg v
      have h1 : η * esq v * Q 1 1 ^ 2 ≤ Q 1 1 * qform Q v := by
        nlinarith [sq_nonneg (v 0), mul_nonneg (mul_nonneg hη0.le he) (sq_nonneg (Q 0 1))]
      have h2 : η * esq v * Q 1 1 ≤ qform Q v := by
        by_contra hc
        push_neg at hc
        nlinarith [mul_lt_mul_of_pos_left hc hd]
      have h3 : η * esq v * (T / 2) ≤ η * esq v * Q 1 1 :=
        mul_le_mul_of_nonneg_left (by rw [hT]; linarith) (mul_nonneg hη0.le he)
      nlinarith
  obtain ⟨u, hu0, hlow⟩ := hu
  set C := lcone u η with hC
  have hCm : MeasurableSet C := cone_meas u η
  -- the logarithms
  have hT2 : 2 < T := by
    have h4 : (2 : ℝ) ≤ 2 / η := by rw [le_div_iff₀ hη0]; linarith
    nlinarith
  have hTpos : 0 < T := by linarith
  set β := Real.log (2 / η) with hβ
  have hβ0 : 0 ≤ β := Real.log_nonneg (by rw [le_div_iff₀ hη0]; linarith)
  have hlogT : 2 * β < Real.log T := by
    have := Real.log_lt_log (pow_pos (div_pos two_pos hη0) 2) htr
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hlow2 : Real.log (η * T / 2) = Real.log T - β := by
    rw [hβ, show η * T / 2 = T / (2 / η) by rw [div_div_eq_mul_div]; ring, Real.log_div hTpos.ne' (div_pos two_pos hη0).ne']
  -- f ≥ -log T on C, f ≥ log T - β off C
  have hbound := fun v => log_ratio_bound hQ v
  have fC : ∀ v ∈ C, -Real.log T ≤ Real.log (qform Q v / esq v) := fun v _ => (abs_le.1 (hbound v)).1
  have fD : ∀ v ∈ Cᶜ, Real.log T - β ≤ Real.log (qform Q v / esq v) := by
    intro v hv
    have hv0 : v ≠ 0 := fun h => hv (by rw [h]; exact zero_mem_cone u η)
    have he := esq_pos hv0
    rw [← hlow2]
    apply Real.log_le_log (div_pos (mul_pos hη0 hTpos) two_pos)
    rw [le_div_iff₀ he]
    have := hlow v hv
    linarith
  have hi := integrable_logratio hQ ξ
  have hsplit := integral_add_compl hCm hi
  have hiC : ∫ v in C, (-Real.log T) ∂ξ = (ξ C).toReal * (-Real.log T) := by
    rw [setIntegral_const, smul_eq_mul] <;> rfl
  have hiD : ∫ v in Cᶜ, (Real.log T - β) ∂ξ = (ξ Cᶜ).toReal * (Real.log T - β) := by
    rw [setIntegral_const, smul_eq_mul] <;> rfl
  have m1 : ∫ v in C, (-Real.log T) ∂ξ ≤ ∫ v in C, Real.log (qform Q v / esq v) ∂ξ :=
    setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hCm fC
  have m2 : ∫ v in Cᶜ, (Real.log T - β) ∂ξ ≤ ∫ v in Cᶜ, Real.log (qform Q v / esq v) ∂ξ :=
    setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hCm.compl fD
  have hp : (ξ C).toReal + (ξ Cᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), measure_add_measure_compl hCm,
      measure_univ]
    first | exact ENNReal.toReal_one | exact ENNReal.one_toReal | simp
  have hpC : (ξ C).toReal ≤ 1 / 3 := ENNReal.toReal_le_of_le_ofReal (by norm_num) (hcone u hu0)
  have hpC0 : 0 ≤ (ξ C).toReal := ENNReal.toReal_nonneg
  have hV : Vfun ξ Q = ∫ v in C, Real.log (qform Q v / esq v) ∂ξ
      + ∫ v in Cᶜ, Real.log (qform Q v / esq v) ∂ξ := hsplit.symm
  have hpD : (ξ Cᶜ).toReal = 1 - (ξ C).toReal := by linarith
  rw [hiC] at m1
  rw [hiD, hpD] at m2
  rw [hV]
  have hk : 0 ≤ 2 * Real.log T - β := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hpC hk, hlogT, hβ0]

/-- Chart of the admissible metrics: `Q = Bᵀ B` with `B = [[s, t], [0, s⁻¹]]`, `s > 0`. -/
noncomputable def chB (s t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![s, t; 0, s⁻¹]

noncomputable def chM (s t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := (chB s t).transpose * 1 * chB s t

theorem chB00 (s t : ℝ) : chB s t 0 0 = s := by simp [chB]
theorem chB01 (s t : ℝ) : chB s t 0 1 = t := by simp [chB]
theorem chB10 (s t : ℝ) : chB s t 1 0 = 0 := by simp [chB]
theorem chB11 (s t : ℝ) : chB s t 1 1 = s⁻¹ := by simp [chB]

theorem chB_det {s t : ℝ} (hs : 0 < s) : (chB s t).det = 1 := by
  rw [Matrix.det_fin_two, chB00, chB01, chB10, chB11, mul_zero, sub_zero]
  exact mul_inv_cancel₀ hs.ne'

theorem chM_adm {s t : ℝ} (hs : 0 < s) : Adm (chM s t) := conj_adm adm_one (Or.inl (chB_det hs))

theorem chM_apply (s t : ℝ) (i j : Fin 2) :
    chM s t i j = chB s t 0 i * chB s t 0 j + chB s t 1 i * chB s t 1 j := by
  simp only [chM, Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]

theorem chM00 (s t : ℝ) : chM s t 0 0 = s ^ 2 := by rw [chM_apply, chB00, chB10]; ring
theorem chM01 (s t : ℝ) : chM s t 0 1 = s * t := by rw [chM_apply, chB00, chB01, chB10, chB11]; ring
theorem chM10 (s t : ℝ) : chM s t 1 0 = s * t := by rw [chM_apply, chB00, chB01, chB10, chB11]; ring
theorem chM11 (s t : ℝ) : chM s t 1 1 = t ^ 2 + s⁻¹ ^ 2 := by rw [chM_apply, chB01, chB11]; ring

theorem qform_chM (s t : ℝ) (v : V) : qform (chM s t) v = (s * v 0 + t * v 1) ^ 2 + (s⁻¹ * v 1) ^ 2 := by
  rw [qform_expand, chM00, chM01, chM10, chM11]
  ring

theorem chM_one : chM 1 0 = 1 := by
  refine Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩)
  · rw [chM00]; simp
  · rw [chM01]; simp
  · rw [chM10]; simp
  · rw [chM11]; simp

/-- Every admissible metric is in the chart (Cholesky). -/
theorem chol {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Adm Q) :
    Q = chM (Real.sqrt (Q 0 0)) (Q 0 1 / Real.sqrt (Q 0 0)) := by
  obtain ⟨ha, -, hs, -⟩ := entries hQ
  have hdet := det_sym hQ
  have hr : 0 < Real.sqrt (Q 0 0) := Real.sqrt_pos.2 ha
  have hrne : Real.sqrt (Q 0 0) ≠ 0 := hr.ne'
  have hr2 : Real.sqrt (Q 0 0) ^ 2 = Q 0 0 := Real.sq_sqrt ha.le
  refine Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩)
  · rw [chM00, hr2]
  · rw [chM01, mul_div_assoc', mul_div_cancel_left₀ _ hrne]
  · rw [chM10, ← hs, mul_div_assoc', mul_div_cancel_left₀ _ hrne]
  · rw [chM11, div_pow, inv_pow, hr2]
    have ha' : Q 0 0 ≠ 0 := ha.ne'
    field_simp
    first
    | linear_combination hdet
    | linear_combination -hdet
    | linear_combination (-1 : ℝ) * hdet
    | nlinarith [hdet]

theorem vfun_one (ξ : Measure V) : Vfun ξ 1 = 0 := by
  have h : (fun v : V => Real.log (qform 1 v / esq v)) = fun _ => 0 := by
    funext v
    rw [qform_one]
    by_cases hv : v = 0
    · subst hv; simp [esq]
    · rw [div_self (esq_pos hv).ne', Real.log_one]
  unfold Vfun
  rw [h]
  simp

/-- `𝒱_ξ` is continuous along the chart, on a compact box (dominated convergence). -/
theorem vfun_chart_cont (ξ : Measure V) [IsProbabilityMeasure ξ] {R : ℝ} (hR0 : 0 < R) :
    ContinuousOn (fun p : ℝ × ℝ => Vfun ξ (chM p.1 p.2)) (Set.Icc (1 / R) R ×ˢ Set.Icc (-R) R) := by
  have hpos : ∀ p ∈ Set.Icc (1 / R) R ×ˢ Set.Icc (-R) R, 0 < p.1 :=
    fun p hp => lt_of_lt_of_le (one_div_pos.2 hR0) hp.1.1
  have h1 : ∀ p ∈ Set.Icc (1 / R) R ×ˢ Set.Icc (-R) R,
      AEStronglyMeasurable (fun v : V => Real.log (qform (chM p.1 p.2) v / esq v)) ξ :=
    fun p _ => (measurable_logratio _).aestronglyMeasurable
  have h2 : ∀ p ∈ Set.Icc (1 / R) R ×ˢ Set.Icc (-R) R,
      ∀ᵐ v ∂ξ, ‖Real.log (qform (chM p.1 p.2) v / esq v)‖ ≤ Real.log (3 * R ^ 2) := by
    intro p hp
    refine ae_of_all _ fun v => ?_
    have hs := hpos p hp
    rw [Real.norm_eq_abs]
    refine (log_ratio_bound (chM_adm hs) v).trans (Real.log_le_log ?_ ?_)
    · rw [chM00, chM11]
      have := pow_pos hs 2
      positivity
    · rw [chM00, chM11]
      have h1 : 1 ≤ p.1 * R := (div_le_iff₀ hR0).1 hp.1.1
      have hinv : p.1⁻¹ ≤ R := by
        calc p.1⁻¹ = p.1⁻¹ * 1 := by ring
          _ ≤ p.1⁻¹ * (p.1 * R) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hs.le)
          _ = R := by field_simp
      have hinv0 : 0 ≤ p.1⁻¹ := inv_nonneg.2 hs.le
      have hb1 := hp.1.2
      have hb2 := hp.2.1
      have hb3 := hp.2.2
      nlinarith [mul_le_mul hinv hinv hinv0 hR0.le]
  have h4 : ∀ᵐ v ∂ξ, ContinuousOn (fun p : ℝ × ℝ => Real.log (qform (chM p.1 p.2) v / esq v))
      (Set.Icc (1 / R) R ×ˢ Set.Icc (-R) R) := by
    refine ae_of_all _ fun v => ?_
    by_cases hv : v = 0
    · subst hv
      have hc : (fun p : ℝ × ℝ => Real.log (qform (chM p.1 p.2) 0 / esq 0)) = fun _ => 0 := by
        funext p
        have q0 : qform (chM p.1 p.2) 0 = 0 := by rw [qform_expand]; simp
        rw [q0]; simp
      rw [hc]
      exact continuousOn_const
    · have he := esq_pos hv
      refine ContinuousOn.log ?_ fun p hp => (div_pos (qpos (chM_adm (hpos p hp)) hv) he).ne'
      refine ContinuousOn.div_const ?_ _
      have hq : (fun p : ℝ × ℝ => qform (chM p.1 p.2) v) =
          fun p => (p.1 * v 0 + p.2 * v 1) ^ 2 + (p.1⁻¹ * v 1) ^ 2 := funext fun p => qform_chM p.1 p.2 v
      rw [hq]
      have hinv : ContinuousOn (fun p : ℝ × ℝ => p.1⁻¹) (Set.Icc (1 / R) R ×ˢ Set.Icc (-R) R) :=
        continuousOn_fst.inv₀ fun p hp => (hpos p hp).ne'
      exact (((continuousOn_fst.mul continuousOn_const).add
        (continuousOn_snd.mul continuousOn_const)).pow 2).add ((hinv.mul continuousOn_const).pow 2)
  have key : ContinuousOn (fun p : ℝ × ℝ => ∫ v, Real.log (qform (chM p.1 p.2) v / esq v) ∂ξ)
      (Set.Icc (1 / R) R ×ˢ Set.Icc (-R) R) :=
    continuousOn_of_dominated (μ := ξ)
      (F := fun (p : ℝ × ℝ) (v : V) => Real.log (qform (chM p.1 p.2) v / esq v))
      (bound := fun _ => Real.log (3 * R ^ 2)) h1 h2 (integrable_const _) h4
  exact key

/-- l.803-804: existence of a minimizer (properness). -/
theorem exists_min (ξ : Measure V) [IsProbabilityMeasure ξ] (hξ : LineNull ξ) :
    ∃ Q, IsMin ξ Q := by
  obtain ⟨η, hη0, hη1, hcone⟩ := cone_uniform ξ hξ
  have hq0 : 0 < 2 / η := div_pos two_pos hη0
  set R : ℝ := 2 / η + 1 with hR
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hKc : IsCompact (Set.Icc (1 / R) R ×ˢ Set.Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  have hK1 : ((1 : ℝ), (0 : ℝ)) ∈ Set.Icc (1 / R) R ×ˢ Set.Icc (-R) R :=
    ⟨⟨by rw [div_le_iff₀ hR0]; linarith, hR1⟩, ⟨by linarith, hR0.le⟩⟩
  have hKpos : ∀ p ∈ Set.Icc (1 / R) R ×ˢ Set.Icc (-R) R, 0 < p.1 :=
    fun p hp => lt_of_lt_of_le (one_div_pos.2 hR0) hp.1.1
  obtain ⟨p, hpK, hpmin⟩ := hKc.exists_isMinOn ⟨_, hK1⟩ (vfun_chart_cont ξ hR0)
  have hmin := isMinOn_iff.1 hpmin
  refine ⟨chM p.1 p.2, chM_adm (hKpos p hpK), fun Q' hQ' => ?_⟩
  rw [chol hQ']
  have hs : 0 < Real.sqrt (Q' 0 0) := Real.sqrt_pos.2 (entries hQ').1
  set s := Real.sqrt (Q' 0 0) with hsdef
  set t := Q' 0 1 / Real.sqrt (Q' 0 0) with htdef
  by_cases hin : (s, t) ∈ Set.Icc (1 / R) R ×ˢ Set.Icc (-R) R
  · exact hmin (s, t) hin
  · have h1 : Vfun ξ (chM p.1 p.2) ≤ Vfun ξ (chM 1 0) := hmin (1, 0) hK1
    rw [chM_one, vfun_one] at h1
    have hpos := proper ξ hη0 hη1 hcone (chM_adm (t := t) hs) ?_
    · linarith
    rw [chM00, chM11]
    have hRq : (2 / η) ^ 2 < R ^ 2 := by nlinarith
    simp only [Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hin
    have hinv0 : 0 ≤ s⁻¹ := inv_nonneg.2 hs.le
    rcases hin with (h | h) | (h | h)
    · -- s < 1 / R, so s⁻¹ > R
      have hsR : s * R < 1 := (lt_div_iff₀ hR0).1 h
      have hgt : R < s⁻¹ := by
        calc R = s⁻¹ * (s * R) := by field_simp
          _ < s⁻¹ * 1 := mul_lt_mul_of_pos_left hsR (inv_pos.2 hs)
          _ = s⁻¹ := mul_one _
      nlinarith [mul_lt_mul hgt hgt.le hR0 hinv0, sq_nonneg s, sq_nonneg t]
    · nlinarith [mul_lt_mul h h.le hR0 hs.le, sq_nonneg t, sq_nonneg s⁻¹]
    · nlinarith [sq_nonneg s, sq_nonneg s⁻¹]
    · nlinarith [sq_nonneg s, sq_nonneg s⁻¹]


/-- l.803-806: existence and uniqueness. -/
theorem exists_unique_min (ξ : Measure V) [IsProbabilityMeasure ξ] (hξ : LineNull ξ) :
    ∃! Q, IsMin ξ Q := by
  obtain ⟨Q, hQ⟩ := exists_min ξ hξ
  exact ⟨Q, hQ, fun Q' hQ' => min_unique ξ hξ Q' Q hQ' hQ⟩

theorem inv_det {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det = 1 ∨ B.det = -1) :
    B⁻¹.det = 1 ∨ B⁻¹.det = -1 := by
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr (by rcases hB with h | h <;> rw [h] <;> norm_num)
  have e := congrArg Matrix.det (Matrix.nonsing_inv_mul B hu)
  rw [Matrix.det_mul, Matrix.det_one] at e
  rcases hB with h | h
  · left; rw [h, mul_one] at e; exact e
  · right; rw [h] at e; linarith

theorem conj_inv {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det = 1 ∨ B.det = -1) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    B.transpose * (B⁻¹.transpose * P * B⁻¹) * B = P := by
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr (by rcases hB with h | h <;> rw [h] <;> norm_num)
  have h1 : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hu
  have h2 : B.transpose * B⁻¹.transpose = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  calc B.transpose * (B⁻¹.transpose * P * B⁻¹) * B
        = (B.transpose * B⁻¹.transpose) * P * (B⁻¹ * B) := by simp only [Matrix.mul_assoc]
    _ = P := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

/-- The minimizer is equivariant: if `Q` minimizes for `ξ`, the minimizer `Q'` for the pushed measure
satisfies `Bᵀ Q' B = Q` (l.810, from `Vfun_push` and uniqueness). -/
theorem argmin_push (ξ : Measure V) [IsProbabilityMeasure ξ] (hξ : LineNull ξ)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det = 1 ∨ B.det = -1) (Q Q' : Matrix (Fin 2) (Fin 2) ℝ)
    (hQ : IsMin ξ Q) (hQ' : IsMin (ξ.map (projAct B)) Q') : B.transpose * Q' * B = Q := by
  have hmin : IsMin ξ (B.transpose * Q' * B) := by
    refine ⟨conj_adm hQ'.1 hB, fun P hP => ?_⟩
    have hP1 : Adm (B⁻¹.transpose * P * B⁻¹) := conj_adm hP (inv_det hB)
    have e1 := Vfun_push ξ hξ B hB Q' hQ'.1
    have e2 := Vfun_push ξ hξ B hB _ hP1
    rw [conj_inv hB] at e2
    have := hQ'.2 _ hP1
    linarith
  exact (exists_unique_min ξ hξ).unique hmin hQ

/-! ### Measurable choice of the minimizer -/
section ArgminS07
open Filter Topology

instance : FirstCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
  inferInstanceAs (FirstCountableTopology (Fin 2 → Fin 2 → ℝ))

theorem cont_entry (i j : Fin 2) : Continuous fun Q : Matrix (Fin 2) (Fin 2) ℝ => Q i j := by
  first
  | exact continuous_id.matrix_elem i j
  | exact (continuous_apply j).comp (continuous_apply i)

theorem continuous_qform (v : V) : Continuous fun Q : Matrix (Fin 2) (Fin 2) ℝ => qform Q v := by
  have e : (fun Q : Matrix (Fin 2) (Fin 2) ℝ => qform Q v) =
      fun Q => Q 0 0 * v 0 ^ 2 + (Q 0 1 + Q 1 0) * v 0 * v 1 + Q 1 1 * v 1 ^ 2 :=
    funext fun Q => qform_expand Q v
  rw [e]
  have c00 := cont_entry 0 0
  have c01 := cont_entry 0 1
  have c10 := cont_entry 1 0
  have c11 := cont_entry 1 1
  exact ((c00.mul continuous_const).add (((c01.add c10).mul continuous_const).mul continuous_const)).add
    (c11.mul continuous_const)

theorem qform_zero (Q : Matrix (Fin 2) (Fin 2) ℝ) : qform Q 0 = 0 := by
  rw [qform_expand]; simp

/-- Continuity of `𝒱_ξ` on the admissible metrics, for a finite measure. -/
theorem vfun_continuous (ξ : Measure V) [IsFiniteMeasure ξ] :
    ContinuousOn (Vfun ξ) {Q | Adm Q} := by
  intro Q₀ hQ₀
  have hQ₀' : Adm Q₀ := hQ₀
  have htr : Continuous fun Q : Matrix (Fin 2) (Fin 2) ℝ => Q 0 0 + Q 1 1 :=
    (cont_entry 0 0).add (cont_entry 1 1)
  have hlim : Tendsto (fun Q : Matrix (Fin 2) (Fin 2) ℝ => Q 0 0 + Q 1 1) (𝓝[{Q | Adm Q}] Q₀)
      (𝓝 (Q₀ 0 0 + Q₀ 1 1)) := htr.continuousWithinAt.tendsto
  have hev : ∀ᶠ Q in 𝓝[{Q | Adm Q}] Q₀, Q 0 0 + Q 1 1 < Q₀ 0 0 + Q₀ 1 1 + 1 := by
    first
    | exact hlim.eventually_lt_const (lt_add_one _)
    | exact eventually_lt_of_tendsto_lt (lt_add_one _) hlim
  have hmem : ∀ᶠ Q in 𝓝[{Q | Adm Q}] Q₀, Adm Q := self_mem_nhdsWithin
  show ContinuousWithinAt (fun Q => ∫ v, Real.log (qform Q v / esq v) ∂ξ) {Q | Adm Q} Q₀
  refine continuousWithinAt_of_dominated (bound := fun _ => Real.log (Q₀ 0 0 + Q₀ 1 1 + 1)) ?_ ?_
    (integrable_const _) ?_
  · first
    | exact Filter.Eventually.of_forall fun Q => (measurable_logratio Q).aestronglyMeasurable
    | exact Filter.eventually_of_forall fun Q => (measurable_logratio Q).aestronglyMeasurable
  · filter_upwards [hev, hmem] with Q hQT hQ
    refine ae_of_all _ fun v => ?_
    rw [Real.norm_eq_abs]
    exact (log_ratio_bound hQ v).trans
      (Real.log_le_log (add_pos (entries hQ).1 (entries hQ).2.1) hQT.le)
  · refine ae_of_all _ fun v => ?_
    by_cases hv : v = 0
    · subst hv
      have e : (fun Q : Matrix (Fin 2) (Fin 2) ℝ => Real.log (qform Q 0 / esq 0)) = fun _ => 0 :=
        funext fun Q => by rw [qform_zero]; simp
      rw [e]
      exact continuousWithinAt_const
    · exact (((continuous_qform v).continuousAt.div_const (esq v)).log
        (div_pos (qpos hQ₀' hv) (esq_pos hv)).ne').continuousWithinAt

/-! ### The functional as a measurable function of `x` -/

/-- `∫ f dμ` written as a difference of lower integrals of the positive and negative parts. -/
noncomputable def intPM (f : V → ℝ) (μ : Measure V) : ℝ :=
  (∫⁻ v, ENNReal.ofReal (f v) ∂μ).toReal - (∫⁻ v, ENNReal.ofReal (-f v) ∂μ).toReal

theorem measurable_intPM {f : V → ℝ} (hf : Measurable f) : Measurable (intPM f) := by
  unfold intPM
  exact ((Measure.measurable_lintegral hf.ennreal_ofReal).ennreal_toReal).sub
    ((Measure.measurable_lintegral hf.neg.ennreal_ofReal).ennreal_toReal)

theorem intPM_eq {f : V → ℝ} {μ : Measure V} (hf : Integrable f μ) : intPM f μ = ∫ v, f v ∂μ :=
  (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf).symm

/-- `x ↦ 𝒱_{ξ x}(Q)`, in a form that is measurable for every set-measurable family. -/
noncomputable def Wv (ξ : M → Measure V) (x : M) (Q : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  intPM (fun v => Real.log (qform Q v / esq v)) (ξ x)

theorem measurable_Wv (ξ : M → Measure V) (hξm : ∀ s, MeasurableSet s → Measurable fun x => ξ x s)
    (Q : Matrix (Fin 2) (Fin 2) ℝ) : Measurable fun x => Wv ξ x Q :=
  (measurable_intPM (measurable_logratio Q)).comp (Measure.measurable_of_measurable_coe ξ hξm)

omit [MeasurableSpace M] in
theorem Wv_eq (ξ : M → Measure V) (x : M) [IsFiniteMeasure (ξ x)] {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Adm Q) : Wv ξ x Q = Vfun (ξ x) Q :=
  intPM_eq (integrable_logratio hQ (ξ x))

/-! ### The Cholesky chart and the countable dense set of chart points -/

noncomputable def cholB (s t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![s, t; 0, s⁻¹]

noncomputable def chart (s t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := (cholB s t).transpose * 1 * cholB s t

theorem chart_eq (s t : ℝ) : chart s t = !![s ^ 2, s * t; s * t, t ^ 2 + s⁻¹ ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chart, cholB, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;> ring

theorem chart_adm {s : ℝ} (hs : s ≠ 0) (t : ℝ) : Adm (chart s t) := by
  refine conj_adm adm_one (Or.inl ?_)
  rw [cholB, Matrix.det_fin_two_of]
  field_simp
  ring

theorem chart_surj {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Adm Q) :
    chart (Real.sqrt (Q 0 0)) (Q 0 1 / Real.sqrt (Q 0 0)) = Q := by
  obtain ⟨ha, hd, hs, hdet⟩ := entries hQ
  have hr : 0 < Real.sqrt (Q 0 0) := Real.sqrt_pos.2 ha
  have hr2 : Real.sqrt (Q 0 0) ^ 2 = Q 0 0 := Real.sq_sqrt ha.le
  rw [chart_eq]
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using hr2
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
    field_simp
  · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
    rw [← hs]
    field_simp
  · simp only [Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
    rw [div_pow, inv_pow, hr2]
    field_simp
    rw [← hs] at hdet
    linarith

theorem chart_tendsto {s₀ t₀ : ℝ} (hs : s₀ ≠ 0) {u w : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 s₀))
    (hw : Tendsto w atTop (𝓝 t₀)) : Tendsto (fun n => chart (u n) (w n)) atTop (𝓝 (chart s₀ t₀)) := by
  have e : (fun n => chart (u n) (w n)) =
      fun n => !![u n ^ 2, u n * w n; u n * w n, w n ^ 2 + (u n)⁻¹ ^ 2] := funext fun n => chart_eq _ _
  rw [e, chart_eq]
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  fin_cases i <;> fin_cases j <;> simp
  · exact hu.pow 2
  · exact hu.mul hw
  · exact hu.mul hw
  · first
    | exact (hw.pow 2).add ((hu.pow 2).inv₀ (pow_ne_zero 2 hs))
    | exact (hw.pow 2).add ((hu.inv₀ hs).pow 2)

/-- The `k`-th chart point. -/
noncomputable def pt (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  chart (Real.exp (((Denumerable.eqv (ℚ × ℚ)).symm k).1 : ℝ)) (((Denumerable.eqv (ℚ × ℚ)).symm k).2 : ℝ)

theorem pt_adm (k : ℕ) : Adm (pt k) := chart_adm (Real.exp_pos _).ne' _

theorem rat_seq (a : ℝ) : ∃ r : ℕ → ℚ, Tendsto (fun m => (r m : ℝ)) atTop (𝓝 a) := by
  have hlt : ∀ m : ℕ, a - 1 / ((m : ℝ) + 1) < a := fun m => by
    have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith
  choose r hr using fun m : ℕ => exists_rat_btwn (hlt m)
  refine ⟨r, tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
    (fun m => (hr m).1.le) (fun m => (hr m).2.le)⟩
  have h := (tendsto_const_nhds (x := a)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using h

/-- Every admissible metric is a limit of chart points. -/
theorem pt_dense {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Adm Q) :
    ∃ k : ℕ → ℕ, Tendsto (fun m => pt (k m)) atTop (𝓝 Q) := by
  have ha := (entries hQ).1
  have hr : 0 < Real.sqrt (Q 0 0) := Real.sqrt_pos.2 ha
  obtain ⟨r1, h1⟩ := rat_seq (Real.log (Real.sqrt (Q 0 0)))
  obtain ⟨r2, h2⟩ := rat_seq (Q 0 1 / Real.sqrt (Q 0 0))
  refine ⟨fun m => Denumerable.eqv (ℚ × ℚ) (r1 m, r2 m), ?_⟩
  have e : (fun m => pt (Denumerable.eqv (ℚ × ℚ) (r1 m, r2 m))) =
      fun m => chart (Real.exp (r1 m : ℝ)) (r2 m : ℝ) := by
    funext m
    show chart _ _ = _
    rw [Equiv.symm_apply_apply]
  rw [e]
  have h1' : Tendsto (fun m => Real.exp (r1 m : ℝ)) atTop (𝓝 (Real.sqrt (Q 0 0))) := by
    have := (Real.continuous_exp.tendsto _).comp h1
    rwa [Real.exp_log hr] at this
  have := chart_tendsto hr.ne' h1' h2
  rwa [chart_surj hQ] at this

/-- Chart points come arbitrarily close to any admissible value of `𝒱_ξ`. -/
theorem pt_approx (ξ : Measure V) [IsFiniteMeasure ξ] {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Adm Q)
    {ε : ℝ} (hε : 0 < ε) : ∃ k, Vfun ξ (pt k) < Vfun ξ Q + ε := by
  obtain ⟨k, hk⟩ := pt_dense hQ
  have hw : Tendsto (fun m => pt (k m)) atTop (𝓝[{Q | Adm Q}] Q) :=
    tendsto_nhdsWithin_iff.2 ⟨hk, Filter.Eventually.of_forall fun m => pt_adm _⟩
  have hv := ((vfun_continuous ξ Q hQ).tendsto).comp hw
  obtain ⟨m, hm⟩ := (hv.eventually (gt_mem_nhds (lt_add_of_pos_right (Vfun ξ Q) hε))).exists
  exact ⟨k m, hm⟩

/-! ### The measurable selection -/

/-- `k` is a `1/(n+1)`-near minimizer among the chart points, or there is none. -/
def NearMin (ξ : M → Measure V) (n : ℕ) (x : M) (k : ℕ) : Prop :=
  (∀ j, Wv ξ x (pt k) < Wv ξ x (pt j) + 1 / ((n : ℝ) + 1)) ∨
    ∀ k', ¬ ∀ j, Wv ξ x (pt k') < Wv ξ x (pt j) + 1 / ((n : ℝ) + 1)

theorem nearMin_exists (ξ : M → Measure V) (n : ℕ) (x : M) : ∃ k, NearMin ξ n x k := by
  by_cases h : ∃ k, ∀ j, Wv ξ x (pt k) < Wv ξ x (pt j) + 1 / ((n : ℝ) + 1)
  · obtain ⟨k, hk⟩ := h
    exact ⟨k, Or.inl hk⟩
  · push_neg at h
    exact ⟨0, Or.inr fun k' hk' => by obtain ⟨j, hj⟩ := h k'; exact (not_lt.2 hj) (hk' j)⟩

open Classical in
/-- The first near minimizer. -/
noncomputable def kSel (ξ : M → Measure V) (n : ℕ) (x : M) : ℕ := Nat.find (nearMin_exists ξ n x)

theorem measurableSet_nearMin (ξ : M → Measure V) (hξm : ∀ s, MeasurableSet s → Measurable fun x => ξ x s)
    (n k : ℕ) : MeasurableSet {x | NearMin ξ n x k} := by
  have hA : ∀ k, MeasurableSet {x | ∀ j, Wv ξ x (pt k) < Wv ξ x (pt j) + 1 / ((n : ℝ) + 1)} := by
    intro k
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun j =>
      measurableSet_lt (measurable_Wv ξ hξm _) ((measurable_Wv ξ hξm _).add_const _)
  have e : {x | NearMin ξ n x k} = {x | ∀ j, Wv ξ x (pt k) < Wv ξ x (pt j) + 1 / ((n : ℝ) + 1)} ∪
      ⋂ k', {x | ∀ j, Wv ξ x (pt k') < Wv ξ x (pt j) + 1 / ((n : ℝ) + 1)}ᶜ := by
    ext x
    simp only [NearMin, Set.mem_setOf_eq, Set.mem_union, Set.mem_iInter, Set.mem_compl_iff]
  rw [e]
  exact (hA k).union (MeasurableSet.iInter fun k' => (hA k').compl)

theorem measurable_kSel (ξ : M → Measure V) (hξm : ∀ s, MeasurableSet s → Measurable fun x => ξ x s)
    (n : ℕ) : Measurable (kSel ξ n) := by
  classical
  unfold kSel
  exact measurable_find (nearMin_exists ξ n) (measurableSet_nearMin ξ hξm n)

/-- The selected matrix: entrywise `liminf` of the selected chart points. -/
noncomputable def argminSel (ξ : M → Measure V) (x : M) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => liminf (fun n => pt (kSel ξ n x) i j) atTop

theorem measurable_argminSel (ξ : M → Measure V) (hξm : ∀ s, MeasurableSet s → Measurable fun x => ξ x s)
    (i j : Fin 2) : Measurable fun x => argminSel ξ x i j := by
  simp only [argminSel, Matrix.of_apply]
  exact Measurable.liminf fun n => (measurable_from_nat (f := fun k => pt k i j)).comp (measurable_kSel ξ hξm n)

/-- On a finite `ξ x` with a minimizer `Q`, the selected chart point is within `1/(n+1)` of the minimum. -/
theorem kSel_near (ξ : M → Measure V) (x : M) [IsFiniteMeasure (ξ x)] {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : IsMin (ξ x) Q) (n : ℕ) : Vfun (ξ x) (pt (kSel ξ n x)) ≤ Vfun (ξ x) Q + 1 / ((n : ℝ) + 1) := by
  classical
  have hW : ∀ k, Wv ξ x (pt k) = Vfun (ξ x) (pt k) := fun k => Wv_eq ξ x (pt_adm k)
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hex : ∃ k, ∀ j, Wv ξ x (pt k) < Wv ξ x (pt j) + 1 / ((n : ℝ) + 1) := by
    obtain ⟨k, hk⟩ := pt_approx (ξ x) hQ.1 hε
    refine ⟨k, fun j => ?_⟩
    rw [hW, hW]
    linarith [hQ.2 _ (pt_adm j)]
  have hspec : NearMin ξ n x (kSel ξ n x) := by
    unfold kSel
    convert Nat.find_spec (nearMin_exists ξ n x)
  rcases hspec with h | h
  · refine le_of_forall_pos_lt_add fun δ hδ => ?_
    obtain ⟨j, hj⟩ := pt_approx (ξ x) hQ.1 hδ
    have := h j
    rw [hW, hW] at this
    linarith
  · exact absurd hex (by push_neg; exact fun k => by simpa using h k)

/-- The single-measure fact the selection needs: an admissible sequence whose values come within `1/(n+1)` of
the minimum converges to the minimizer. -/
def MinSeqConv : Prop :=
  ∀ ξ : Measure V, IsProbabilityMeasure ξ → LineNull ξ → ∀ Q : Matrix (Fin 2) (Fin 2) ℝ, IsMin ξ Q →
    ∀ P : ℕ → Matrix (Fin 2) (Fin 2) ℝ, (∀ n, Adm (P n)) →
      (∀ n, Vfun ξ (P n) ≤ Vfun ξ Q + 1 / ((n : ℝ) + 1)) → Tendsto P atTop (𝓝 Q)

/-- `measurable_argmin` (l.807), from `MinSeqConv`. -/
theorem measurable_argmin_of_conv (hconv : MinSeqConv) (ξ : M → Measure V)
    (hξm : ∀ s, MeasurableSet s → Measurable fun x => ξ x s)
    (Q : M → Matrix (Fin 2) (Fin 2) ℝ) (E : Set M) (hE : MeasurableSet E)
    (hQ : ∀ x ∈ E, IsProbabilityMeasure (ξ x) → LineNull (ξ x) → IsMin (ξ x) (Q x)) :
    ∃ Q₀ : M → Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, Measurable fun x => Q₀ x i j) ∧
      ∀ x ∈ E, IsProbabilityMeasure (ξ x) → LineNull (ξ x) → Q₀ x = Q x := by
  refine ⟨argminSel ξ, measurable_argminSel ξ hξm, fun x hx hp hl => ?_⟩
  have hmin := hQ x hx hp hl
  have ht : Tendsto (fun n => pt (kSel ξ n x)) atTop (𝓝 (Q x)) :=
    hconv (ξ x) hp hl (Q x) hmin _ (fun n => pt_adm _) (fun n => kSel_near ξ x hmin n)
  ext i j
  simp only [argminSel, Matrix.of_apply]
  exact (((cont_entry i j).tendsto (Q x)).comp ht).liminf_eq


/-- `τ(Q,R) = tr (Q⁻¹R)` for admissible `Q`, `R` (symmetric entries). -/
def tau (Q R : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := Q 0 0 * R 1 1 + R 0 0 * Q 1 1 - 2 * Q 0 1 * R 0 1

theorem tau_self {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Adm Q) : tau Q Q = 2 := by
  have h := det_sym hQ
  unfold tau
  linarith

theorem continuous_tau (Q : Matrix (Fin 2) (Fin 2) ℝ) : Continuous fun R : Matrix (Fin 2) (Fin 2) ℝ => tau Q R := by
  unfold tau
  exact ((continuous_const.mul (cont_entry 1 1)).add ((cont_entry 0 0).mul continuous_const)).sub
    (continuous_const.mul (cont_entry 0 1))

/-- `tr R ≤ tr Q · τ(Q,R)`. -/
theorem trace_le {Q R : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Adm Q) (hR : Adm R) :
    R 0 0 + R 1 1 ≤ (Q 0 0 + Q 1 1) * tau Q R := by
  obtain ⟨ha, hd, -, -⟩ := entries hQ
  obtain ⟨ha', -, -, -⟩ := entries hR
  have h1 := det_sym hQ
  have h2 := det_sym hR
  have htau : tau Q R = Q 0 0 * R 1 1 + R 0 0 * Q 1 1 - 2 * Q 0 1 * R 0 1 := rfl
  set a := Q 0 0
  set b := Q 0 1
  set d := Q 1 1
  set a' := R 0 0
  set b' := R 0 1
  set d' := R 1 1
  set X := d ^ 2 + b ^ 2
  set Y := a ^ 2 + b ^ 2
  set Z := (a + d) * b
  set E := a' * X + d' * Y - 2 * b' * Z
  have hX : 0 < X := by positivity
  have hY : 0 < Y := by positivity
  have hid : X * a' * E = X * Y + (X * a' - Z * b') ^ 2 + b' ^ 2 * (X * Y - Z ^ 2) := by
    simp only [E]; linear_combination (X * Y) * h2
  have hXYZ : X * Y - Z ^ 2 = 1 := by
    simp only [X, Y, Z]; linear_combination (a * d - b * b + 1) * h1
  have hE : 0 ≤ E := by
    have hp : 0 < X * a' * E := by
      rw [hid, hXYZ]; nlinarith [sq_nonneg (X * a' - Z * b'), sq_nonneg b', mul_pos hX hY]
    have hXa : 0 < X * a' := mul_pos hX ha'
    exact (pos_of_mul_pos_right hp hXa.le).le
  have hdiff : (a + d) * tau Q R - (a' + d') = E := by
    rw [htau]
    simp only [E, X, Y, Z]
    linear_combination (a' + d') * h1
  linarith

/-- The geodesic midpoint `(Q+R)/√(2+τ)`. -/
noncomputable def mid (Q R : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt (2 + tau Q R))⁻¹ • (Q + R)

theorem tau_pos {Q R : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Adm Q) (hR : Adm R) : 0 < tau Q R := by
  have h := trace_le hQ hR
  have hr := add_pos (entries hR).1 (entries hR).2.1
  have hq := add_pos (entries hQ).1 (entries hQ).2.1
  by_contra hc
  push_neg at hc
  nlinarith

theorem mid_adm {Q R : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Adm Q) (hR : Adm R) : Adm (mid Q R) := by
  obtain ⟨-, -, hs, -⟩ := entries hQ
  obtain ⟨-, -, hs', -⟩ := entries hR
  have h1 := det_sym hQ
  have h2 := det_sym hR
  have hτ0 : 0 < 2 + tau Q R := by linarith [tau_pos hQ hR]
  set c := (Real.sqrt (2 + tau Q R))⁻¹ with hc
  have hc0 : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hτ0)
  refine ⟨?_, ?_⟩
  · first
    | exact (hQ.1.add hR.1).smul hc0
    | exact Matrix.PosDef.smul (hQ.1.add hR.1) hc0
  · show (c • (Q + R)).det = 1
    rw [Matrix.det_smul, Matrix.det_fin_two]
    simp only [Matrix.add_apply, Fintype.card_fin]
    rw [← hs, ← hs']
    have hcc : c ^ 2 * (2 + tau Q R) = 1 := by
      rw [hc, inv_pow, Real.sq_sqrt hτ0.le, inv_mul_cancel₀ hτ0.ne']
    simp only [tau] at hcc
    linear_combination hcc + c ^ 2 * h1 + c ^ 2 * h2

theorem tau_mid {Q R : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Adm Q) (hR : Adm R) :
    tau Q (mid Q R) = Real.sqrt (2 + tau Q R) := by
  have hτ0 : 0 < 2 + tau Q R := by linarith [tau_pos hQ hR]
  have hsq : 0 < Real.sqrt (2 + tau Q R) := Real.sqrt_pos.mpr hτ0
  have h1 := det_sym hQ
  set c := (Real.sqrt (2 + tau Q R))⁻¹ with hc
  have hm : mid Q R = c • (Q + R) := rfl
  have e : tau Q (mid Q R) = c * (2 + tau Q R) := by
    rw [hm]
    unfold tau
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    linear_combination (2 * c) * h1
  rw [e, hc, inv_mul_eq_div, Real.div_sqrt]

/-- Midpoint convexity of `𝒱_ξ`. -/
theorem vfun_mid (ξ : Measure V) [IsFiniteMeasure ξ] {Q R : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Adm Q)
    (hR : Adm R) : 2 * Vfun ξ (mid Q R) ≤ Vfun ξ Q + Vfun ξ R := by
  have h1 := det_sym hQ
  have h2 := det_sym hR
  have hτ0 : 0 < 2 + tau Q R := by linarith [tau_pos hQ hR]
  set c := (Real.sqrt (2 + tau Q R))⁻¹ with hc
  have hc0 : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hτ0)
  have hcc : c ^ 2 * (2 + tau Q R) = 1 := by
    rw [hc, inv_pow, Real.sq_sqrt hτ0.le, inv_mul_cancel₀ hτ0.ne']
  have hPq : ∀ v, qform (mid Q R) v = c * (qform Q v + qform R v) := fun v => qform_smul_add c Q R v
  have key : ∀ v : V, (qform Q v + qform R v) ^ 2 ≤ (2 + tau Q R) * qform Q v * qform R v := by
    intro v
    have k := key_alg (Q 0 0) (Q 0 1) (Q 1 1) (R 0 0) (R 0 1) (R 1 1) (v 0) (v 1) h1 h2
    rw [← qsym hQ v, ← qsym hR v] at k
    simp only [tau]
    nlinarith [k, sq_nonneg ((Q 0 0 * v 0 + Q 0 1 * v 1) * (R 0 1 * v 0 + R 1 1 * v 1)
      - (Q 0 1 * v 0 + Q 1 1 * v 1) * (R 0 0 * v 0 + R 0 1 * v 1))]
  have hpt : ∀ v : V, 2 * Real.log (qform (mid Q R) v / esq v) ≤
      Real.log (qform Q v / esq v) + Real.log (qform R v / esq v) := by
    intro v
    by_cases hv : v = 0
    · subst hv; simp [qform_zero]
    have he := esq_pos hv
    have hq := qpos hQ hv
    have hr := qpos hR hv
    have hm : 0 < c * (qform Q v + qform R v) / esq v := by positivity
    rw [hPq, ← Real.log_mul (div_pos hq he).ne' (div_pos hr he).ne', ← Real.log_rpow hm]
    apply Real.log_le_log (Real.rpow_pos_of_pos hm _)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow, mul_pow,
      div_mul_div_comm]
    rw [show esq v * esq v = esq v ^ 2 by ring]
    gcongr ?_ / _
    · have := key v
      calc c ^ 2 * (qform Q v + qform R v) ^ 2 ≤ c ^ 2 * ((2 + tau Q R) * qform Q v * qform R v) :=
            mul_le_mul_of_nonneg_left this (sq_nonneg c)
        _ = qform Q v * qform R v := by
            rw [show c ^ 2 * ((2 + tau Q R) * qform Q v * qform R v) =
              (c ^ 2 * (2 + tau Q R)) * (qform Q v * qform R v) by ring, hcc, one_mul]
  have iQ := integrable_logratio hQ ξ
  have iR := integrable_logratio hR ξ
  have iM := integrable_logratio (mid_adm hQ hR) ξ
  have e1 : ∫ v, 2 * Real.log (qform (mid Q R) v / esq v) ∂ξ = 2 * Vfun ξ (mid Q R) := by
    rw [integral_const_mul]; rfl
  have e2 : ∫ v, (Real.log (qform Q v / esq v) + Real.log (qform R v / esq v)) ∂ξ = Vfun ξ Q + Vfun ξ R :=
    integral_add iQ iR
  rw [← e1, ← e2]
  exact integral_mono (iM.const_mul 2) (iQ.add iR) hpt

/-- Pull `R` with `τ(Q,R) ≥ 3` into the band `3 ≤ τ ≤ 7`, without raising `𝒱 - 𝒱(Q)`. -/
theorem band (ξ : Measure V) [IsFiniteMeasure ξ] {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : IsMin ξ Q) :
    ∀ m : ℕ, ∀ R : Matrix (Fin 2) (Fin 2) ℝ, Adm R → 3 ≤ tau Q R → tau Q R ≤ 2 + 4 ^ m * 5 →
      ∃ S, Adm S ∧ 3 ≤ tau Q S ∧ tau Q S ≤ 7 ∧ Vfun ξ S ≤ Vfun ξ R := by
  intro m
  induction m with
  | zero =>
    intro R hR h3 h7
    exact ⟨R, hR, h3, by norm_num at h7; linarith, le_rfl⟩
  | succ m ih =>
    intro R hR h3 hm
    by_cases h7 : tau Q R ≤ 7
    · exact ⟨R, hR, h3, h7, le_rfl⟩
    push_neg at h7
    have hτ := tau_mid hQ.1 hR
    have hs9 : 3 < Real.sqrt (2 + tau Q R) := by
      rw [show (3 : ℝ) = Real.sqrt 9 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 + tau Q R by linarith)
    have hstep : tau Q (mid Q R) ≤ 2 + 4 ^ m * 5 := by
      rw [hτ]
      have hp : (4 : ℝ) ^ (m + 1) = 4 * 4 ^ m := by ring
      rw [hp] at hm
      nlinarith [Real.sqrt_nonneg (2 + tau Q R)]
    obtain ⟨S, hS, hS3, hS7, hSV⟩ := ih (mid Q R) (mid_adm hQ.1 hR) (by rw [hτ]; linarith) hstep
    have hconv := vfun_mid ξ hQ.1 hR
    have hle := hQ.2 R hR
    exact ⟨S, hS, hS3, hS7, by linarith⟩

theorem band' (ξ : Measure V) [IsFiniteMeasure ξ] {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : IsMin ξ Q)
    {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : Adm R) (h3 : 3 ≤ tau Q R) :
    ∃ S, Adm S ∧ 3 ≤ tau Q S ∧ tau Q S ≤ 7 ∧ Vfun ξ S ≤ Vfun ξ R := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (tau Q R) (by norm_num : (1 : ℝ) < 4)
  exact band ξ hQ m R hR h3 (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) m])

/-- A sequence of admissible metrics with bounded trace has a subsequence converging to an admissible metric. -/
theorem adm_subseq {B : ℝ} (R : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (hR : ∀ n, Adm (R n))
    (hB : ∀ n, R n 0 0 + R n 1 1 ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L, Adm L ∧ Tendsto (R ∘ φ) atTop (𝓝 L) := by
  have hB0 : 0 < B := lt_of_lt_of_le (add_pos (entries (hR 0)).1 (entries (hR 0)).2.1) (hB 0)
  set s : ℕ → ℝ := fun n => Real.sqrt (R n 0 0)
  set t : ℕ → ℝ := fun n => R n 0 1 / Real.sqrt (R n 0 0)
  have hch : ∀ n, chart (s n) (t n) = R n := fun n => chart_surj (hR n)
  have hmem : ∀ n, (s n, t n) ∈ Set.Icc (Real.sqrt B⁻¹) (Real.sqrt B) ×ˢ Set.Icc (-Real.sqrt B) (Real.sqrt B) := by
    intro n
    obtain ⟨ha, hd, -, -⟩ := entries (hR n)
    have hdet := det_sym (hR n)
    have hb := hB n
    have hA : R n 0 0 ≤ B := by linarith
    have hD : R n 1 1 ≤ B := by linarith
    have hlow : B⁻¹ ≤ R n 0 0 := by
      rw [inv_le_iff_one_le_mul₀ hB0]
      nlinarith [sq_nonneg (R n 0 1)]
    have ht2 : t n ^ 2 ≤ B := by
      simp only [t]
      rw [div_pow, Real.sq_sqrt ha.le, div_le_iff₀ ha]
      nlinarith
    refine ⟨⟨Real.sqrt_le_sqrt hlow, Real.sqrt_le_sqrt hA⟩, ?_⟩
    exact abs_le.1 (Real.abs_le_sqrt ht2)
  obtain ⟨p, hp, φ, hφ, hlim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hmem
  have hp1 : 0 < p.1 := lt_of_lt_of_le (Real.sqrt_pos.2 (inv_pos.2 hB0)) hp.1.1
  have h1 : Tendsto (fun n => s (φ n)) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have h2 : Tendsto (fun n => t (φ n)) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
  refine ⟨φ, hφ, chart p.1 p.2, chart_adm hp1.ne' _, ?_⟩
  have := chart_tendsto hp1.ne' h1 h2
  simpa [Function.comp_def, hch] using this

/-- A limit of near-minimizers is the minimizer. -/
theorem limit_is_min (ξ : Measure V) [IsProbabilityMeasure ξ] (hξ : LineNull ξ) {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : IsMin ξ Q) (R : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (hR : ∀ n, Adm (R n)) {L : Matrix (Fin 2) (Fin 2) ℝ}
    (hL : Adm L) (hRL : Tendsto R atTop (𝓝 L)) (hV : Tendsto (fun n => Vfun ξ (R n)) atTop (𝓝 (Vfun ξ Q))) :
    L = Q := by
  have hw : Tendsto R atTop (𝓝[{Q | Adm Q}] L) :=
    tendsto_nhdsWithin_iff.2 ⟨hRL, Filter.Eventually.of_forall hR⟩
  have hc := ((vfun_continuous ξ L hL).tendsto).comp hw
  have heq : Vfun ξ L = Vfun ξ Q := tendsto_nhds_unique hc hV
  exact min_unique ξ hξ L Q ⟨hL, fun Q' hQ' => heq ▸ hQ.2 Q' hQ'⟩ hQ

theorem squeeze_V {a : ℕ → ℝ} {V₀ : ℝ} (g : ℕ → ℕ) (hg : ∀ n, n ≤ g n) (h0 : ∀ n, V₀ ≤ a n)
    (h1 : ∀ n, a n ≤ V₀ + 1 / ((g n : ℝ) + 1)) : Tendsto a atTop (𝓝 V₀) := by
  have hup : Tendsto (fun n : ℕ => V₀ + 1 / ((n : ℝ) + 1)) atTop (𝓝 V₀) := by
    have h := (tendsto_const_nhds (x := V₀)).add tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup h0 fun n => (h1 n).trans ?_
  have hn : ((n : ℝ) + 1) ≤ (g n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right (hg n) 1
  have := one_div_le_one_div_of_le (by positivity) hn
  linarith

theorem minSeqConv : MinSeqConv := by
  intro ξ hp hξ Q hQ P hP hPV
  have hlow : ∀ n, Vfun ξ Q ≤ Vfun ξ (P n) := fun n => hQ.2 _ (hP n)
  -- eventually `τ(Q, P n) < 3`
  have hev : ∀ᶠ n in atTop, tau Q (P n) < 3 := by
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    simp only [not_lt] at hcon
    obtain ⟨ψ, hψ, hψ3⟩ := Filter.extraction_of_frequently_atTop hcon
    choose S hS hS3 hS7 hSV using fun n => band' ξ hQ (hP (ψ n)) (hψ3 n)
    have hBd : ∀ n, S n 0 0 + S n 1 1 ≤ (Q 0 0 + Q 1 1) * 7 := fun n =>
      (trace_le hQ.1 (hS n)).trans (mul_le_mul_of_nonneg_left (hS7 n)
        (add_pos (entries hQ.1).1 (entries hQ.1).2.1).le)
    obtain ⟨φ, hφ, L, hL, hlim⟩ := adm_subseq S hS hBd
    have hV : Tendsto (fun n => Vfun ξ (S (φ n))) atTop (𝓝 (Vfun ξ Q)) :=
      squeeze_V (fun n => ψ (φ n)) (fun n => (hφ.id_le n).trans (hψ.id_le (φ n)))
        (fun n => hQ.2 _ (hS (φ n))) (fun n => (hSV (φ n)).trans (hPV (ψ (φ n))))
    have hLQ := limit_is_min ξ hξ hQ (S ∘ φ) (fun n => hS (φ n)) hL hlim hV
    have h3 : 3 ≤ tau Q L :=
      ge_of_tendsto (((continuous_tau Q).tendsto L).comp hlim) (Filter.Eventually.of_forall fun n => hS3 (φ n))
    rw [hLQ, tau_self hQ.1] at h3
    norm_num at h3
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1 (hns.eventually_ge_atTop N)
  set R : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun n => P (ns (n + N2))
  have hBd : ∀ n, R n 0 0 + R n 1 1 ≤ (Q 0 0 + Q 1 1) * 3 := fun n =>
    (trace_le hQ.1 (hP _)).trans (mul_le_mul_of_nonneg_left (hN _ (hN2 _ (Nat.le_add_left _ _))).le
      (add_pos (entries hQ.1).1 (entries hQ.1).2.1).le)
  obtain ⟨φ, hφ, L, hL, hlim⟩ := adm_subseq R (fun n => hP _) hBd
  -- the values along the subsequence tend to the minimum
  have hns' : Tendsto (fun n => ns (φ n + N2)) atTop atTop :=
    hns.comp (tendsto_atTop_mono (fun n => Nat.le_add_right (φ n) N2) hφ.tendsto_atTop)
  have hV : Tendsto (fun n => Vfun ξ (R (φ n))) atTop (𝓝 (Vfun ξ Q)) := by
    have hd : Tendsto (fun n => (1 : ℝ) / ((ns (φ n + N2) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hns'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => hlow _)
      (fun n => hPV _)
    have h := (tendsto_const_nhds (x := Vfun ξ Q)).add hd
    simpa using h
  have hLQ := limit_is_min ξ hξ hQ (R ∘ φ) (fun n => hP _) hL hlim hV
  refine ⟨fun n => φ n + N2, ?_⟩
  rw [← hLQ]
  exact hlim

/-- `measurable_argmin` (l.807), the exact statement of `FedV8ProjMetric48.measurable_argmin`. -/
theorem measurable_argmin_s07 (ξ : M → Measure V) (hξm : ∀ s, MeasurableSet s → Measurable fun x => ξ x s)
    (Q : M → Matrix (Fin 2) (Fin 2) ℝ) (E : Set M) (hE : MeasurableSet E)
    (hQ : ∀ x ∈ E, IsProbabilityMeasure (ξ x) → LineNull (ξ x) → IsMin (ξ x) (Q x)) :
    ∃ Q₀ : M → Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, Measurable fun x => Q₀ x i j) ∧
      ∀ x ∈ E, IsProbabilityMeasure (ξ x) → LineNull (ξ x) → Q₀ x = Q x :=
  measurable_argmin_of_conv minSeqConv ξ hξm Q E hE hQ

end ArgminS07

/-- l.807: the minimizer depends measurably on a measurable family. -/
theorem measurable_argmin (ξ : M → Measure V) (hξm : ∀ s, MeasurableSet s → Measurable fun x => ξ x s)
    (Q : M → Matrix (Fin 2) (Fin 2) ℝ) (E : Set M) (hE : MeasurableSet E)
    (hQ : ∀ x ∈ E, IsProbabilityMeasure (ξ x) → LineNull (ξ x) → IsMin (ξ x) (Q x)) :
    ∃ Q₀ : M → Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, Measurable fun x => Q₀ x i j) ∧
      ∀ x ∈ E, IsProbabilityMeasure (ξ x) → LineNull (ξ x) → Q₀ x = Q x :=
  measurable_argmin_s07 ξ hξm Q E hE hQ

/-- An a.e. statement on an invariant set becomes an everywhere statement on an invariant subset of the same
measure (intersect over the two-sided orbit). -/
theorem shrink (S : Setting M) (E : Set M) (hE : MeasurableSet E) (hinv : S.f ⁻¹' E = E)
    (P : M → Prop) (hP : ∀ᵐ x ∂S.m, x ∈ E → P x) :
    ∃ E' ⊆ E, MeasurableSet E' ∧ S.m E' = S.m E ∧ S.f ⁻¹' E' = E' ∧ ∀ x ∈ E', P x := by
  classical
  have hmp : MeasurePreserving S.f S.m S.m := ⟨S.f.measurable, S.inv⟩
  have hmps : MeasurePreserving S.f.symm S.m S.m := MeasurePreserving.symm S.f hmp
  set N := toMeasurable S.m {x | ¬ (x ∈ E → P x)} with hN
  have hN0 : S.m N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.mp hP
  set G := E \ N with hG
  have hGm : MeasurableSet G := hE.diff (measurableSet_toMeasurable _ _)
  have hGP : ∀ x ∈ G, P x := by
    intro x hx
    by_contra hc
    exact hx.2 (subset_toMeasurable _ _ (show x ∈ {x | ¬(x ∈ E → P x)} from fun h => hc (h hx.1)))
  have hf1 : ∀ x, x ∈ E → S.f x ∈ E := fun x hx => by
    have : x ∈ S.f ⁻¹' E := by rw [hinv]; exact hx
    exact this
  have hs1 : ∀ x, x ∈ E → S.f.symm x ∈ E := fun x hx => by
    have : S.f.symm x ∈ S.f ⁻¹' E := by simp [hx]
    rw [hinv] at this; exact this
  have hfn : ∀ n x, x ∈ E → (⇑S.f)^[n] x ∈ E := by
    intro n; induction n with
    | zero => intro x hx; exact hx
    | succ k ih => intro x hx; rw [Function.iterate_succ_apply']; exact hf1 _ (ih x hx)
  have hsn : ∀ n x, x ∈ E → (⇑S.f.symm)^[n] x ∈ E := by
    intro n; induction n with
    | zero => intro x hx; exact hx
    | succ k ih => intro x hx; rw [Function.iterate_succ_apply']; exact hs1 _ (ih x hx)
  set E' := ⋂ n : ℕ, ((⇑S.f)^[n] ⁻¹' G ∩ (⇑S.f.symm)^[n] ⁻¹' G) with hE'
  have hmem : ∀ x, x ∈ E' ↔ ∀ n : ℕ, (⇑S.f)^[n] x ∈ G ∧ (⇑S.f.symm)^[n] x ∈ G := by
    intro x; simp only [hE', Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
  have hsub : E' ⊆ E := fun x hx => ((hmem x).mp hx 0).1.1
  have hE'm : MeasurableSet E' :=
    MeasurableSet.iInter fun n => (S.f.measurable.iterate n hGm).inter (S.f.symm.measurable.iterate n hGm)
  refine ⟨E', hsub, hE'm, ?_, ?_, fun x hx => hGP x ((hmem x).mp hx 0).1⟩
  · have hcov : E \ E' ⊆ ⋃ n : ℕ, ((⇑S.f)^[n] ⁻¹' N ∪ (⇑S.f.symm)^[n] ⁻¹' N) := by
      intro x hx
      have hx2 : ¬ ∀ n : ℕ, (⇑S.f)^[n] x ∈ G ∧ (⇑S.f.symm)^[n] x ∈ G := fun h => hx.2 ((hmem x).mpr h)
      push_neg at hx2
      obtain ⟨n, hn⟩ := hx2
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      by_cases h1 : (⇑S.f)^[n] x ∈ G
      · right
        have h2 := hn h1
        show (⇑S.f.symm)^[n] x ∈ N
        by_contra h3; exact h2 ⟨hsn n x hx.1, h3⟩
      · left
        show (⇑S.f)^[n] x ∈ N
        by_contra h3; exact h1 ⟨hfn n x hx.1, h3⟩
    have hnull : S.m (E \ E') = 0 :=
      measure_mono_null hcov (measure_iUnion_null fun n => measure_union_null
        ((hmp.iterate n).quasiMeasurePreserving.preimage_null hN0)
        ((hmps.iterate n).quasiMeasurePreserving.preimage_null hN0))
    have hle := measure_union_le (μ := S.m) E' (E \ E')
    rw [Set.union_diff_cancel hsub, hnull, add_zero] at hle
    exact le_antisymm (measure_mono hsub) hle
  · ext x
    rw [Set.mem_preimage, hmem (S.f x), hmem x]
    constructor
    · intro h n
      constructor
      · rcases n with _ | k
        · have := (h 1).2
          simpa only [Function.iterate_one, Function.iterate_zero, id_eq,
            MeasurableEquiv.symm_apply_apply] using this
        · rw [Function.iterate_succ_apply]; exact (h k).1
      · have := (h (n + 1)).2
        rwa [Function.iterate_succ_apply, MeasurableEquiv.symm_apply_apply] at this
    · intro h n
      constructor
      · have := (h (n + 1)).1
        rwa [Function.iterate_succ_apply] at this
      · rcases n with _ | k
        · have := (h 1).1
          simpa only [Function.iterate_one, Function.iterate_zero, id_eq] using this
        · rw [Function.iterate_succ_apply, MeasurableEquiv.symm_apply_apply]; exact (h k).2

/-- `lem:projectivemetric`, from the three analytic cores `exists_unique_min`, `Vfun_push`, `measurable_argmin`. -/
theorem projective_metric (S : Setting M) (h : EquivariantFamily S) : HasMetric S := by
  classical
  obtain ⟨E, ξ, hEm, hE0, hEinv, hξm, hae⟩ := h
  obtain ⟨E', -, hE'm, hmeas, hinv', hP⟩ := shrink S E hEm hEinv
    (fun x => IsProbabilityMeasure (ξ x) ∧ LineNull (ξ x) ∧ ξ (S.f x) = (ξ x).map (projAct (S.A x))) hae
  let Q : M → Matrix (Fin 2) (Fin 2) ℝ := fun x =>
    if hx : IsProbabilityMeasure (ξ x) ∧ LineNull (ξ x) then
      (@exists_unique_min (ξ x) hx.1 hx.2).exists.choose else 1
  have hQmin : ∀ x (hx : IsProbabilityMeasure (ξ x) ∧ LineNull (ξ x)), IsMin (ξ x) (Q x) := by
    intro x hx
    simp only [Q, dif_pos hx]
    exact (@exists_unique_min (ξ x) hx.1 hx.2).exists.choose_spec
  obtain ⟨Q₀, hQ₀m, hQ₀⟩ := measurable_argmin ξ hξm Q E' hE'm (fun x _ hp hl => hQmin x ⟨hp, hl⟩)
  refine ⟨E', Q₀, hE'm, by rw [hmeas]; exact hE0, hinv', hQ₀m, fun x hx => ?_⟩
  obtain ⟨hp, hl, heq⟩ := hP x hx
  have hfx : S.f x ∈ E' := by
    have : x ∈ S.f ⁻¹' E' := by rw [hinv']; exact hx
    exact this
  obtain ⟨hp', hl', -⟩ := hP (S.f x) hfx
  have m1 : IsMin (ξ x) (Q₀ x) := by rw [hQ₀ x hx hp hl]; exact hQmin x ⟨hp, hl⟩
  have m2 : IsMin (ξ (S.f x)) (Q₀ (S.f x)) := by rw [hQ₀ (S.f x) hfx hp' hl']; exact hQmin _ ⟨hp', hl'⟩
  rw [heq] at m2
  haveI := hp
  exact ⟨m1.1.1, m1.1.2, argmin_push (ξ x) hl (S.A x) (S.det1 x) (Q₀ x) (Q₀ (S.f x)) m1 m2⟩

end FedV8ProjMetric48
