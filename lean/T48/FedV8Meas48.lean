import T48.FedV8Cont48

/-!
Federico v11, lem:finite: measurability of x ↦ log ||A_E^{(n)}(x)|| from measurability of the
entries a, b, c, d and of T (the paper's "A measurable"). No measurable structure on matrices is
used: log ||A_E^{(n)}(x)|| is log of a continuous function of the 4n real entries read along the
orbit, and those entries depend measurably on x.
  lg_measurable   general form, A(y) = M(u(y)) with M continuous and u measurable
  lem_finite'''   lem:finite with the measurability of the log-norms discharged.
-/

open MeasureTheory Finset
open scoped Matrix.Norms.L2Operator

namespace FedV8Meas48

open FedV8Subadd48 FedV8Finite48 FedV8LgInt48 FedV8NormEntry48

/-- Matrices read from a finite table of entries, the identity past index n. -/
noncomputable def Mfun {n : ℕ} (M : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ) (w : Fin n → Fin 4 → ℝ)
    (i : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if h : i < n then M (w ⟨i, h⟩) else 1

lemma prod_congr (A B : ℕ → Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) (h : ∀ i < n, A i = B i) :
    prod A n = prod B n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prod]
    rw [h n (Nat.lt_succ_self n), ih (fun i hi => h i (by omega))]

lemma Pcont (M : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ) (hM : Continuous M) (n : ℕ) :
    Continuous (fun w : Fin n → Fin 4 → ℝ => ‖prod (Mfun M w) n‖) := by
  have key : ∀ k, Continuous (fun w : Fin n → Fin 4 → ℝ => prod (Mfun M w) k) := by
    intro k
    induction k with
    | zero => simp only [prod]; exact continuous_const
    | succ k ih =>
      simp only [prod]
      refine Continuous.mul ?_ ih
      by_cases h : k < n
      · simp only [Mfun, dif_pos h]
        exact hM.comp (continuous_apply _)
      · simp only [Mfun, dif_neg h]
        exact continuous_const
  exact (key n).norm

variable {X : Type*} [MeasurableSpace X]

theorem lg_measurable (M : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ) (hM : Continuous M)
    (u : X → Fin 4 → ℝ) (hu : Measurable u) (T : X → X) (hT : Measurable T) (n : ℕ) :
    Measurable (fun x => Real.log ‖prod (Aorb (fun y => M (u y)) T x) n‖) := by
  have hw : Measurable (fun x => (fun i : Fin n => u (T^[i.val] x))) := by
    refine measurable_pi_lambda _ (fun i => ?_)
    show Measurable (fun x => u (T^[i.val] x))
    exact hu.comp (hT.iterate i.val)
  have heq : ∀ x, prod (Aorb (fun y => M (u y)) T x) n
      = prod (Mfun M (fun i : Fin n => u (T^[i.val] x))) n :=
    fun x => prod_congr _ _ n (fun i hi => by simp [Aorb, Mfun, hi])
  simp_rw [heq]
  exact Real.measurable_log.comp ((Pcont M hM n).measurable.comp hw)

/-- A_E as a continuous function of the four entries. -/
noncomputable def ME (E : ℂ) (w : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(w 0 : ℂ) - E * w 1, w 1; w 2 - E * w 3, w 3]

lemma ME_cont (E : ℂ) : Continuous (ME E) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [ME] <;> fun_prop

lemma FE_ME (a b c d : X → ℝ) (E : ℂ) :
    FE a b c d E = fun y => ME E ![a y, b y, c y, d y] := by
  funext y
  ext p q
  fin_cases p <;> fin_cases q <;> simp [FE, ME]

theorem lg_FE_measurable (a b c d : X → ℝ) (ha : Measurable a) (hb : Measurable b)
    (hc : Measurable c) (hd : Measurable d) (T : X → X) (hT : Measurable T) (E : ℂ) (n : ℕ) :
    Measurable (lg (FE a b c d E) T n) := by
  have hu : Measurable (fun y => ![a y, b y, c y, d y]) := by
    rw [measurable_pi_iff]
    intro i
    fin_cases i <;> simpa
  unfold lg
  rw [FE_ME]
  exact lg_measurable (ME E) (ME_cont E) _ hu T hT n

/-- lem:finite: the paper's hypotheses (A measurable with det 1, log ||A||, log |b| ∈ L^1), with
b ≠ 0 almost everywhere as in the paper; Σ D_j summable and measurability of the eigenvalue counts
still assumed. -/
theorem lem_finite''' (ν : Measure X) [IsProbabilityMeasure ν] (a b c d : X → ℝ)
    (ha : Measurable a) (hbm : Measurable b) (hc : Measurable c) (hd : Measurable d)
    (T : X → X) (hT : MeasurePreserving T ν ν) (hdet : ∀ y, a y * d y - b y * c y = 1)
    (hb : ∀ᵐ y ∂ν, b y ≠ 0) (L : ℕ → ℕ) (hL : ∀ j, 0 < L j)
    (hlogb : Integrable (fun x => Real.log |b x|) ν)
    (hlogA : Integrable (fun x => Real.log ‖A0 a b c d x‖) ν)
    (hm : ∀ (j M : ℕ), AEStronglyMeasurable (FedV8OrbitGen48.gc (phiF a b d T) (psiF b T) T M
      (-Real.exp (-(j : ℝ))) (Real.exp (-(j : ℝ)))) ν)
    (hsum : Summable (Dj a b d T ν L)) :
    (∫ x, Real.log |b x| ∂ν) - ∑' j, Dj a b d T ν L j ≤ ⨅ n, fn a b c d T ν n 0 :=
  FedV8Cont48.lem_finite'' ν a b c d T hT hdet hb L hL hlogb hlogA
    (fun E n => (lg_FE_measurable a b c d ha hbm hc hd T hT.measurable E n).aestronglyMeasurable)
    hm hsum

end FedV8Meas48

