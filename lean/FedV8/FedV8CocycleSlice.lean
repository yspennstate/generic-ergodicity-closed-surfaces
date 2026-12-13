import Mathlib

/-!
Vertical slice 2, second form: Corollary `cor:singular` of the paper over real objects.

Objects. A measure-preserving invertible map `f` of a probability space `(M, m)` and its derivative cocycle
`A : M → GL(2,ℝ)` with `det A x = ±1` (area-preserving in area-orthonormal frames; `-1` for an orientation-reversing map). Tangent fibres are `V = Fin 2 → ℝ`; the projective derivative acts on
`M × V` by `𝒟 (x, v) = (f x, (‖v‖ / ‖A x v‖) • A x v)`, which rescales `A x v` back to the length of `v` and so
acts on directions exactly as `ℙ(Df)` does, on the double cover of `ℙ(TM)` by unit vectors. Projective volume is
`ν = m × θ` with `θ` a finite angular measure on `V`.

Fields that are basic measure facts, not cited and not proved in the paper: `D` is a measurable equivalence
(`D_spec` ties it to the formula above), and `null_fwd`, `null_bwd` (the paper's Fubini parenthesis, l.819).

`HasMetric` is a definition: an invariant set `E` of positive measure and a measurable field `Q` of positive
definite determinant-one matrices with `(A x)ᵀ Q (f x) (A x) = Q x` on `E`.

Two hypotheses of `cor_singular`, both stated over these objects:
  * `hPM`: `lem:projectivemetric` (l.799) as the paper states it: a measurable family of nonatomic probabilities
    on the fibres, equivariant under the projective derivative over an invariant set of positive area, gives a
    finite invariant metric of determinant one.
  * `hCond`: the corollary's own step (l.819, "Its normalized conditional probabilities on {w > 0} are nonatomic
    and equivariant"; nonatomic on P(T_xM) means no mass on any line through 0): a nonzero invariant finite
    measure on `M × V`, absolutely continuous with respect to `ν`,
    yields such a family. THIS IS A STEP OF THE COROLLARY'S PROOF AND IS NOT YET PROVED; it is isolated here as
    the one remaining statement, to be proved from `ProbabilityTheory.condKernel`.
  * `hNo`: `prop:nometric` (l.786).
So `cor_singular` below reduces the corollary to `hCond`; it does not prove it.
-/

namespace FedV8CocycleSlice

open MeasureTheory Measure

abbrev V := Fin 2 → ℝ

/-- The fibre action: rescale `B v` to the length of `v`. -/
noncomputable def projAct (B : Matrix (Fin 2) (Fin 2) ℝ) (v : V) : V :=
  (‖v‖ / ‖B.mulVec v‖) • B.mulVec v

structure Setting (M : Type*) [MeasurableSpace M] where
  f : M ≃ᵐ M
  m : Measure M
  prob : IsProbabilityMeasure m
  inv : m.map f = m
  A : M → Matrix (Fin 2) (Fin 2) ℝ
  det1 : ∀ x, (A x).det = 1 ∨ (A x).det = -1
  θ : Measure V
  θfin : IsFiniteMeasure θ
  θnolines : ∀ v : V, θ (Set.range fun t : ℝ => t • v) = 0
  D : (M × V) ≃ᵐ (M × V)
  D_spec : ∀ x v, D (x, v) = (f x, projAct (A x) v)
  null_fwd : (m.prod θ).map D ≪ m.prod θ
  null_bwd : (m.prod θ).map D.symm ≪ m.prod θ

variable {M : Type*} [MeasurableSpace M]

/-- A finite invariant measurable metric of determinant one on an invariant set of positive measure. -/
def HasMetric (S : Setting M) : Prop :=
  ∃ (E : Set M) (Q : M → Matrix (Fin 2) (Fin 2) ℝ), MeasurableSet E ∧ S.m E ≠ 0 ∧ S.f ⁻¹' E = E ∧
    (∀ i j, Measurable fun x => Q x i j) ∧
    ∀ x ∈ E, (Q x).PosDef ∧ (Q x).det = 1 ∧ (S.A x).transpose * Q (S.f x) * S.A x = Q x

/-- The hypothesis of `lem:projectivemetric`: a measurable family of nonatomic fibre probabilities,
equivariant under the projective derivative, over an invariant set of positive measure. -/
def EquivariantFamily (S : Setting M) : Prop :=
  ∃ (E : Set M) (ξ : M → Measure V), MeasurableSet E ∧ S.m E ≠ 0 ∧ S.f ⁻¹' E = E ∧
    (∀ s, MeasurableSet s → Measurable fun x => ξ x s) ∧
    ∀ᵐ x ∂S.m, x ∈ E → IsProbabilityMeasure (ξ x) ∧ (∀ v : V, ξ x (Set.range fun t : ℝ => t • v) = 0) ∧
      ξ (S.f x) = (ξ x).map (projAct (S.A x))

theorem ac_part_invariant {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (T : X ≃ᵐ X) (hμ : μ.map T = μ) (hν : ν.map T ≪ ν) (hν' : ν.map T.symm ≪ ν) :
    (ν.withDensity (μ.rnDeriv ν)).map T = ν.withDensity (μ.rnDeriv ν) := by
  set a := ν.withDensity (μ.rnDeriv ν) with ha
  set s := μ.singularPart ν with hs
  have hdec : μ = s + a := haveLebesgueDecomposition_add μ ν
  haveI : IsFiniteMeasure a := isFiniteMeasure_of_le μ (withDensity_rnDeriv_le μ ν)
  have hsing : (s.map T) ⟂ₘ ν := by
    obtain ⟨S, hSm, hsS, hνS⟩ := mutuallySingular_singularPart μ ν
    refine ⟨T.symm ⁻¹' S, T.symm.measurable hSm, ?_, ?_⟩
    · rw [MeasurableEquiv.map_apply]
      have : T ⁻¹' (T.symm ⁻¹' S) = S := by ext x; simp
      rw [this]; exact hsS
    · have : (T.symm ⁻¹' S)ᶜ = T.symm ⁻¹' Sᶜ := by ext x; simp
      rw [this, ← MeasurableEquiv.map_apply]
      exact hν' hνS
  have hac : a.map T ≪ ν :=
    ((withDensity_absolutelyContinuous ν (μ.rnDeriv ν)).map T.measurable).trans hν
  have hsplit : μ = s.map T + ν.withDensity ((a.map T).rnDeriv ν) := by
    rw [withDensity_rnDeriv_eq (a.map T) ν hac]
    conv_lhs => rw [← hμ, hdec]
    rw [Measure.map_add _ _ T.measurable]
  have key := eq_withDensity_rnDeriv (measurable_rnDeriv (a.map T) ν) hsing hsplit
  rw [withDensity_rnDeriv_eq (a.map T) ν hac] at key
  exact key

/-- `cor:singular`, reduced to the corollary's conditionals step `hCond`. -/
theorem cor_singular (S : Setting M)
    (hCond : ∀ η : Measure (M × V), IsFiniteMeasure η → η.map S.D = η → η ≪ S.m.prod S.θ → η ≠ 0 →
      EquivariantFamily S)
    (hPM : EquivariantFamily S → HasMetric S) (hNo : ¬ HasMetric S)
    (μ : Measure (M × V)) [IsFiniteMeasure μ] (hμ : μ.map S.D = μ) : μ ⟂ₘ S.m.prod S.θ := by
  haveI := S.prob
  haveI := S.θfin
  set ν := S.m.prod S.θ with hν
  set a := ν.withDensity (μ.rnDeriv ν) with ha
  haveI : IsFiniteMeasure a := isFiniteMeasure_of_le μ (withDensity_rnDeriv_le μ ν)
  have hinv : a.map S.D = a := ac_part_invariant μ ν S.D hμ S.null_fwd S.null_bwd
  have hac : a ≪ ν := withDensity_absolutelyContinuous _ _
  have ha0 : a = 0 := by
    by_contra hne
    exact hNo (hPM (hCond a inferInstance hinv hac hne))
  have hdec : μ = μ.singularPart ν + a := haveLebesgueDecomposition_add μ ν
  rw [ha0, add_zero] at hdec
  rw [hdec]
  exact mutuallySingular_singularPart μ ν

end FedV8CocycleSlice
