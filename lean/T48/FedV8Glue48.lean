import T48.FedV8ProjMetric48
import T48.FedV8CocycleCond48
/-!
The singular-cocycle corollary with the projective-metric lemma supplied by its Lean proof.
The remaining hypothesis is the no-metric proposition.
-/
open MeasureTheory FedV8CocycleSlice

theorem cor_singular_from_nometric {M : Type*} [MeasurableSpace M] (S : Setting M)
    (hNo : ¬ HasMetric S) (μ : Measure (M × V)) [IsFiniteMeasure μ] (hμ : μ.map S.D = μ) :
    μ ⟂ₘ S.m.prod S.θ :=
  FedV8CocycleCond48.cor_singular_from_cited S (FedV8ProjMetric48.projective_metric S) hNo μ hμ

#print axioms cor_singular_from_nometric
