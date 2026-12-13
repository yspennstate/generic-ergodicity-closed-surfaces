# Generic ergodicity on closed surfaces

Joshua Paik, Federico Rodriguez Hertz, Yitzchak Shmalo

We give an argument for density, in the C^1 topology, of conservative surface diffeomorphisms having a hyperbolic ergodic component of arbitrarily large measure. The argument uses a spectral estimate for induced derivative cocycles, a Rokhlin tower with large derivative returns, and a perturbative merger of Pesin homoclinic classes. The proposed approximation statement implies generic ergodicity.

Zenodo: https://doi.org/10.5281/zenodo.25155776

- `generic-ergodicity-closed-surfaces.tex`, `.pdf`: the paper.
- `lean/`: Lean 4 files (v4.37.0-rc1, Mathlib commit 31ce06eaadf4a200c0e1407c5f10953cf606b8f8) for quantitative steps of the proof.

| Paper result | Lean module | What is proved |
|---|---|---|
| Lemma (buffered tiles) | `FedV8BufferedTiles48` | the bounded overlap constant and the lower bound on tile sizes near a curve, in the maximum norm |
| Lemma (projective metric) | `FedV8ProjMetric48` | unique minimizer of the log-quadratic functional, its equivariance, measurability of the minimizers, and the invariant set |
| Corollary (singular cocycle) | `FedV8CocycleCond48` | the disintegration step of the corollary |
| Corollary (singular cocycle) | `FedV8Glue48` | the corollary with the projective-metric lemma supplied by its Lean proof |
| Lemma (finite) | `FedV8Meas48` | measurability of the log-norms |

The standing assumptions of the paper are fields of the structure `Setting` in `FedV8CocycleSlice`. The dynamical inputs the paper cites (Pesin theory, the Katok closing lemma, the Bonatti-Crovisier connecting results) are not formalized; where a step depends on them, they appear as hypotheses of the Lean statement.

These modules import further modules of the same development (for example `T48.FedV8Cont48`) that are not in this folder, so `lean/` does not build on its own.
