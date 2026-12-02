# The critical scaling regime of a locally regulated branching random walk

Lean 4 development and paper on the conjecture of §1.2 of
P. Maillard, G. Raoul and J. Tourniaire,
[*Spreading speed of locally regulated population models in macroscopically
heterogeneous environments*](https://arxiv.org/html/2105.06985v3#S1.SS2)
(arXiv:2105.06985v3).

A lattice population has carrying capacity `K` per site and lives in an
environment that varies on the scale `1/ε`. The conjecture states that, when
`ε log K = κ`, the rescaled logarithmic density converges to a variational
formula with a cutoff at `κ`.

![The formula predicts a large population where the process is empty](paper/figures/formula_vs_process.png)

## Results

The source states the conjecture informally. These results refer to the precise
formulation described below.

| Growth rates | Formula | Declaration |
| --- | --- | --- |
| Continuous, bounded, uniformly positive | **holds** for every `κ > 0` | `Lip2105.continuous_solution` |
| Smooth (Definition 3), also with a jump at time zero | **holds** | `Lip2105.smooth_v3_solution` |
| Separated Lipschitz interfaces, value at most the larger trace | **holds** | `Lip2105.piecewise_separated_interfaces_solution` |
| Curves that cross or merge, contact boundary of measure zero | **holds** | `Lip2105.contact_interfaces_solution` |
| Regulated spatial rates with the trace condition | **holds** | `Lip2105.regulated_spatial_solution` |
| Band with rate 2 inside and 1 outside, 1-Lipschitz half width | **holds** | `Lip2105.fixed_band_solution` |
| Good rates (Definition 4): rate 18 at a single spatial point | **fails** | `StationarySpike2105.stationary_spike_disproof` |
| Good rates: rate 2 on the line `y = 3s` | **fails**, uniformly over fine meshes | `Refute2105.disproof` |

For the line rate with `κ = 3`, at `(t, x) = (1, 3)`: with `K = 10^60` the formula
predicts about `10^10` individuals, while the probability that there is even one
is below `3·10^-6`.

**Open:** a necessary and sufficient condition for rates with jumps.

## The formulation

* `K` individuals at the origin (the source starts the limit equation from a point
  source);
* offspring laws increasing in the rate, never zero, with mean `1 + a Δt`;
* `K → ∞` with the mesh fixed, then `Δt → 0` with `Δx/Δt → 0`;
* convergence in probability at each point `(t, x)`.

The counterexamples use exceptional values of the rate that the lattice does not
see. They show that Definition 4 is too wide for this statement, not that the
variational description is wrong for regular environments. Appendix A of the paper
compares every ingredient with the source.

## Verifying

Requires [elan](https://github.com/leanprover/elan) and Python 3.10 or newer.
Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` are pinned.

```sh
lake exe cache get
python verify.py              # build, axiom audit and kernel replay
python verify.py --no-kernel  # build and audit only
```

The script fails on any error, on `sorry`, `admit`, `native_decide` or declared
axioms (the single `sorry` allowed is the conjecture itself in
`CriticalScaling/Model/Statement.lean`), and on any axiom other than `propext`,
`Classical.choice` and `Quot.sound`. A full run takes tens of minutes.

A report of a complete run, with its limitations, is in
[verification](verification/README.md). The same script runs on GitHub Actions:

[![verify](https://github.com/Furiatii/critical-scaling-spreading/actions/workflows/verify.yml/badge.svg)](https://github.com/Furiatii/critical-scaling-spreading/actions/workflows/verify.yml)

## Citation and archive

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24736291.svg)](https://doi.org/10.5281/zenodo.24736291)

The repository is archived on Zenodo (DOI
[10.5281/zenodo.24736291](https://doi.org/10.5281/zenodo.24736291)) and in
Software Heritage (`swh:1:snp:06367d7295839c64e3491cf37418fd6d5883e4db`).

## Layout

| Folder | Content |
| --- | --- |
| `CriticalScaling/Model` | The formal statement and the random walk |
| `CriticalScaling/Continuous` | The formula for continuous rates |
| `CriticalScaling/Jumps`, `Interfaces`, `Band` | Rates with discontinuities |
| `CriticalScaling/Counterexamples` | Failure for good growth rates |
| `CriticalScaling/Fronts` | Position of the rightmost individual |
| `paper` | Manuscript and figure sources |

## Authorship

Gabriel Furiati. Generative AI systems were used extensively to find and write the
formal proofs and to draft the manuscript. The work has not been peer reviewed;
comments and corrections are welcome.

## License

Copyright 2026 Gabriel Furiati. Released under the Apache License 2.0; see
[LICENSE](LICENSE). Mathlib is a separate project under its own license.
