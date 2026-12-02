# Verification report

A complete successful run of `verify.py`, 1 December 2026.

## Result

| Step | Result |
| --- | --- |
| Forbidden constructs (`sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`, `unsafe`) | none, except the single `sorry` that states the conjecture in `CriticalScaling/Model/Statement.lean` |
| Build | 77 of 77 modules |
| Axiom audit | 96 declarations; only `propext`, `Classical.choice`, `Quot.sound` |
| Kernel replay | 77 of 77 modules |

* [`verify-output.log`](verify-output.log): output of the script
* [`axiom-audit.txt`](axiom-audit.txt): output of `Audit.lean`

## Verified sources

The Lean files, `verify.py` and `lean-toolchain` of the run are those of commit
`4b052b02377c229e68efbd653a3ec8bc61df8346` (compared file by file, ignoring line
endings).

## Independent run from a clean checkout

The workflow `.github/workflows/verify.yml` ran `verify.py` on GitHub Actions
(Ubuntu), fetching Lean, Mathlib and its cache from scratch, on commit
`57ad29c`. It completed successfully in 31 minutes 37 seconds:
[run 46704557455](https://github.com/Furiatii/critical-scaling-spreading/actions/runs/46704557455).
No Lean file, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` or
`verify.py` has changed between `4b052b0` and later commits; only the paper, this
report and the README did.

## Archive

Zenodo, DOI [10.5281/zenodo.24736291](https://doi.org/10.5281/zenodo.24736291).
Software Heritage snapshot of the repository, 2 December 2026:
`swh:1:snp:06367d7295839c64e3491cf37418fd6d5883e4db`.

## Environment and limitations

* Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Windows.
* Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`.
* The run used a **local copy** of Mathlib and its dependencies. Therefore
  `lakefile.toml` and `lake-manifest.json` differed from the published ones, which
  fetch the same Mathlib revision from GitHub. Fetching the dependencies from
  scratch was not part of this run.
* It was not a clean rebuild in a single pass: the script was resumed after two
  failures (memory exhaustion in a parallel build, then an outdated module that was
  replaced). Modules already compiled from unchanged sources were reused by Lake;
  the audit and the kernel replay of all 77 modules ran after the last fix.
* The kernel replay checks the declarations of this project. Mathlib's compiled
  files are taken as given.
* A verification certifies the Lean statements. Whether they express the informally
  stated conjecture is discussed in the paper.
