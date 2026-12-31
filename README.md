# The Cauchy problem for Manton's Chern–Simons–Schrödinger equation

A Lean 4 formalization of the paper [*The Cauchy problem for Manton's
Chern–Simons–Schrödinger equation*](https://arxiv.org/abs/2609.13096) by Jason Zhao, up to and including the main
theorem: global well-posedness in the space of finite-energy configurations
(Theorem 1.2). The layout follows the
[Palomar template](https://github.com/PalomarRegistry/PalomarTemplate).

To see what is proved, read `Challenge.lean`. It states the theorem and contains
every definition the statement uses, and it imports only Mathlib.

## Repository map

- `Challenge.lean`: the statement of Theorem 1.2, without proof.
- `Solution.lean`: the same statement, with its proof, which is transferred from
  the library.
- `css_gwp/`: the library with the proof, one folder for each section of the
  paper.
- `TauCeti/`: an excerpt of the library
  [Tau Ceti](https://github.com/TauCetiProject/TauCeti), used for the classical
  Strichartz estimate.
- `comparator.json`: tells `lake comparator` which theorem to compare in
  `Challenge.lean` and `Solution.lean`.
- `formalization.yaml`: public description, authorship, use of AI, differences
  from the paper, and review status.
- `scripts/`, `test/`, `.github/`: checks, run locally or by GitHub Actions.
- `docbuild/`: a separate project that generates the API documentation.

| Folder | Part of the paper | Guide |
|---|---|---|
| `css_gwp/Basic.lean` | definitions in the statement of Theorem 1.2 | |
| `css_gwp/Statement.lean` | the definitions of `Challenge.lean`, repeated for the comparison | |
| `css_gwp/Introduction` | Section 1 | [README.md](css_gwp/Introduction/README.md) |
| `css_gwp/Magnetic` | Section 2 | [README.md](css_gwp/Magnetic/README.md) |
| `css_gwp/Caloric` | Section 3 | [README.md](css_gwp/Caloric/README.md) |
| `css_gwp/Continuation` | Section 4 | [README.md](css_gwp/Continuation/README.md) |
| `css_gwp/Paradifferential` | Section 5 | [README.md](css_gwp/Paradifferential/README.md) |
| `css_gwp/Tension` | Section 6 | [README.md](css_gwp/Tension/README.md) |
| `css_gwp/Gauge` | Section 7 | [README.md](css_gwp/Gauge/README.md) |
| `css_gwp/Strichartz` | Section 8 | [README.md](css_gwp/Strichartz/README.md) |
| `css_gwp/Energy` | Section 9 | [README.md](css_gwp/Energy/README.md) |
| `css_gwp/Difference` | Section 10 | [README.md](css_gwp/Difference/README.md) |
| `css_gwp/Conclusion` | Section 11 | [README.md](css_gwp/Conclusion/README.md) |
| `css_gwp/Conservation` | Appendix A | [README.md](css_gwp/Conservation/README.md) |
| `css_gwp/Configurations` | Appendix B | [README.md](css_gwp/Configurations/README.md) |
| `css_gwp/Picard` | Appendix C | [README.md](css_gwp/Picard/README.md) |

Each guide states the results in the notation of the paper, links them to the
Lean files, and lists the differences from the paper.

The namespaces are `Magnetic` for the library, `css_gwp_challenge` for
`Challenge.lean` and `css_gwp_solution` for `Solution.lean`. The last theorem
of `Solution.lean` repeats the result under its name in `Challenge.lean`, since
`lake comparator` compares theorems with the same name.

## Checking the proofs

Install [elan](https://github.com/leanprover/elan), then run in this folder

```text
lake exe cache get
lake build
```

The first command downloads the compiled Mathlib. The second compiles the
project, which takes about 15 minutes with three threads. The only warning is
the deliberate `sorry` in `Challenge.lean`.

The other checks need Linux, Python 3, Ruby and `bwrap` (bubblewrap):

```text
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

The last one confirms that `Solution.lean` proves exactly the statement in
`Challenge.lean`, using only the axioms `propext`, `Classical.choice` and
`Quot.sound`, and checks the proof again with independent kernels.

The API documentation is built with `cd docbuild && lake build css_gwp:docs`.

## What is not formalized

Theorem 1.3 and Corollary 1.4 (stability of self-dual vortices), the
Bogomol'nyi identity, and the heuristic remarks of the paper.

## Acknowledgements

The formalisation is due to Claude Code, at the behest of Jason Zhao. Any crudeness or inaccuracies in the code should be attributed to the troglodytism of the aforementioned human and his technological naiveté. This project was supported by the NSF CAREER Grant (NSF-DMS-1945615) and NSF DMS Analysis Grant (NSF-DMS-2452760).

## Licence

The Lean code and the guides are under the Apache License 2.0, see `LICENSE`.
The files in `TauCeti/` keep their own copyright notices, see `TauCeti/LICENSE`.
 
