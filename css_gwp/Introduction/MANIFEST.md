# Fixed statements

| Declaration | Files | Source | State |
|---|---|---|---|
| `css_gwp_challenge.global_wellposedness` | `Challenge.lean` (statement), `Solution.lean` (proof) | Theorem 1.2 of the paper (`thm:gwp` in `intro.tex`) | PROVED on 2026-12-24; statement approved by the author on 2026-12-23 |

- The proof is `Magnetic.global_wellposedness_main`, from `css_gwp/Conclusion/Main.lean`, transferred in `Solution.lean` to the definitions of `Challenge.lean`.
- The statement must not be changed without the author's approval.
- `Challenge.lean` contains the statement and every definition it uses. `css_gwp/Statement.lean` repeats the definitions, and `scripts/verify-comparator.sh` checks that the two versions agree. `css_gwp/Basic.lean` contains the same definitions in the namespace `Magnetic`, for the library.
- sha256 of `Challenge.lean`: `c790dbceb3eef8be2a73e9a27fa79237cdc58c8a72bfed552512659125bcf896`
- sha256 of `Solution.lean`: `265af695f8b89ec70510a28bfdab533e37ceed241d22b6944b2cf1d1014ac3d8`
- sha256 of `css_gwp/Statement.lean`: `322e52988ef9f4c1cce910c3d83aa6479fa93d1a930f25abc42e0ca0a09cfd2d`
- sha256 of `css_gwp/Basic.lean`: `919e875973c7f1151515fb00509b037c794896a85b3f7cade8ab8ecd98b60832`
- On 2026-12-26 the statement was moved from `introduction/GlobalWellposedness.lean` to these files, and at the author's request the namespace `Magnetic` was replaced by `css_gwp_challenge` in `Challenge.lean` and `css_gwp_solution` in `Solution.lean`. The text of the statement and of the definitions did not change otherwise; the topology on `FEConfig` received the name `FEConfig.instPseudoEMetricSpace`, and one step in the proof of its triangle inequality was rewritten without `abel`.
- Axioms: `propext`, `Classical.choice`, `Quot.sound`.
- Notion of solution: `IsSolutionDT` (paths in C_t(I → 𝔈) that solve (CSS-DT) in the sense of distributions), confirmed by the author on 2026-12-23.
