# Working on this repository

1. `Challenge.lean` contains the statement of Theorem 1.2 that the author
   approved. Do not change it without the author's approval; see
   `css_gwp/Introduction/MANIFEST.md`.
2. `Challenge.lean` and `css_gwp/Statement.lean` contain the same definitions, in
   the namespace `css_gwp_challenge`. Change both together and run
   `./scripts/verify-comparator.sh`. `Solution.lean` proves that they agree with
   the definitions of the library in `css_gwp/Basic.lean`.
3. Every `.lean` file starts with `module` and has at most 10,000 lines.
   `Challenge.lean` has at most 1,000 lines and imports only Mathlib. Run
   `python3 scripts/check-lean-sources.py` before `lake build`.
4. The proofs contain no `sorry`, no additional axioms and no heartbeat options.
   The only `sorry` is the one in `Challenge.lean`.
5. After a change to a definition or a public theorem, update the guide
   `README.md` in the folder. Write formulas as `` $`...`$ `` in a line of text and in
   ` ```math ` blocks, which both GitHub and the preview of VS Code can display.
6. After a change of dependencies run `lake update`, then `lake update` in
   `docbuild/`, and keep both manifest files.
7. Keep `formalization.yaml` up to date and run
   `ruby scripts/validate-formalization.rb`.

`scripts/build.sh` and `scripts/check.sh FILE.lean` build the project and check
one file on a machine with little memory.
