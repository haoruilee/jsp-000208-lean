# Pre-Submission `lean-verify` Report — JSP-000208 (Erdős Problem #235 / Hooley 1965)

## Verdict

**Verification passed.**

At immutable proof commit **`d03ee3d06dcdcaeecfdb9c0e704a2bf27e81ae8f`** (`https://github.com/haoruilee/jsp-000208-lean`, PR #1 server-signed merge `1663ce6b294845ebdfef0e92f39913eae39ed6ac`, identical git tree `92c6c9ab47501e689a71fe4514fba4f7fb418a06`, born-immutable release tag `v1.0.0-proof`), the pure-Mathlib Lean 4 (`v4.36.0`) formalization completely and unconditionally proves **Erdős Problem #235 / Hooley's theorem (1965)** (`JSP-000208`, C. Hooley, *Publ. Math. Debrecen* 12 (1965), 39–49):

1. **Exact `FormalConjectures` theorems (`FormalConjectures/ErdosProblems/235.lean`)**:
   - `Erdos235.erdos_235`
   - `Erdos235.erdos_235.variants.hooley`
2. **Pure-Mathlib Semantic Bridges (`verification/SemanticBridge.lean`)**:
   - `JSP000208Audit.ambient_erdos_235_pure_mathlib`
   - `JSP000208Audit.ambient_erdos_235_hooley_pure_mathlib`
   Both unfold `N`, `coprimeList`, `gaps`, `countGaps`, and `proportion` directly to pure Mathlib primitives (zero `JSP000208`, `Erdos235`, or `FormalConjectures` identifiers in their signatures).
3. **Palomar Verification Targets (`Challenge.lean` / `Solution.lean`)**:
   - `JSP000208Palomar.ambient_erdos_235_pure_mathlib`
   - `JSP000208Palomar.ambient_erdos_235_hooley_pure_mathlib`
   Both match `Challenge.lean` verbatim (61 lines / 2,274 bytes) with zero `sorry` in `Solution.lean`, delegating directly to `JSP000208Audit.*`.

All targets build cleanly (`lake build JSP000208 verification.SemanticBridge Challenge Solution`, 6,662 jobs; zero errors, zero warnings outside the two intended `Challenge.lean` `sorry` warnings at lines 40 and 52), pass `lake env lean --trust=0 -DwarningAsError=true` across all 4 non-Challenge `.lean` files, pass independent `leanchecker` replay across all 3 non-Challenge leaf modules (`JSP000208.Main` `3.88s`, `verification.SemanticBridge` `2.55s`, `Solution` `2.38s`, exit code 0), pass the official `skills/lean-verify/scripts/audit.py` target-scoped audit (`exit_code = 0`, `mechanical_status = "standard_axioms_only"`, `inputs_stable = true` across all 6 declarations), and depend strictly on `[propext, Classical.choice, Quot.sound]`.

*(Note: commits on `main` after `1663ce6b294845ebdfef0e92f39913eae39ed6ac` add only documentation, verification reports, and the CI workflow; every proof, library, bridge, `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, toolchain, and manifest file remains bit-for-bit identical to immutable Proof Commit A `d03ee3d06dcdcaeecfdb9c0e704a2bf27e81ae8f`.)*

## Explicit Conclusions

1. **Does the proof address the specified original problem?** **Yes.**
   - Catalog entry `JSP-000208` (`problems/catalog-0201-0300.md`) records Erdős Problem #235 (*"Determine the gap distribution among consecutive integers coprime to a product of the first several primes."*, proposed no later than 1955, solved by `[Ho65]`).
   - `JSP000208/Main.lean` reproduces `N`, `coprimeList`, `gaps`, `countGaps`, `proportion`, `N_zero`, `N_one`, `coprimeList_length`, `totient_N_pos`, `Erdos235.erdos_235`, and `Erdos235.erdos_235.variants.hooley` verbatim from `FormalConjectures/ErdosProblems/235.lean`.
   - `verification/SemanticBridge.lean` (`#guard_msgs in #print axioms`, frozen in Commit A) machine-checks the unfolded pure-Mathlib theorems with zero custom identifiers in their types.
2. **Did the specified commit actually pass verification?** **Yes.**
   - Checked exact proof tree: Commit A `d03ee3d06dcdcaeecfdb9c0e704a2bf27e81ae8f` and server-signed PR #1 merge `1663ce6b294845ebdfef0e92f39913eae39ed6ac` (identical tree `92c6c9ab47501e689a71fe4514fba4f7fb418a06`).
   - `lake build JSP000208 verification.SemanticBridge Challenge Solution` (6,662 jobs) succeeded with 0 errors and only the two intended `Challenge.lean` `sorry` warnings (zero `manifest out of date` warnings).
   - `lake env lean --trust=0 -DwarningAsError=true` exited with code 0 on all 4 non-Challenge `.lean` files (`JSP000208/Main.lean`, `JSP000208.lean`, `verification/SemanticBridge.lean`, `Solution.lean`).
   - `leanchecker` exited with code 0 on all 3 non-Challenge leaf modules (`JSP000208.Main` `3.88s`, `verification.SemanticBridge` `2.55s`, `Solution` `2.38s`; umbrella `JSP000208.lean` declares zero constants and only re-exports `JSP000208.Main`).
   - `skills/lean-verify/scripts/audit.py` (`script_sha256: 5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07`, `manifest_sha256: e1de7f8304698c9ded08a575fed67d8da561b6f2f7a04d9b8d4550d5df7b106e`, run at identical-tree merge `1663ce6b294845ebdfef0e92f39913eae39ed6ac`) passed `preflight` (`ready_for_target_checks = true`, `exit_code = 0`) and `run` (`exit_code = 0`, `mechanical_status = "standard_axioms_only"`, `inputs_stable = true`) for all 6 declarations.
   - Independent 3-kernel replay (`con-ron --verified --jobs=8` and `nanoda_bin 0.4.17`) also passed; see [`multi-kernel-report.md`](multi-kernel-report.md).
3. **Does it fully prove the target theorem?** **Yes.**
   - Zero `sorry`, zero `admit`, zero custom `axiom` declarations, zero `set_option maxHeartbeats`, and zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` dependencies exist anywhere outside `Challenge.lean`.
4. **Does it meet the Lean completeness requirements for this verification?** **Meets.**

## Verification Levels Completed & Provenance

- **Static & statement review**: Completed against `JSP-000208` (`problems/catalog-0201-0300.md`), `[Ho65]`, and `FormalConjectures/ErdosProblems/235.lean`.
- **Actual Lean execution & transitive axiom audit**: Completed with `leanprover/lean4:v4.36.0`, `lake build`, `#guard_msgs in #print axioms` inside `verification/SemanticBridge.lean`, and `skills/lean-verify/scripts/audit.py`.
- **Trust-zero check & external kernel replay**: `lake env lean --trust=0 -DwarningAsError=true` passed (exit code 0) on all 4 non-Challenge `.lean` files, `leanchecker` passed on all 3 leaf modules, and both `con-ron` and `nanoda_bin 0.4.17` accepted the exported environment.
- **Cache provenance**: Pure 9-package `mathlib4` dependency (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, zero vendored third-party proof libraries) used standard upstream Mathlib `.olean` artifacts; all `JSP000208.*`, `verification.*`, `Challenge`, and `Solution` modules were compiled locally from clean source.

## Target & File Hashes (Commit `d03ee3d06dcdcaeecfdb9c0e704a2bf27e81ae8f`)

- `.gitignore`: `6cd87e79cdcd999578992aecb4ff485911cc28fa6d980767a8f472ab5cbb30c6`
- `LICENSE`: `c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4`
- `THIRD_PARTY.md`: `40dcf27c852a45723c02a532d6c2c0eafcc4e7e23683806a586cd91d2ff8562c`
- `lean-toolchain` (`leanprover/lean4:v4.36.0`): `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`
- `lakefile.toml`: `01fe0349d7f17ac585518c12b477d108007993d9e3f87ab4e58cf80a1040797e`
- `lake-manifest.json`: `3535b7ad466be14d6c0e9dfddb11a31dfb617ad361e69ae19ad9bb8a11eec9d7`
- `JSP000208.lean`: `e6ef2b905266dfaa6e2ed7d9beffc5419f1b458624607fca6c6e8a0e28f180f3`
- `JSP000208/Main.lean`: `f2296cd0e9f16f6080bf027361542214b024d09e14dfa3f13bc45b0b33f3aab5`
- `verification/SemanticBridge.lean`: `3bd0708991280f50ad5cc8c92b15f47d9fafd5e11a7707ae5ef5aebaf3198a83`
- `Challenge.lean`: `ab9eeeda536584d6a0b1fca3da5bb1843122a0abb18168d293bfa49ff58b6c88`
- `Solution.lean`: `bf80a0ba8b00be788efd5976e47dc360977a29f822cdd83364a05ffbd2cc5ada`
- `comparator.json`: `3d8f0eae1d97f9ee4aab171f1fa4c9079285bbab091889998b53033723562942`
- `formalization.yaml`: `b8206eb128d109aca0904c5f1e500900aa9fd08c3efd771c9943afd9f421700f`

| Target Declaration | Role | Status | Transitive Axioms |
| --- | --- | --- | --- |
| `Erdos235.erdos_235` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `Erdos235.erdos_235.variants.hooley` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000208Audit.ambient_erdos_235_pure_mathlib` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000208Audit.ambient_erdos_235_hooley_pure_mathlib` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000208Palomar.ambient_erdos_235_pure_mathlib` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000208Palomar.ambient_erdos_235_hooley_pure_mathlib` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
