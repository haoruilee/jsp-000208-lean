# Independent 3-Kernel Verification Report — JSP-000208 (Exact Commit `d03ee3d06dcd`)

This report records independent multi-kernel verification of **exact, unmodified Proof Commit A** (`d03ee3d06dcdcaeecfdb9c0e704a2bf27e81ae8f`, identical tree to server-signed PR #1 merge `1663ce6b294845ebdfef0e92f39913eae39ed6ac`, born-immutable release `v1.0.0-proof`, Lean `v4.36.0`, `JSP-000208` / Erdős Problem #235 / Hooley 1965).

- **Proof Commit A**: `d03ee3d06dcdcaeecfdb9c0e704a2bf27e81ae8f`
- **Exporter**: `leanexport` (`lean4export` `3.1.0`) built on `leanprover/lean4:v4.36.0`
- **Export format**: `3.1.0` NDJSON (`Solution -- Erdos235.erdos_235 Erdos235.erdos_235.variants.hooley JSP000208Audit.ambient_erdos_235_pure_mathlib JSP000208Audit.ambient_erdos_235_hooley_pure_mathlib JSP000208Palomar.ambient_erdos_235_pure_mathlib JSP000208Palomar.ambient_erdos_235_hooley_pure_mathlib`, **6/6** target and bridge declarations present)
- **Export artifact**: `122,506,502` bytes (`2,291,369` lines), deterministic SHA-256 `b9efa2a8db6bfa7a1c40efa98c72e0d951d910708fd310932cc9f8ff2045f4f2` (verified identical across two exports: `4.07s` / `3,578,448 KB` RSS and `4.10s` / `3,578,332 KB` RSS; temporary NDJSON deleted after verification)
- **All axioms in export**: `['Classical.choice', 'Quot.sound', 'propext']` (`3` axiom records)
- **Kernel 1 (`Lean v4.36.0` + `leanchecker`)**: **PASS** — `lake env lean --trust=0 -DwarningAsError=true` exit `0` (`0` warnings) on all **4/4** non-Challenge `.lean` files; per-leaf `leanchecker` exit `0` on all **3/3** non-Challenge leaf modules:
  - `JSP000208.Main`: `3.88s`, `3,210,400 KB` RSS
  - `verification.SemanticBridge`: `2.55s`, `3,184,412 KB` RSS
  - `Solution`: `2.38s`, `3,192,652 KB` RSS
  *(Umbrella `JSP000208.lean` declares zero constants — only `public import JSP000208.Main` — and passes `--trust=0 -DwarningAsError=true`.)*
- **Kernel 2 (`con-ron --verified --jobs=8`)**: **PASS** — exit `0`, **`4.84s`**, peak RSS **`636,868 KB` (~622 MiB)**, **`con-ron: accepted 22724 declarations (--verified)`**.
- **Kernel 3 (`nanoda_bin 0.4.17`)**: **PASS** — exit `0`, **`4.75s`**, peak RSS **`151,536 KB` (~148 MiB)** (`nat_extension: true`, `string_extension: true`, `unpermitted_axiom_hard_error: true`, `print_success_message: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`): **`Checked 24093 declarations with no typechecker errors`** (1 non-fatal pretty-printer notice: `"Unable to print axioms"`).

## Verified Declarations (6/6 Present in Export)

1. `Erdos235.erdos_235`
2. `Erdos235.erdos_235.variants.hooley`
3. `JSP000208Audit.ambient_erdos_235_pure_mathlib`
4. `JSP000208Audit.ambient_erdos_235_hooley_pure_mathlib`
5. `JSP000208Palomar.ambient_erdos_235_pure_mathlib`
6. `JSP000208Palomar.ambient_erdos_235_hooley_pure_mathlib`

## Raw External Kernel Outputs

```text
con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
con-ron: accepted 22724 declarations (--verified)
con_ron_time=4.84s rss=636868KB
```

```text
Checked 24093 declarations with no typechecker errors, 1 pretty printer errors: [
    "Unable to print axioms",
]
nanoda_time=4.75s rss=151536KB
```
