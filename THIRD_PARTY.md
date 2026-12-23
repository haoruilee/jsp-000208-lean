# Third-Party Notices and Attribution

This repository contains an original, clean-room Lean 4 formalization of **JSP-000208** (Erdős Problem #235 / Hooley's theorem, 1965).

## Upstream Lean Libraries

1. **`leanprover-community/mathlib4`** (pinned via Lake in `lakefile.toml` and `lake-manifest.json`)
   - URL: https://github.com/leanprover-community/mathlib4
   - Commit: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`leanprover/lean4:v4.36.0`)
   - License: Apache License 2.0
   - Note: Pure 9-package `mathlib` dependency graph (no `FormalPapers`, `TauCeti`, or `cslib` dependencies).

## Statement Alignment Reference

- **`google-deepmind/formal-conjectures`**
  - `FormalConjectures/ErdosProblems/235.lean` (`Erdos235.N`, `Erdos235.coprimeList`, `Erdos235.gaps`, `Erdos235.countGaps`, `Erdos235.proportion`, `Erdos235.erdos_235`, `Erdos235.erdos_235.variants.hooley`)
  - URL: https://github.com/google-deepmind/formal-conjectures
  - License: Apache License 2.0

## Mathematical Sources

- C. Hooley, *On the difference between consecutive numbers prime to $n$. II*, Publ. Math. Debrecen 12 (1965), 39–49 (tracked as Erdős Problem #235, `https://www.erdosproblems.com/235`).
