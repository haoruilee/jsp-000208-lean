# JSP-000208 — Formal Proof of Hooley's Theorem on Coprime Gaps mod Primorials (Erdős Problem #235)

A complete, clean-room, zero-`sorry` Lean 4 formalization of **Erdős Problem #235** (`JSP-000208`):

> Let $N_k = 2 \cdot 3 \cdots p_k$ and let $a_1 < a_2 < \cdots < a_{\varphi(N_k)}$ be the integers in $[0, N_k)$ coprime to $N_k$. For any $c \ge 0$, does the proportion
> $$\frac{\#\{2 \le i \le \varphi(N_k) : a_i - a_{i-1} \le c \cdot N_k / \varphi(N_k)\}}{\varphi(N_k)}$$
> converge to a continuous function $f(c)$ as $k \to \infty$?

The answer is **yes**, with $f(c) = 1 - e^{-c}$, as proved by C. Hooley (*Publ. Math. Debrecen* 12 (1965), 39–49). This formalization proves both the continuity/existence statement and Hooley's explicit exponential limit unconditionally using **pure Mathlib4** (`leanprover/lean4:v4.36.0`, `mathlib@fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, zero vendored third-party proof libraries, zero `native_decide`).

## Main Theorems

In [`JSP000208/Main.lean`](JSP000208/Main.lean) (re-exported by [`JSP000208.lean`](JSP000208.lean)), matching `FormalConjectures/ErdosProblems/235.lean` verbatim:

```lean
theorem Erdos235.erdos_235 :
    ∃ f : ℝ → ℝ, ContinuousOn f (Set.Ici (0 : ℝ)) ∧
      ∀ c, 0 ≤ c → Tendsto (fun k ↦ proportion k c) atTop (𝓝 (f c))

theorem Erdos235.erdos_235.variants.hooley (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun k ↦ proportion k c) atTop (𝓝 (1 - Real.exp (-c)))
```

In [`verification/SemanticBridge.lean`](verification/SemanticBridge.lean) and [`Solution.lean`](Solution.lean) (matching [`Challenge.lean`](Challenge.lean) verbatim):

- `JSP000208Audit.ambient_erdos_235_pure_mathlib` / `JSP000208Palomar.ambient_erdos_235_pure_mathlib`
- `JSP000208Audit.ambient_erdos_235_hooley_pure_mathlib` / `JSP000208Palomar.ambient_erdos_235_hooley_pure_mathlib`

## Proof Architecture

| Module | Lines | Role |
|---|---:|---|
| `JSP000208/Main.lean` | 2,729 | Verbatim `Erdos235` definitions and test lemmas, elementary inequalities & dyadic Chebyshev bound, exact CRT residue-exclusion weights, squarefree divisor-sum / AM-GM tail estimate (`sum_tail_excess_le`), binomial-moment convergence (`tendsto_binomMoment`) via Bonferroni truncation, gap-count reduction (`countGaps_eq_nat`), and proofs of `erdos_235.variants.hooley` and `erdos_235`. |
| `JSP000208.lean` | 18 | Umbrella re-export module (`public import JSP000208.Main`). |
| `verification/SemanticBridge.lean` | 69 | Pure-Mathlib unfolded statements plus `#guard_msgs in #print axioms`. |
| `Challenge.lean` / `Solution.lean` | 61 / 56 | Palomar comparator pair (`comparator.json`, `enable_nanoda: true`) targeting both unfolded pure-Mathlib theorems. |

## Build & Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Dependencies**: pure 9-package `mathlib4` pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Immutable Proof Commit A**: `d03ee3d06dcdcaeecfdb9c0e704a2bf27e81ae8f` (PR #1 server-signed merge `1663ce6b294845ebdfef0e92f39913eae39ed6ac`, born-immutable release [`v1.0.0-proof`](https://github.com/haoruilee/jsp-000208-lean/releases/tag/v1.0.0-proof))
- **Reports**: [`verification/lean-verify-report.md`](verification/lean-verify-report.md) and [`verification/multi-kernel-report.md`](verification/multi-kernel-report.md)

```bash
lake build JSP000208 verification.SemanticBridge Challenge Solution
lake env lean --trust=0 -DwarningAsError=true JSP000208/Main.lean JSP000208.lean verification/SemanticBridge.lean Solution.lean
```

All six target/bridge declarations depend strictly on `[propext, Classical.choice, Quot.sound]` and passed `leanchecker` (3/3 non-Challenge leaf modules), `audit.py` (`standard_axioms_only`), `con-ron --verified --jobs=8` (`22,724` declarations, `4.84s`), and `nanoda_bin 0.4.17` (`24,093` declarations, `4.75s`).

## Attribution

- **Mathematical proof**: C. Hooley, *On the difference between consecutive numbers prime to $n$. II*, Publ. Math. Debrecen 12 (1965), 39–49 (tracked as Erdős Problem #235, `https://www.erdosproblems.com/235`).
- **Lean 4 formalization**: `@haoruilee` (clean-room pure-Mathlib formalization).
- **License**: Apache-2.0 (see [`LICENSE`](LICENSE) and [`THIRD_PARTY.md`](THIRD_PARTY.md)).
