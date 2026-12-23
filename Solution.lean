/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import verification.SemanticBridge

/-!
# Palomar Solution Module for JSP-000208 (Erdős Problem #235)

Delegates verbatim to `JSP000208Audit.ambient_erdos_235_pure_mathlib` and
`JSP000208Audit.ambient_erdos_235_hooley_pure_mathlib`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace JSP000208Palomar

/-- Pure-`Mathlib` unfolded statement of Erdős Problem #235 (JSP-000208). -/
theorem ambient_erdos_235_pure_mathlib :
    ∃ f : ℝ → ℝ, ContinuousOn f (Set.Ici (0 : ℝ)) ∧
      ∀ c, 0 ≤ c →
        Tendsto (fun k : ℕ =>
          let n := primorial (Nat.nth Nat.Prime k)
          let l := ({a ∈ Finset.range n | n.Coprime a}).sort (· ≤ ·)
          (((l.zipWith (fun a b : ℕ => b - a) l.tail).countP
            fun g => decide ((g : ℝ) ≤ c * (n : ℝ) / (n.totient : ℝ))) : ℝ) / (n.totient : ℝ))
          atTop (𝓝 (f c)) :=
  JSP000208Audit.ambient_erdos_235_pure_mathlib

/-- Pure-`Mathlib` unfolded statement of Hooley's theorem (Erdős Problem #235, 1965). -/
theorem ambient_erdos_235_hooley_pure_mathlib (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun k : ℕ =>
      let n := primorial (Nat.nth Nat.Prime k)
      let l := ({a ∈ Finset.range n | n.Coprime a}).sort (· ≤ ·)
      (((l.zipWith (fun a b : ℕ => b - a) l.tail).countP
        fun g => decide ((g : ℝ) ≤ c * (n : ℝ) / (n.totient : ℝ))) : ℝ) / (n.totient : ℝ))
      atTop (𝓝 (1 - Real.exp (-c))) :=
  JSP000208Audit.ambient_erdos_235_hooley_pure_mathlib c hc

end JSP000208Palomar
