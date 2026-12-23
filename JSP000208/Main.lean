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

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Tactic

/-!
# Proof of Erdős Problem #235 (JSP-000208 / Hooley 1965)

Proves both `Erdos235.erdos_235` and `Erdos235.erdos_235.variants.hooley` from
`FormalConjectures/ErdosProblems/235.lean`: for `N_k = 2 · 3 · ... · p_k` and any `c ≥ 0`,
the proportion of consecutive gaps between coprime residues modulo `N_k` that are at most
`c · N_k / φ(N_k)` converges to `1 - exp(-c)` as `k → ∞`.

Our clean-room proof uses finite Bonferroni inequalities on binomial moments
`M_r(k, h) → c^r / r!`, exact Chinese Remainder Theorem evaluation over the prime factors of
`N_k`, a dyadic Chebyshev bound `∏_{p ≤ 2^(J+1)} p / (p - 1) ≤ 2 · e^8 · J^8`, and an elementary
AM-GM + squarefree divisor sum tail bound for primes `p > 2^(J+1)`.
-/

@[expose] public section

open Filter Finset BigOperators Real
open scoped Topology

namespace Erdos235

/-- The product of the first `k + 1` primes.
On [erdosproblems.com/235](https://www.erdosproblems.com/235) this is $N_{k+1}=2\cdot 3\cdots p_{k+1}$.
The limit as $k\to\infty$ is the same for either indexing. -/
noncomputable def N (k : ℕ) : ℕ :=
  primorial (Nat.nth Nat.Prime k)

/-- The increasing list of integers `< n` that are coprime to `n`. -/
def coprimeList (n : ℕ) : List ℕ :=
  ({a ∈ Finset.range n | n.Coprime a}).sort (· ≤ ·)

/-- The gaps $a_i - a_{i-1}$ between consecutive entries of `coprimeList n`. -/
def gaps (n : ℕ) : List ℕ :=
  (coprimeList n).zipWith (fun a b ↦ b - a) (coprimeList n).tail

/-- The number of gaps of size at most $c \cdot n / \varphi(n)$. -/
noncomputable def countGaps (n : ℕ) (c : ℝ) : ℕ :=
  (gaps n).countP fun g ↦ decide ((g : ℝ) ≤ c * (n : ℝ) / (n.totient : ℝ))

/-- The proportion appearing in `erdos_235`, for the primorial `N k`. -/
noncomputable def proportion (k : ℕ) (c : ℝ) : ℝ :=
  (countGaps (N k) c : ℝ) / ((N k).totient : ℝ)

/-- `N 0` is the primorial of $2$. -/
theorem N_zero : N 0 = 2 := by
  simp [N, Nat.nth_prime_zero_eq_two, primorial_two]

/-- `N 1` is the primorial of $3$. -/
theorem N_one : N 1 = 6 := by
  simp [N, Nat.nth_prime_one_eq_three]
  decide

/-- `coprimeList n` has length $\varphi(n)$. -/
theorem coprimeList_length (n : ℕ) : (coprimeList n).length = n.totient := by
  rw [coprimeList, Finset.length_sort (· ≤ ·), Nat.totient_eq_card_coprime]

/-- $\varphi(N_k)$ is positive, so the proportion is not a division by zero. -/
theorem totient_N_pos (k : ℕ) : 0 < (N k).totient := by
  rw [Nat.totient_pos]
  exact primorial_pos (Nat.nth Nat.Prime k)

/-! ### Section 1: Elementary Inequalities & Dyadic Chebyshev Bound -/

private lemma rprod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self _ _)
    have ha1 := h1 a (Finset.mem_insert_self _ _)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul ha1 (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))) hs0 (ha0.trans ha1)

private lemma rone_le_prod {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using rprod_le_prod (s := s) (f := fun _ => (1 : ℝ)) (g := f) (fun _ _ => by norm_num) h

private lemma rprod_le_one {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  simpa using rprod_le_prod (s := s) (f := f) (g := fun _ => (1 : ℝ)) h0 h1

private lemma rprod_le_prod_of_subset_of_one_le {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    {f : ι → ℝ} (hst : s ⊆ t) (hf : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => by linarith [hf i (hst hi)]
  have hsd : 1 ≤ ∏ i ∈ t \ s, f i := rone_le_prod fun i hi => hf i (Finset.mem_sdiff.mp hi).1
  nlinarith

private lemma rsum_biUnion_le {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (t : ι → Finset κ)
    (f : κ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
      have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hi : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
      linarith
    linarith

private lemma getD_eq_get {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD, hi]

private lemma bernoulli_upper {m : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) ^ m ≤ 1 - (m : ℝ) * t + ((m.choose 2 : ℕ) : ℝ) * t ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hch : ((m + 1).choose 2 : ℕ) = m.choose 2 + m := by
      have := Nat.choose_succ_succ m 1
      simpa [Nat.choose_one_right, add_comm] using this
    rw [pow_succ, hch]
    push_cast
    have h1 : (1 - t) ^ m * (1 - t) ≤
        (1 - (m : ℝ) * t + (m.choose 2 : ℝ) * t ^ 2) * (1 - t) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 0 ≤ (m.choose 2 : ℝ) * t ^ 3 := by positivity
    nlinarith

private lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hih := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
    have ha0 := hf0 a (Finset.mem_insert_self _ _)
    have ha1 := hf1 a (Finset.mem_insert_self _ _)
    have hs_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma one_add_pow_le {L : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 + u) ^ L ≤ 1 + (L : ℝ) * (2 : ℝ) ^ L * u := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ]
    have h1 : (1 + u) ^ L * (1 + u) ≤ (1 + (L : ℝ) * (2 : ℝ) ^ L * u) * (1 + u) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : (1 + (L : ℝ) * (2 : ℝ) ^ L * u) * (1 + u) ≤
        1 + ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (L + 1) * u := by
      push_cast
      have hp : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
      have hterm : (L : ℝ) * (2 : ℝ) ^ L * u * (1 + u) ≤ 2 * (L : ℝ) * (2 : ℝ) ^ L * u := by
        nlinarith [mul_nonneg (Nat.cast_nonneg L) (mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ L) hu0)]
      rw [pow_succ (2 : ℝ) L]
      nlinarith
    exact h1.trans h2

private lemma sum_inv_sq_Ioc_le {B M : ℕ} (hB : 1 ≤ B) :
    ∑ m ∈ Finset.Ioc B M, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (B : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    by_cases hlt : B < M + 1
    · have hIoc : Finset.Ioc B (M + 1) = insert (M + 1) (Finset.Ioc B M) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      -- Stronger telescoping invariant: ≤ 1/B - 1/M for B ≤ M
      have htel : ∀ k : ℕ, B ≤ k →
          ∑ m ∈ Finset.Ioc B k, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (B : ℝ) - 1 / (k : ℝ) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => simp
        | succ k hk ihk =>
          have hI : Finset.Ioc B (k + 1) = insert (k + 1) (Finset.Ioc B k) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp)]
          have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hterm : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
            have heq : 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) =
                1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
              field_simp; push_cast; ring
            rw [heq]
            apply one_div_le_one_div_of_le (mul_pos hkpos hk1pos)
            push_cast; nlinarith
          linarith
      have h1 := htel (M + 1) (by omega)
      have h2 : (0 : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) := by positivity
      linarith
    · have hemp : Finset.Ioc B (M + 1) = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]; positivity

private lemma sum_inv_primes_Ioc_le {B M : ℕ} (hB : 1 ≤ B) :
    ∑ p ∈ (Finset.Ioc B M).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (B : ℝ) :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => by positivity)).trans (sum_inv_sq_Ioc_le hB)

private lemma sum_harmonic_le_one_add_log {J : ℕ} (hJ : 1 ≤ J) :
    ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log (J : ℝ) := by
  induction J, hJ using Nat.le_induction with
  | base => simp
  | succ J hJ ih =>
    have hI : Finset.Icc 1 (J + 1) = insert (J + 1) (Finset.Icc 1 J) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp)]
    have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
    have hstep : (1 : ℝ) / ((J + 1 : ℕ) : ℝ) ≤ Real.log ((J + 1 : ℕ) : ℝ) - Real.log (J : ℝ) := by
      have h1 : Real.log ((J : ℝ) / ((J + 1 : ℕ) : ℝ)) ≤ (J : ℝ) / ((J + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hJpos (by positivity))
      rw [Real.log_div hJpos.ne' (by positivity)] at h1
      have heq : (J : ℝ) / ((J + 1 : ℕ) : ℝ) - 1 = -(1 / ((J + 1 : ℕ) : ℝ)) := by
        field_simp; push_cast; ring
      linarith
    linarith

/-- Self-contained dyadic Chebyshev bound: `∏_{p ≤ 2^(J+1)} p / (p - 1) ≤ 2 · e^8 · J^8`. -/
private lemma prod_prime_ratio_le_pow {J : ℕ} (hJ : 1 ≤ J) :
    ∏ p ∈ (Finset.range (2 ^ (J + 1) + 1)).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1) ≤
      2 * Real.exp 8 * (J : ℝ) ^ 8 := by
  let S := (Finset.range (2 ^ (J + 1) + 1)).filter Nat.Prime
  have h2mem : 2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
    have : 2 ≤ 2 ^ (J + 1) := by calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (J + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega), Nat.prime_two⟩
  have hsplit := Finset.mul_prod_erase S (fun p : ℕ => (p : ℝ) / ((p : ℝ) - 1)) h2mem
  have h2val : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
  rw [← hsplit, h2val]
  have hodd_le : ∏ p ∈ S.erase 2, (p : ℝ) / ((p : ℝ) - 1) ≤
      Real.exp (2 * ∑ p ∈ S.erase 2, (1 : ℝ) / (p : ℝ)) := by
    calc ∏ p ∈ S.erase 2, (p : ℝ) / ((p : ℝ) - 1)
        ≤ ∏ p ∈ S.erase 2, Real.exp (2 / (p : ℝ)) := by
          refine rprod_le_prod (fun p hp => by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2.two_le
            exact div_nonneg (by linarith) (by linarith)) fun p hp => ?_
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2.two_le
          have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
          have h1 : (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) := by field_simp [hp1]; ring
          have h2 : 1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
            rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
          rw [h1]
          linarith [Real.add_one_le_exp (2 / (p : ℝ))]
      _ = Real.exp (∑ p ∈ S.erase 2, 2 / (p : ℝ)) := (Real.exp_sum _ _).symm
      _ = Real.exp (2 * ∑ p ∈ S.erase 2, (1 : ℝ) / (p : ℝ)) := by
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hcov : S.erase 2 ⊆ (Finset.Icc 1 J).biUnion (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    have hne2 : p ≠ 2 := Finset.ne_of_mem_erase hp
    have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2
    have hple : p ≤ 2 ^ (J + 1) := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).1; omega
    have hp3 : 3 ≤ p := by have := hpr.two_le; omega
    let j := Nat.log 2 (p - 1)
    have hj_ge1 : 1 ≤ j := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hj_leJ : j ≤ J := by
      have hlt : p - 1 < 2 ^ (J + 1) := by omega
      have := Nat.log_lt_of_lt_pow (by omega : p - 1 ≠ 0) hlt; omega
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj_ge1, hj_leJ⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpr⟩⟩
    · have hpow := Nat.pow_log_le_self 2 (by omega : p - 1 ≠ 0)
      change 2 ^ j ≤ p - 1 at hpow; omega
    · have hpow := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p - 1)
      change p - 1 < 2 ^ (j + 1) at hpow; omega
  have hdyadic : ∀ j ∈ Finset.Icc 1 J,
      ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 4 / (j : ℝ) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdenom_pos : 0 < (2 : ℝ) ^ j * (j : ℝ) * Real.log 2 := by positivity
    have hsum_log : ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) ≤
        (2 : ℝ) ^ (j + 1) * Real.log 4 := by
      have hsub : (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime ⊆
          (Finset.range (2 ^ (j + 1) + 1)).filter Nat.Prime := fun p hp => by
        have ⟨h1, h2⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (Finset.mem_Ioc.mp h1).2; omega), h2⟩
      have h1 : ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) ≤
          ∑ p ∈ (Finset.range (2 ^ (j + 1) + 1)).filter Nat.Prime, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
          Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
      have h2 : ∑ p ∈ (Finset.range (2 ^ (j + 1) + 1)).filter Nat.Prime, Real.log (p : ℝ) =
          Real.log (primorial (2 ^ (j + 1)) : ℝ) := by
        rw [primorial, Nat.cast_prod, Real.log_prod fun p hp =>
          by exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero]
      have h3 : (primorial (2 ^ (j + 1)) : ℝ) ≤ (4 : ℝ) ^ (2 ^ (j + 1)) := by
        exact_mod_cast primorial_le_four_pow (2 ^ (j + 1))
      have h4 : Real.log (primorial (2 ^ (j + 1)) : ℝ) ≤ Real.log ((4 : ℝ) ^ (2 ^ (j + 1))) :=
        Real.log_le_log (by exact_mod_cast primorial_pos _) h3
      rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at h4
      exact (h1.trans_eq h2).trans h4
    calc ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime,
            Real.log (p : ℝ) / ((2 : ℝ) ^ j * (j : ℝ) * Real.log 2) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_gt : 2 ^ j < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
          have hpr_gt : (2 : ℝ) ^ j < (p : ℝ) := by exact_mod_cast hp_gt
          have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
          have hpr_pos : (0 : ℝ) < (p : ℝ) := by linarith
          have hlogp : (j : ℝ) * Real.log 2 ≤ Real.log (p : ℝ) := by
            rw [← Real.log_pow]
            exact Real.log_le_log h2j_pos hpr_gt.le
          rw [div_le_div_iff₀ hpr_pos hdenom_pos]
          have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith [h2j_pos, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)])
          have hmul1 : (2 : ℝ) ^ j * ((j : ℝ) * Real.log 2) ≤ (p : ℝ) * Real.log (p : ℝ) :=
            mul_le_mul hpr_gt.le hlogp (by positivity) hpr_pos.le
          linarith
      _ = (∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ)) /
            ((2 : ℝ) ^ j * (j : ℝ) * Real.log 2) := (Finset.sum_div _ _ _).symm
      _ ≤ ((2 : ℝ) ^ (j + 1) * Real.log 4) / ((2 : ℝ) ^ j * (j : ℝ) * Real.log 2) :=
          div_le_div_of_nonneg_right hsum_log hdenom_pos.le
      _ = 4 / (j : ℝ) := by
          have hl4 : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
          rw [hl4, pow_succ]
          field_simp [hlog2_pos.ne', (by positivity : (2 : ℝ) ^ j ≠ 0),
            (by exact_mod_cast (by omega : j ≠ 0) : (j : ℝ) ≠ 0)]
          ring
  have hsum_bound : ∑ p ∈ S.erase 2, (1 : ℝ) / (p : ℝ) ≤ 4 * (1 + Real.log (J : ℝ)) := by
    have h1 : ∑ p ∈ S.erase 2, (1 : ℝ) / (p : ℝ) ≤
        ∑ j ∈ Finset.Icc 1 J, ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hcov fun p _ _ => by positivity).trans
        (rsum_biUnion_le (Finset.Icc 1 J) (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime)
          (fun p : ℕ => (1 : ℝ) / (p : ℝ)) fun p => by positivity)
    have h2 : ∑ j ∈ Finset.Icc 1 J,
          ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        ∑ j ∈ Finset.Icc 1 J, 4 / (j : ℝ) := Finset.sum_le_sum hdyadic
    have h3 : ∑ j ∈ Finset.Icc 1 J, 4 / (j : ℝ) = 4 * ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    exact h1.trans ((h2.trans_eq h3).trans (mul_le_mul_of_nonneg_left (sum_harmonic_le_one_add_log hJ) (by norm_num)))
  have hexp_bound : Real.exp (2 * ∑ p ∈ S.erase 2, (1 : ℝ) / (p : ℝ)) ≤
      Real.exp 8 * (J : ℝ) ^ 8 := by
    calc Real.exp (2 * ∑ p ∈ S.erase 2, (1 : ℝ) / (p : ℝ))
        ≤ Real.exp (8 + 8 * Real.log (J : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 8 * Real.exp (8 * Real.log (J : ℝ)) := Real.exp_add _ _
      _ = Real.exp 8 * (J : ℝ) ^ 8 := by
          congr 1
          rw [show (8 : ℝ) * Real.log (J : ℝ) = ((8 : ℕ) : ℝ) * Real.log (J : ℝ) by norm_num,
            Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hJ)]
  calc 2 * ∏ p ∈ S.erase 2, (p : ℝ) / ((p : ℝ) - 1)
      ≤ 2 * (Real.exp 8 * (J : ℝ) ^ 8) := mul_le_mul_of_nonneg_left (hodd_le.trans hexp_bound) (by norm_num)
    _ = 2 * Real.exp 8 * (J : ℝ) ^ 8 := by ring

/-! ### Section 2: Finite Bonferroni Inequality & Primorial Asymptotics -/

private lemma alt_sum_choose {x m : ℕ} (hx : 1 ≤ x) :
    ∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ r * (x.choose r : ℝ) =
      (-1 : ℝ) ^ m * ((x - 1).choose m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hpas : x.choose (m + 1) = (x - 1).choose m + (x - 1).choose (m + 1) := by
      conv_lhs => rw [show x = (x - 1) + 1 by omega]
      exact Nat.choose_succ_succ (x - 1) m
    rw [hpas]; push_cast; rw [pow_succ]; ring

private lemma bonferroni_lower (x K : ℕ) :
    ∑ r ∈ Finset.range (2 * K + 2), (-1 : ℝ) ^ r * (x.choose r : ℝ) ≤ if x = 0 then 1 else 0 := by
  by_cases hx : x = 0
  · subst hx; simp only [↓reduceIte]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro r _ hr0; simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hr0)]
    · intro h; simp at h
  · simp only [hx, ↓reduceIte]
    rw [alt_sum_choose (Nat.pos_of_ne_zero hx)]
    have hodd : (-1 : ℝ) ^ (2 * K + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hodd]; linarith [Nat.cast_nonneg (α := ℝ) ((x - 1).choose (2 * K + 1))]

private lemma bonferroni_upper (x K : ℕ) :
    (if x = 0 then (1 : ℝ) else 0) ≤ ∑ r ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ r * (x.choose r : ℝ) := by
  by_cases hx : x = 0
  · subst hx; simp only [↓reduceIte]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro r _ hr0; simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hr0)]
    · intro h; simp at h
  · simp only [hx, ↓reduceIte]
    rw [alt_sum_choose (Nat.pos_of_ne_zero hx)]
    have heven : (-1 : ℝ) ^ (2 * K) = 1 := by rw [pow_mul]; norm_num
    rw [heven, one_mul]
    exact Nat.cast_nonneg _

private lemma primorial_totient_eq (m : ℕ) :
    (primorial m).totient = ∏ p ∈ (Finset.range (m + 1)).filter Nat.Prime, (p - 1) := by
  let S := (Finset.range (m + 1)).filter Nat.Prime
  have hsq : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
      (∏ p ∈ T, p).totient = ∏ p ∈ T, (p - 1) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T hp ih =>
      rw [Finset.prod_insert hp, Finset.prod_insert hp]
      have hpp := hT p (Finset.mem_insert_self _ _)
      have hcop : Nat.Coprime p (∏ q ∈ T, q) :=
        Nat.Coprime.prod_right fun q hq =>
          (Nat.coprime_primes hpp (hT q (Finset.mem_insert_of_mem hq))).mpr fun h => hp (h ▸ hq)
      rw [Nat.totient_mul hcop, Nat.totient_prime hpp,
        ih fun q hq => hT q (Finset.mem_insert_of_mem hq)]
  exact hsq S fun _ hp => (Finset.mem_filter.mp hp).2

private lemma ratio_N_tendsto_atTop :
    Tendsto (fun k : ℕ => (N k : ℝ) / ((N k).totient : ℝ)) atTop atTop := by
  have hharm : Tendsto (fun M : ℕ => ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ)) atTop atTop := by
    have h1 := Real.tendsto_sum_range_one_div_nat_succ_atTop
    have heq : ∀ M : ℕ, ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) =
        ∑ i ∈ Finset.range M, (1 / (i + 1) : ℝ) := fun M => by
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; have ⟨h1, h2⟩ := Finset.mem_Icc.mp hj; rw [Finset.mem_range]; omega
      · intro a ha b hb h; have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega
      · intro i hi; rw [Finset.mem_range] at hi; exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; have h1 := (Finset.mem_Icc.mp hj).1
        have hcast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
          exact_mod_cast (by omega : j - 1 + 1 = j)
        rw [hcast]
    simpa only [heq] using h1
  have hle : ∀ k : ℕ, ∑ m ∈ Finset.Icc 1 (Nat.nth Nat.Prime k), (1 : ℝ) / (m : ℝ) ≤
      (N k : ℝ) / ((N k).totient : ℝ) := fun k => by
    let M := Nat.nth Nat.Prime k
    let S := (Finset.range (M + 1)).filter Nat.Prime
    have hprod_eq : (N k : ℝ) / ((N k).totient : ℝ) =
        ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) := by
      unfold N; rw [primorial_totient_eq, primorial, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p := (Finset.mem_filter.mp hp).2.one_lt.le
      rw [Nat.cast_sub hp1, Nat.cast_one]
    rw [hprod_eq]
    have hgeom : ∀ p ∈ S, ∑ e ∈ Finset.range (M + 1), (1 : ℝ) / (p : ℝ) ^ e ≤
        (p : ℝ) / ((p : ℝ) - 1) := fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have hne : (1 / (p : ℝ)) ≠ 1 := by
        intro h; have := (div_eq_one_iff_eq (by linarith)).mp h; linarith
      calc ∑ e ∈ Finset.range (M + 1), (1 : ℝ) / (p : ℝ) ^ e
          = ∑ e ∈ Finset.range (M + 1), (1 / (p : ℝ)) ^ e :=
            Finset.sum_congr rfl fun e _ => by simp [one_div]
        _ = ((1 / (p : ℝ)) ^ (M + 1) - 1) / (1 / (p : ℝ) - 1) := geom_sum_eq hne _
        _ = (1 - (1 / (p : ℝ)) ^ (M + 1)) / (1 - 1 / (p : ℝ)) := by
            rw [← neg_div_neg_eq]; congr 1 <;> ring
        _ ≤ 1 / (1 - 1 / (p : ℝ)) := div_le_div_of_nonneg_right
            (by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ)) (M + 1)])
            (by have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
                linarith)
        _ = (p : ℝ) / ((p : ℝ) - 1) := by
            have hp0 : (p : ℝ) ≠ 0 := by linarith
            have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
            field_simp [hp0, hp1]
    -- Expand ∏_{p ∈ S} ∑_{e ≤ M} 1/p^e = ∑_{f : S → range (M+1)} 1 / ∏ p^f(p) ≥ ∑_{m ∈ Icc 1 M} 1/m
    have hexp : ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ≤
        ∏ p ∈ S, ∑ e ∈ Finset.range (M + 1), (1 : ℝ) / (p : ℝ) ^ e := by
      rw [Finset.prod_sum]
      let F := Fintype.piFinset (fun _ : S => Finset.range (M + 1))
      let eval (f : S → ℕ) : ℕ := ∏ p ∈ S.attach, p.1 ^ f p
      have himg_sub : Finset.Icc 1 M ⊆ F.image eval := fun m hm => by
        have hpos_m : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        refine Finset.mem_image.mpr ⟨fun p => m.factorization p.1,
          Fintype.mem_piFinset.mpr fun p => Finset.mem_range.mpr
            (Nat.lt_succ_of_le (le_trans (Nat.le_of_lt (Nat.factorization_lt p.1 (by omega))) (Finset.mem_Icc.mp hm).2)), ?_⟩
        dsimp only [eval]
        rw [Finset.prod_attach S fun q => q ^ m.factorization q]
        have hsub : m.primeFactors ⊆ S := fun q hq =>
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
            (by have := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)).trans (Finset.mem_Icc.mp hm).2; omega),
            Nat.prime_of_mem_primeFactors hq⟩
        rw [← Finset.prod_subset hsub fun q hq hnot => by
          have : m.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd fun hdvd =>
            hnot (Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hq).2, hdvd, by omega⟩)
          simp [this]]
        exact Nat.prod_factorization_pow_eq_self (by omega)
      calc ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ)
          ≤ ∑ m ∈ F.image eval, (1 : ℝ) / (m : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity
        _ ≤ ∑ f ∈ F, (1 : ℝ) / (eval f : ℝ) := by
            classical
            rw [← Finset.sum_fiberwise_of_maps_to (g := eval) (t := F.image eval)
              (fun f hf => Finset.mem_image_of_mem eval hf)]
            refine Finset.sum_le_sum fun m hm => ?_
            obtain ⟨f₀, hf₀, rfl⟩ := Finset.mem_image.mp hm
            have hmem : f₀ ∈ F.filter (fun f => eval f = eval f₀) :=
              Finset.mem_filter.mpr ⟨hf₀, rfl⟩
            exact Finset.single_le_sum (f := fun f => (1 : ℝ) / (eval f : ℝ)) (fun _ _ => by positivity) hmem
        _ = ∑ f ∈ F, ∏ p ∈ S.attach, (1 : ℝ) / (p.1 : ℝ) ^ (f p) :=
            Finset.sum_congr rfl fun f _ => by
              dsimp only [eval]
              rw [Finset.prod_div_distrib, Finset.prod_const_one]
              push_cast; rfl
        _ = _ := by
            refine Finset.sum_bij (fun f _ => fun p hp => f ⟨p, hp⟩) ?_ ?_ ?_ ?_
            · intro f hf; exact Finset.mem_pi.mpr fun p hp => Fintype.mem_piFinset.mp hf ⟨p, hp⟩
            · intro f₁ _ f₂ _ h; funext ⟨p, hp⟩; exact congrFun (congrFun h p) hp
            · intro g hg; exact ⟨fun p => g p.1 p.2,
                Fintype.mem_piFinset.mpr fun p => Finset.mem_pi.mp hg p.1 p.2, rfl⟩
            · intro f _
              have hcon : ∏ p ∈ S.attach, (1 : ℝ) / (p.1 : ℝ) ^ (f p) =
                  ∏ p ∈ S.attach, (1 : ℝ) / (p.1 : ℝ) ^ (if hp : p.1 ∈ S then f ⟨p.1, hp⟩ else 0) :=
                Finset.prod_congr rfl fun p _ => by simp [p.2]
              simp
    exact hexp.trans (rprod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hgeom)
  have hnth_top : Tendsto (Nat.nth Nat.Prime) atTop atTop :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  exact tendsto_atTop_mono hle (hharm.comp hnth_top)

private lemma ratio_div_totient_tendsto_zero :
    Tendsto (fun k : ℕ => ((N k : ℝ) / ((N k).totient : ℝ)) / ((N k).totient : ℝ)) atTop (𝓝 0) := by
  have hle : ∀ k : ℕ, 1 ≤ k →
      ((N k : ℝ) / ((N k).totient : ℝ)) / ((N k).totient : ℝ) ≤ 2 * (2 / 5 : ℝ) ^ (k - 1) := by
    intro k hk
    let S := (Finset.range (Nat.nth Nat.Prime k + 1)).filter Nat.Prime
    have hprod : ((N k : ℝ) / ((N k).totient : ℝ)) / ((N k).totient : ℝ) =
        ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by
      unfold N; rw [primorial_totient_eq, primorial, div_div, ← sq, Nat.cast_prod, Nat.cast_prod,
        ← Finset.prod_pow, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p := (Finset.mem_filter.mp hp).2.one_lt.le
      rw [Nat.cast_sub hp1, Nat.cast_one]
    rw [hprod]
    have h2mem : 2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have hle2 : Nat.nth Nat.Prime 0 ≤ Nat.nth Nat.Prime k :=
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.zero_le k)
      rw [Nat.nth_prime_zero_eq_two] at hle2; omega), Nat.prime_two⟩
    have h3mem : 3 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have hle3 : Nat.nth Nat.Prime 1 ≤ Nat.nth Nat.Prime k :=
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hk
      rw [Nat.nth_prime_one_eq_three] at hle3; omega), Nat.prime_three⟩
    have h3mem' : 3 ∈ S.erase 2 := Finset.mem_erase.mpr ⟨by norm_num, h3mem⟩
    rw [← Finset.mul_prod_erase S _ h2mem, ← Finset.mul_prod_erase (S.erase 2) _ h3mem']
    have h2v : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) ^ 2 = 2 := by norm_num
    have h3v : ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1) ^ 2 = 3 / 4 := by norm_num
    rw [h2v, h3v]
    have hrest : ∏ p ∈ (S.erase 2).erase 3, (p : ℝ) / ((p : ℝ) - 1) ^ 2 ≤
        ∏ _p ∈ (S.erase 2).erase 3, (2 / 5 : ℝ) :=
      rprod_le_prod (fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))).2.two_le
        exact div_nonneg (by linarith) (sq_nonneg _)) fun p hp => by
        have hne3 : p ≠ 3 := Finset.ne_of_mem_erase hp
        have hne2 : p ≠ 2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
        have hpr := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))).2
        have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
          have := hpr.two_le
          have hne4 : p ≠ 4 := fun h4 => by subst h4; norm_num at hpr
          exact_mod_cast (by omega : 5 ≤ p)
        rw [div_le_div_iff₀ (pow_pos (by linarith) 2) (by norm_num)]; nlinarith
    rw [Finset.prod_const] at hrest
    have hcard : ((S.erase 2).erase 3).card = k - 1 := by
      have hScard : S.card = k + 1 := by
        have hbij : S = (Finset.range (k + 1)).image (Nat.nth Nat.Prime) := by
          ext p; simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          constructor
          · rintro ⟨hplt, hpr⟩
            refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hpr⟩
            have hle := Nat.count_monotone Nat.Prime (show p ≤ Nat.nth Nat.Prime k by omega)
            rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at hle; omega
          · rintro ⟨i, hi, rfl⟩
            refine ⟨?_, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i⟩
            have hle_i : Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime k :=
              (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (show i ≤ k by omega)
            omega
        rw [hbij, Finset.card_image_of_injective _ (Nat.nth_injective Nat.infinite_setOfPred_prime),
          Finset.card_range]
      rw [Finset.card_erase_of_mem h3mem', Finset.card_erase_of_mem h2mem, hScard]; omega
    rw [hcard] at hrest
    have hpow_nn : (0 : ℝ) ≤ (2 / 5 : ℝ) ^ (k - 1) := by positivity
    nlinarith
  have hzero : Tendsto (fun k : ℕ => 2 * (2 / 5 : ℝ) ^ (k - 1)) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num : (2 / 5 : ℝ) < 1)
    have h2 : Tendsto (fun k : ℕ => (2 / 5 : ℝ) ^ (k - 1)) atTop (𝓝 0) :=
      h1.comp (tendsto_sub_atTop_nat 1)
    simpa using h2.const_mul 2
  exact squeeze_zero' (Eventually.of_forall fun k => by positivity)
    (eventually_atTop.mpr ⟨1, hle⟩) hzero

/-! ### Section 3: Exact CRT Evaluation & Small-Primes Double Count -/

/-- Number of distinct residues of `T` modulo `p`. -/
private def numRes (p : ℕ) (T : Finset ℕ) : ℕ :=
  (T.image (fun t : ℕ => (t : ZMod p))).card

private lemma numRes_le_card (p : ℕ) (T : Finset ℕ) : numRes p T ≤ T.card :=
  Finset.card_image_le

private lemma numRes_pos {p : ℕ} {T : Finset ℕ} (hT : T.Nonempty) : 1 ≤ numRes p T :=
  Finset.card_pos.mpr (hT.image _)

private lemma numRes_le_p {p : ℕ} [NeZero p] (T : Finset ℕ) : numRes p T ≤ p := by
  unfold numRes
  exact (Finset.card_le_univ _).trans_eq (ZMod.card p)

private lemma card_avoid_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (T : Finset ℕ) :
    ((Finset.range (∏ p ∈ P, p)).filter fun a => ∀ t ∈ T, (∏ p ∈ P, p).Coprime (a + t)).card =
      ∏ p ∈ P, (p - numRes p T) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P' hnot ih =>
    have hpr : p.Prime := hP p (Finset.mem_insert_self _ _)
    have hP' : ∀ q ∈ P', q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop_pn : p.Coprime (∏ q ∈ P', q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hpr (hP' q hq)).mpr fun h => hnot (h ▸ hq)
    let n' := ∏ q ∈ P', q
    have hp_pos : 0 < p := hpr.pos
    have hn'_pos : 0 < n' := Finset.prod_pos fun q hq => (hP' q hq).pos
    let A₁ := (Finset.range p).filter fun a => ∀ t ∈ T, p.Coprime (a + t)
    let A₂ := (Finset.range n').filter fun a => ∀ t ∈ T, n'.Coprime (a + t)
    have hA₁ : A₁.card = p - numRes p T := by
      have : NeZero p := ⟨hp_pos.ne'⟩
      let bad : Finset (ZMod p) := T.image fun t : ℕ => -(t : ZMod p)
      have hbad_card : bad.card = numRes p T := by
        unfold numRes
        refine Finset.card_bij (fun (x : ZMod p) _ => -x) ?_ ?_ ?_
        · intro x hx; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_image.mpr ⟨t, ht, by simp⟩
        · intro _ _ _ _ h; exact neg_injective h
        · intro y hy; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
          exact ⟨-(t : ZMod p), Finset.mem_image.mpr ⟨t, ht, rfl⟩, by simp⟩
      have hbij : A₁.card = (Finset.univ \ bad).card := by
        refine Finset.card_bij (fun (a : ℕ) _ => (a : ZMod p)) ?_ ?_ ?_
        · intro a ha
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
          obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hmem
          have h0 : ((a + t : ℕ) : ZMod p) = 0 := by
            rw [Nat.cast_add, ← heq]; ring
          have hdvd : p ∣ a + t := (ZMod.natCast_eq_zero_iff (a + t) p).mp h0
          have hcop : Nat.gcd p (a + t) = 1 := (Finset.mem_filter.mp ha).2 t ht
          exact hpr.not_dvd_one (hcop ▸ Nat.dvd_gcd dvd_rfl hdvd)
        · intro a₁ ha₁ a₂ ha₂ heq
          have h1 := Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1
          have h2 := Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1
          have hv := congrArg ZMod.val heq
          rwa [ZMod.val_natCast, Nat.mod_eq_of_lt h1, ZMod.val_natCast, Nat.mod_eq_of_lt h2] at hv
        · intro x hx
          have hnot_bad := (Finset.mem_sdiff.mp hx).2
          refine ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt x), fun t ht => ?_⟩,
            ZMod.natCast_zmod_val x⟩
          rw [hpr.coprime_iff_not_dvd]
          intro hdvd
          apply hnot_bad
          have h0 : ((x.val + t : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
          rw [Nat.cast_add, ZMod.natCast_zmod_val] at h0
          exact Finset.mem_image.mpr ⟨t, ht, by linear_combination -h0⟩
      rw [hbij, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card, hbad_card]
    have hbij_prod : ((Finset.range (p * n')).filter fun a => ∀ t ∈ T, (p * n').Coprime (a + t)).card =
        (A₁ ×ˢ A₂).card := by
      have : NeZero p := ⟨hp_pos.ne'⟩
      have : NeZero n' := ⟨hn'_pos.ne'⟩
      let e : ZMod (p * n') ≃+* ZMod p × ZMod n' := ZMod.chineseRemainder hcop_pn
      refine Finset.card_bij (fun a _ => (a % p, a % n')) ?_ ?_ ?_
      · intro a ha
        have hall := (Finset.mem_filter.mp ha).2
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hp_pos),
          fun t ht => ?_⟩, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hn'_pos),
          fun t ht => ?_⟩⟩
        · have hc : Nat.Coprime (a + t) p := (Nat.coprime_mul_iff_left.mp (hall t ht)).1.symm
          have hmod : a % p + t ≡ a + t [MOD p] := Nat.ModEq.add_right t (Nat.mod_modEq a p)
          exact Nat.Coprime.symm (show Nat.gcd (a % p + t) p = 1 by rw [hmod.gcd_eq]; exact hc)
        · have hc : Nat.Coprime (a + t) n' := (Nat.coprime_mul_iff_left.mp (hall t ht)).2.symm
          have hmod : a % n' + t ≡ a + t [MOD n'] := Nat.ModEq.add_right t (Nat.mod_modEq a n')
          exact Nat.Coprime.symm (show Nat.gcd (a % n' + t) n' = 1 by rw [hmod.gcd_eq]; exact hc)
      · intro a₁ ha₁ a₂ ha₂ heq
        have h1 : a₁ < p * n' := Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1
        have h2 : a₂ < p * n' := Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1
        have he1 : (a₁ : ZMod p) = (a₂ : ZMod p) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by
            change a₁ % p = a₂ % p; exact congrArg Prod.fst heq)
        have he2 : (a₁ : ZMod n') = (a₂ : ZMod n') :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by
            change a₁ % n' = a₂ % n'; exact congrArg Prod.snd heq)
        have hee : e (a₁ : ZMod (p * n')) = e (a₂ : ZMod (p * n')) := by
          rw [map_natCast, map_natCast]; exact Prod.ext he1 he2
        have hza : (a₁ : ZMod (p * n')) = (a₂ : ZMod (p * n')) := e.injective hee
        have hv := congrArg ZMod.val hza
        rwa [ZMod.val_natCast, Nat.mod_eq_of_lt h1, ZMod.val_natCast, Nat.mod_eq_of_lt h2] at hv
      · rintro ⟨a₁, a₂⟩ hmem
        have ⟨ha₁, ha₂⟩ := Finset.mem_product.mp hmem
        let x : ZMod (p * n') := e.symm ((a₁ : ZMod p), (a₂ : ZMod n'))
        have hxp : x.val % p = a₁ := by
          have h1 : (x.val : ZMod p) = (a₁ : ZMod p) := by
            have := congrArg Prod.fst (e.apply_symm_apply ((a₁ : ZMod p), (a₂ : ZMod n')))
            change (e x).1 = (a₁ : ZMod p) at this
            rw [← ZMod.natCast_zmod_val x, map_natCast] at this; exact this
          have hv := congrArg ZMod.val h1
          rwa [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1)] at hv
        have hxn : x.val % n' = a₂ := by
          have h2 : (x.val : ZMod n') = (a₂ : ZMod n') := by
            have := congrArg Prod.snd (e.apply_symm_apply ((a₁ : ZMod p), (a₂ : ZMod n')))
            change (e x).2 = (a₂ : ZMod n') at this
            rw [← ZMod.natCast_zmod_val x, map_natCast] at this; exact this
          have hv := congrArg ZMod.val h2
          rwa [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1)] at hv
        refine ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt x), fun t ht => ?_⟩,
          Prod.ext hxp hxn⟩
        refine Nat.coprime_mul_iff_left.mpr ⟨?_, ?_⟩
        · have hmod : x.val + t ≡ a₁ + t [MOD p] := by
            rw [← hxp]; exact Nat.ModEq.add_right t (Nat.mod_modEq x.val p).symm
          exact Nat.Coprime.symm (show Nat.gcd (x.val + t) p = 1 by
            rw [hmod.gcd_eq]; exact ((Finset.mem_filter.mp ha₁).2 t ht).symm)
        · have hmod : x.val + t ≡ a₂ + t [MOD n'] := by
            rw [← hxn]; exact Nat.ModEq.add_right t (Nat.mod_modEq x.val n').symm
          exact Nat.Coprime.symm (show Nat.gcd (x.val + t) n' = 1 by
            rw [hmod.gcd_eq]; exact ((Finset.mem_filter.mp ha₂).2 t ht).symm)
    rw [Finset.prod_insert hnot, Finset.prod_insert hnot, hbij_prod, Finset.card_product, hA₁, ih hP']

/-- Exact double-count average over `a : Fin r → Fin M_B` for small primes `p ∈ P`. -/
private lemma sum_small_weight_eq {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (r : ℕ) :
    let M := ∏ p ∈ P, p
    ∑ a : Fin r → Fin M,
        ∏ p ∈ P, ((p - numRes p (insert 0 (Finset.univ.image fun i => (a i).1)) : ℕ) : ℝ) / ((p : ℝ) - 1) =
      (∏ p ∈ P, ((p : ℝ) - 1)) ^ r := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    dsimp only
    simp only [Finset.prod_empty, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc : (Finset.univ : Finset (Fin r → Fin 1)).card = 1 := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; simp
    exact_mod_cast hc
  | @insert p P' hnot ih =>
    have hpr : p.Prime := hP p (Finset.mem_insert_self _ _)
    have hP' : ∀ q ∈ P', q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop_pn : p.Coprime (∏ q ∈ P', q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hpr (hP' q hq)).mpr fun h => hnot (h ▸ hq)
    let n' := ∏ q ∈ P', q
    have hp_pos : 0 < p := hpr.pos
    have hn'_pos : 0 < n' := Finset.prod_pos fun q hq => (hP' q hq).pos
    have : NeZero p := ⟨hp_pos.ne'⟩
    have : NeZero n' := ⟨hn'_pos.ne'⟩
    have : NeZero (p * n') := ⟨(mul_pos hp_pos hn'_pos).ne'⟩
    -- Single prime double count: ∑_{a : Fin r → Fin p} (p - ν_p({0} ∪ a)) / (p - 1) = (p - 1)^r
    have hsingle : ∑ a : Fin r → Fin p,
        ((p - numRes p (insert 0 (Finset.univ.image fun i => (a i).1)) : ℕ) : ℝ) / ((p : ℝ) - 1) =
        ((p : ℝ) - 1) ^ r := by
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        linarith
      rw [← Finset.sum_div]
      have hcnt : ∑ a : Fin r → Fin p,
          (p - numRes p (insert 0 (Finset.univ.image fun i => (a i).1))) = (p - 1) ^ (r + 1) := by
        have hterm : ∀ a : Fin r → Fin p,
            p - numRes p (insert 0 (Finset.univ.image fun i => (a i).1)) =
            (Finset.univ.filter fun x : ZMod p => x ≠ 0 ∧ ∀ i : Fin r, ((a i).1 : ZMod p) ≠ x).card := by
          intro a
          let img := (insert 0 (Finset.univ.image fun i => (a i).1)).image (fun t : ℕ => (t : ZMod p))
          have heq : Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ ∀ i : Fin r, ((a i).1 : ZMod p) ≠ x) =
              Finset.univ \ img := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
              img, Finset.image_insert, Finset.image_image, Finset.mem_insert,
              Finset.mem_image, Nat.cast_zero, not_or, not_exists]
            rfl
          have hcard_eq : numRes p (insert 0 (Finset.univ.image fun i => (a i).1)) = img.card := rfl
          rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card, hcard_eq]
        simp_rw [hterm]
        have hswap : ∑ a : Fin r → Fin p,
            (Finset.univ.filter fun x : ZMod p => x ≠ 0 ∧ ∀ i : Fin r, ((a i).1 : ZMod p) ≠ x).card =
            ∑ x : ZMod p, (Finset.univ.filter fun a : Fin r → Fin p => x ≠ 0 ∧ ∀ i : Fin r, ((a i).1 : ZMod p) ≠ x).card := by
          simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          exact Finset.sum_comm
        rw [hswap]
        have hinner : ∀ x : ZMod p,
            (Finset.univ.filter fun a : Fin r → Fin p => x ≠ 0 ∧ ∀ i : Fin r, ((a i).1 : ZMod p) ≠ x).card =
            if x = 0 then 0 else (p - 1) ^ r := fun x => by
          by_cases hx0 : x = 0
          · subst hx0; simp
          · rw [ite_eq_right hx0]
            have hfilt : Finset.univ.filter (fun a : Fin r → Fin p => x ≠ 0 ∧ ∀ i : Fin r, ((a i).1 : ZMod p) ≠ x) =
                Fintype.piFinset (fun _ : Fin r => Finset.univ.filter fun y : Fin p => (y.1 : ZMod p) ≠ x) := by
              ext a; simp [Fintype.mem_piFinset, hx0]
            rw [hfilt, Fintype.card_piFinset, Finset.prod_const, Finset.card_fin]
            congr 1
            have hyeq : (Finset.univ.filter fun y : Fin p => (y.1 : ZMod p) ≠ x) =
                Finset.univ.erase ⟨x.val, ZMod.val_lt x⟩ := by
              ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
                and_true, ne_eq, Fin.ext_iff]
              exact not_congr ⟨fun he => by
                  have hv := congrArg ZMod.val he
                  rwa [ZMod.val_natCast, Nat.mod_eq_of_lt y.2] at hv,
                fun he => by rw [he, ZMod.natCast_zmod_val]⟩
            rw [hyeq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        simp_rw [hinner]
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add,
          show Finset.univ.filter (fun x : ZMod p => ¬ x = 0) =
            Finset.univ.erase (0 : ZMod p) by ext x; simp,
          Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, ZMod.card, pow_succ']
      have hcnt_r : ∑ a : Fin r → Fin p,
          ((p - numRes p (insert 0 (Finset.univ.image fun i => (a i).1)) : ℕ) : ℝ) =
          ((p : ℝ) - 1) ^ (r + 1) := by
        have h1 : (((∑ a : Fin r → Fin p,
            (p - numRes p (insert 0 (Finset.univ.image fun i => (a i).1))) : ℕ)) : ℝ) =
            (((p - 1) ^ (r + 1) : ℕ) : ℝ) := by exact_mod_cast hcnt
        push_cast at h1; rw [Nat.cast_sub hpr.one_lt.le, Nat.cast_one] at h1; exact h1
      rw [hcnt_r, pow_succ]; field_simp [hp1.ne']
    -- Product factorization via CRT equivalence (Fin r → Fin (p * n')) ≃ (Fin r → Fin p) × (Fin r → Fin n')
    let e : ZMod (p * n') ≃+* ZMod p × ZMod n' := ZMod.chineseRemainder hcop_pn
    let φ : (Fin r → Fin (p * n')) → (Fin r → Fin p) × (Fin r → Fin n') :=
      fun a => (fun i => ⟨(a i).1 % p, Nat.mod_lt _ hp_pos⟩,
                fun i => ⟨(a i).1 % n', Nat.mod_lt _ hn'_pos⟩)
    have hφ_bij : Function.Bijective φ := by
      let ψ : (Fin r → Fin p) × (Fin r → Fin n') → (Fin r → Fin (p * n')) :=
        fun bc i =>
          let x := e.symm ((bc.1 i).1, (bc.2 i).1)
          ⟨x.val, ZMod.val_lt x⟩
      refine Function.bijective_iff_has_inverse.mpr ⟨ψ, ?_, ?_⟩
      · intro a; ext i; dsimp only [φ, ψ]
        have h1 : e ((a i).1 : ZMod (p * n')) = ((((a i).1 % p : ℕ) : ZMod p), (((a i).1 % n' : ℕ) : ZMod n')) := by
          rw [map_natCast]; exact Prod.ext
            ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq _ _).symm)
            ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq _ _).symm)
        have hx : e.symm (((a i).1 % p : ℕ), ((a i).1 % n' : ℕ)) = ((a i).1 : ZMod (p * n')) := by
          rw [← h1, e.symm_apply_apply]
        rw [hx, ZMod.val_natCast, Nat.mod_eq_of_lt (a i).2]
      · rintro ⟨b, c⟩; ext i
        · dsimp only [φ, ψ]
          have h1 : ((e.symm (((b i).1 : ZMod p), ((c i).1 : ZMod n'))).val : ZMod p) = ((b i).1 : ZMod p) := by
            have := congrArg Prod.fst (e.apply_symm_apply (((b i).1 : ZMod p), ((c i).1 : ZMod n')))
            rw [← ZMod.natCast_zmod_val (e.symm _), map_natCast] at this; exact this
          have hv := congrArg ZMod.val h1
          rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (b i).2] at hv
        · dsimp only [φ, ψ]
          have h2 : ((e.symm (((b i).1 : ZMod p), ((c i).1 : ZMod n'))).val : ZMod n') = ((c i).1 : ZMod n') := by
            have := congrArg Prod.snd (e.apply_symm_apply (((b i).1 : ZMod p), ((c i).1 : ZMod n')))
            rw [← ZMod.natCast_zmod_val (e.symm _), map_natCast] at this; exact this
          have hv := congrArg ZMod.val h2
          rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (c i).2] at hv
    have hnum_mod : ∀ (q : ℕ) (hq : q ∣ p * n') (a : Fin r → Fin (p * n')),
        numRes q (insert 0 (Finset.univ.image fun i => (a i).1)) =
        numRes q (insert 0 (Finset.univ.image fun i => (a i).1 % q)) := fun q _ a => by
      unfold numRes; congr 1; ext x; simp only [Finset.mem_image, Finset.mem_insert,
        exists_eq_or_imp, Nat.cast_zero, exists_exists_and_eq_and]
      have hcast : ∀ m : ℕ, ((m % q : ℕ) : ZMod q) = (m : ZMod q) := fun m =>
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq m q)
      simp_rw [hcast]
    dsimp only
    rw [Finset.prod_insert hnot, Finset.prod_insert hnot, mul_pow]
    have hsum_eq : ∑ a : Fin r → Fin (p * n'),
        ∏ q ∈ insert p P', ((q - numRes q (insert 0 (Finset.univ.image fun i => (a i).1)) : ℕ) : ℝ) / ((q : ℝ) - 1) =
        ∑ bc : (Fin r → Fin p) × (Fin r → Fin n'),
          (((p - numRes p (insert 0 (Finset.univ.image fun i => (bc.1 i).1)) : ℕ) : ℝ) / ((p : ℝ) - 1)) *
          (∏ q ∈ P', ((q - numRes q (insert 0 (Finset.univ.image fun i => (bc.2 i).1)) : ℕ) : ℝ) / ((q : ℝ) - 1)) := by
      refine Finset.sum_bij (fun a _ => φ a) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => hφ_bij.1 h)
        (fun bc _ => let ⟨a, ha⟩ := hφ_bij.2 bc; ⟨a, Finset.mem_univ _, ha⟩) fun a _ => ?_
      rw [Finset.prod_insert hnot]; congr 1
      · rw [hnum_mod p (dvd_mul_right p n') a]
      · refine Finset.prod_congr rfl fun q hq => ?_
        have hqn' : q ∣ n' := Finset.dvd_prod_of_mem id hq
        have hcast : ∀ m : ℕ, ((m % n' : ℕ) : ZMod q) = (m : ZMod q) := fun m =>
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq m n').of_dvd hqn')
        have himg_eq : (insert 0 (Finset.univ.image fun i => (a i).1)).image (fun t : ℕ => (t : ZMod q)) =
            (insert 0 (Finset.univ.image fun i => (a i).1 % n')).image (fun t : ℕ => (t : ZMod q)) := by
          ext x; simp only [Finset.mem_image, Finset.mem_insert, exists_eq_or_imp, Nat.cast_zero,
            exists_exists_and_eq_and]
          constructor
          · rintro (rfl | ⟨i, _, rfl⟩)
            · exact Or.inl rfl
            · exact Or.inr ⟨i, Finset.mem_univ _, hcast _⟩
          · rintro (rfl | ⟨i, _, rfl⟩)
            · exact Or.inl rfl
            · exact Or.inr ⟨i, Finset.mem_univ _, (hcast _).symm⟩
        dsimp only [φ, numRes]; rw [himg_eq]
    rw [hsum_eq, Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, hsingle, ih hP']

/-! ### Section 4: Moment Convergence `M_r(k, ⌊c · N_k / φ(N_k)⌋) → c^r / r!` -/

/-- Exact weight of a finite set `T` over primes in `P`. -/
private noncomputable def wPrimes (P : Finset ℕ) (T : Finset ℕ) : ℝ :=
  ∏ p ∈ P, ((p - numRes p T : ℕ) : ℝ) / ((p : ℝ) - 1)

private lemma wPrimes_nonneg (P : Finset ℕ) (T : Finset ℕ) : 0 ≤ wPrimes P T :=
  Finset.prod_nonneg fun p _ => by
    by_cases hp1 : (1 : ℝ) ≤ (p : ℝ)
    · exact div_nonneg (Nat.cast_nonneg _) (by linarith)
    · have : p = 0 := by
        by_contra h0; exact hp1 (by exact_mod_cast Nat.pos_of_ne_zero h0)
      subst this; norm_num

private lemma wPrimes_le_one {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {T : Finset ℕ} (hT : T.Nonempty) :
    wPrimes P T ≤ 1 :=
  rprod_le_one (fun p hp => div_nonneg (Nat.cast_nonneg _) (by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
    linarith)) fun p hp => by
    have hpr := hP p hp
    have : NeZero p := ⟨hpr.ne_zero⟩
    have h1 := numRes_pos (p := p) hT
    have h2 := numRes_le_p (p := p) T
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    rw [div_le_one (by linarith)]
    rw [Nat.cast_sub h2]
    have h1r : (1 : ℝ) ≤ (numRes p T : ℝ) := by exact_mod_cast h1
    linarith

/-- Squarefree divisor-sum bound for a single difference `m ∈ [1, h]`:
`∑_{m=1}^h (∏_{p ∈ (B, h], p ∣ m} (1 + K/p) - 1) ≤ h · (exp(K / B) - 1)`. -/
private lemma sum_diff_excess_le {B h : ℕ} (hB : 1 ≤ B) {K : ℝ} (hK : 0 ≤ K) :
    ∑ m ∈ Finset.Icc 1 h,
        (∏ p ∈ ((Finset.Ioc B h).filter Nat.Prime).filter (fun p => p ∣ m), (1 + K / (p : ℝ)) - 1) ≤
      (h : ℝ) * (Real.exp (K / (B : ℝ)) - 1) := by
  let Q := (Finset.Ioc B h).filter Nat.Prime
  have hexp : ∀ m ∈ Finset.Icc 1 h,
      ∏ p ∈ Q.filter (fun p => p ∣ m), (1 + K / (p : ℝ)) - 1 =
      ∑ D ∈ Q.powerset.erase ∅,
        if (∏ p ∈ D, p) ∣ m then K ^ D.card / (∏ p ∈ D, (p : ℝ)) else 0 := fun m _ => by
    have h1 : ∏ p ∈ Q.filter (fun p => p ∣ m), (1 + K / (p : ℝ)) =
        ∑ D ∈ (Q.filter (fun p => p ∣ m)).powerset, ∏ p ∈ D, (K / (p : ℝ)) :=
      Finset.prod_one_add (Q.filter (fun p => p ∣ m))
    have h2 : ∑ D ∈ (Q.filter (fun p => p ∣ m)).powerset, ∏ p ∈ D, (K / (p : ℝ)) =
        ∑ D ∈ Q.powerset, if (∏ p ∈ D, p) ∣ m then K ^ D.card / (∏ p ∈ D, (p : ℝ)) else 0 := by
      rw [← Finset.sum_filter]
      have hfilt_eq : Q.powerset.filter (fun D => (∏ p ∈ D, p) ∣ m) =
          (Q.filter (fun p => p ∣ m)).powerset := by
        ext D; simp only [Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨hDQ, hdiv⟩ p hp
          exact Finset.mem_filter.mpr ⟨hDQ hp, dvd_trans (Finset.dvd_prod_of_mem id hp) hdiv⟩
        · intro hD
          refine ⟨fun p hp => (Finset.mem_filter.mp (hD hp)).1, ?_⟩
          have hcop_prod : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ∣ m) → (∏ p ∈ T, p) ∣ m := fun T => by
            induction T using Finset.induction_on with
            | empty => intro _; simp
            | @insert p T hnot ih =>
              intro hT
              rw [Finset.prod_insert hnot]
              have hpp := (hT p (Finset.mem_insert_self _ _)).1
              have hpm := (hT p (Finset.mem_insert_self _ _)).2
              have hcop : p.Coprime (∏ q ∈ T, q) :=
                Nat.Coprime.prod_right fun q hq =>
                  (Nat.coprime_primes hpp (hT q (Finset.mem_insert_of_mem hq)).1).mpr fun h => hnot (h ▸ hq)
              exact hcop.mul_dvd_of_dvd_of_dvd hpm (ih fun q hq => hT q (Finset.mem_insert_of_mem hq))
          exact hcop_prod D fun p hp =>
            ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (hD hp)).1).2, (Finset.mem_filter.mp (hD hp)).2⟩
      rw [hfilt_eq]
      exact Finset.sum_congr rfl fun D _ => by
        rw [Finset.prod_div_distrib, Finset.prod_const]
    rw [h1, h2, ← Finset.add_sum_erase Q.powerset _ (Finset.empty_mem_powerset Q)]
    simp
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  have hterm : ∀ D ∈ Q.powerset.erase ∅,
      ∑ m ∈ Finset.Icc 1 h, (if (∏ p ∈ D, p) ∣ m then K ^ D.card / (∏ p ∈ D, (p : ℝ)) else 0) ≤
      (h : ℝ) * (K ^ D.card / (∏ p ∈ D, (p : ℝ)) ^ 2) := fun D hD => by
    let d := ∏ p ∈ D, p
    have hd_pos : 0 < d := Finset.prod_pos fun p hp =>
      (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hD) hp)).2.pos
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((Finset.Icc 1 h).filter (fun m => d ∣ m)).card ≤ h / d := by
      have hinj_d : ((Finset.Icc 1 h).filter (fun m => d ∣ m)).card ≤ (Finset.Icc 1 (h / d)).card := by
        refine Finset.card_le_card_of_injOn (fun m => m / d) ?_ ?_
        · intro m hm
          have ⟨hmI, hdm⟩ := Finset.mem_filter.mp hm
          have ⟨hm1, hmh⟩ := Finset.mem_Icc.mp hmI
          rw [Finset.mem_coe, Finset.mem_Icc]
          exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdm) hd_pos, Nat.div_le_div_right hmh⟩
        · intro m₁ hm₁ m₂ hm₂ heq
          dsimp only at heq
          have hd1 := (Finset.mem_filter.mp hm₁).2
          have hd2 := (Finset.mem_filter.mp hm₂).2
          rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
      exact hinj_d.trans_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    have hcard_r : (((Finset.Icc 1 h).filter (fun m => d ∣ m)).card : ℝ) ≤ (h : ℝ) / (d : ℝ) := by
      have h1 : (((Finset.Icc 1 h).filter (fun m => d ∣ m)).card : ℝ) ≤ ((h / d : ℕ) : ℝ) := by
        exact_mod_cast hcard_le
      have h2 : ((h / d : ℕ) : ℝ) * (d : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.div_mul_le_self h d
      exact h1.trans ((le_div_iff₀ (by exact_mod_cast hd_pos)).mpr h2)
    have hd_r : (d : ℝ) = ∏ p ∈ D, (p : ℝ) := by dsimp only [d]; rw [Nat.cast_prod]
    calc (((Finset.Icc 1 h).filter (fun m => d ∣ m)).card : ℝ) * (K ^ D.card / (∏ p ∈ D, (p : ℝ)))
        ≤ ((h : ℝ) / (d : ℝ)) * (K ^ D.card / (∏ p ∈ D, (p : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_r (by positivity)
      _ = (h : ℝ) * (K ^ D.card / (∏ p ∈ D, (p : ℝ)) ^ 2) := by rw [hd_r]; ring
  calc ∑ D ∈ Q.powerset.erase ∅, ∑ m ∈ Finset.Icc 1 h, _
      ≤ ∑ D ∈ Q.powerset.erase ∅, (h : ℝ) * (K ^ D.card / (∏ p ∈ D, (p : ℝ)) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (h : ℝ) * (∏ p ∈ Q, (1 + K / (p : ℝ) ^ 2) - 1) := by
        rw [← Finset.mul_sum]; congr 1
        have h1 : ∏ p ∈ Q, (1 + K / (p : ℝ) ^ 2) =
            ∑ D ∈ Q.powerset, K ^ D.card / (∏ p ∈ D, (p : ℝ)) ^ 2 := by
          rw [Finset.prod_one_add Q]
          exact Finset.sum_congr rfl fun D _ => by
            rw [Finset.prod_div_distrib, Finset.prod_const, Finset.prod_pow]
        rw [h1, ← Finset.add_sum_erase Q.powerset _ (Finset.empty_mem_powerset Q)]; simp
    _ ≤ (h : ℝ) * (Real.exp (K / (B : ℝ)) - 1) := by
        refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ 1) (Nat.cast_nonneg _)
        calc ∏ p ∈ Q, (1 + K / (p : ℝ) ^ 2)
            ≤ ∏ p ∈ Q, Real.exp (K / (p : ℝ) ^ 2) :=
              rprod_le_prod (fun _ _ => by positivity) fun p _ =>
                by linarith [Real.add_one_le_exp (K / (p : ℝ) ^ 2)]
          _ = Real.exp (K * ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ^ 2) := by
              rw [← Real.exp_sum, Finset.mul_sum]
              congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ Real.exp (K / (B : ℝ)) := Real.exp_le_exp.mpr (by
              calc K * ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ^ 2
                  ≤ K * (1 / (B : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_primes_Ioc_le (M := h) hB) hK
                _ = K / (B : ℝ) := mul_one_div K (B : ℝ))

/-- Tail upper excess bound summed over all `S ∈ (Icc 1 h).powersetCard r`. -/
private lemma sum_tail_excess_le {B h r : ℕ} (hB : 1 ≤ B) (hr : 1 ≤ r)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hBC₁ : C₁ ≤ (B : ℝ)) :
    let L := (r + 1).choose 2
    let K := (L : ℝ) * (2 : ℝ) ^ L * C₁
    let Q := (Finset.Ioc B h).filter Nat.Prime
    ∑ S ∈ (Finset.Icc 1 h).powersetCard r,
        (∏ p ∈ Q.filter (fun p => numRes p (insert 0 S) < r + 1), (1 + C₁ / (p : ℝ)) - 1) ≤
      (h : ℝ) ^ r * (Real.exp (K / (B : ℝ)) - 1) := by
  intro L K Q
  have hL_pos : 0 < L := Nat.choose_pos (by omega)
  have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  let pairs : Finset (Fin (r + 1) × Fin (r + 1)) := Finset.univ.filter fun ij => ij.1 < ij.2
  have hpairs_card : pairs.card = L := by
    have hbij : pairs.card = ((Finset.range (r + 1)).powersetCard 2).card := by
      refine Finset.card_bij (fun ij _ => {ij.1.1, ij.2.1}) ?_ ?_ ?_
      · intro ⟨i, j⟩ hij
        have hlt : i.1 < j.1 := (Finset.mem_filter.mp hij).2
        have hi2 : i.1 < r + 1 := i.2
        have hj2 : j.1 < r + 1 := j.2
        refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, Finset.card_pair (Nat.ne_of_lt hlt)⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_range]; rcases hx with rfl | rfl <;> omega
      · intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
        have l1 : i₁.1 < j₁.1 := (Finset.mem_filter.mp h₁).2
        have l2 : i₂.1 < j₂.1 := (Finset.mem_filter.mp h₂).2
        have hmin1 : i₁.1 ∈ ({i₂.1, j₂.1} : Finset ℕ) := heq ▸ Finset.mem_insert_self _ _
        have hmax1 : j₁.1 ∈ ({i₂.1, j₂.1} : Finset ℕ) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmin1 hmax1
        exact Prod.ext (Fin.ext (by rcases hmin1 with h | h <;> rcases hmax1 with h' | h' <;> omega))
          (Fin.ext (by rcases hmin1 with h | h <;> rcases hmax1 with h' | h' <;> omega))
      · intro T hT
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hT).2
        have hsub := (Finset.mem_powersetCard.mp hT).1
        have ha := Finset.mem_range.mp (hsub (Finset.mem_insert_self _ _))
        have hb := Finset.mem_range.mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        rcases lt_or_gt_of_ne hab with h | h
        · exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
        · exact ⟨(⟨b, hb⟩, ⟨a, ha⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, Finset.pair_comm _ _⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_range]
  have hpointwise : ∀ S ∈ (Finset.Icc 1 h).powersetCard r,
      let lst := (insert 0 S).sort (· ≤ ·)
      let u : Fin (r + 1) → ℕ := fun i => lst.getD i.1 0
      ∏ p ∈ Q.filter (fun p => numRes p (insert 0 S) < r + 1), (1 + C₁ / (p : ℝ)) - 1 ≤
        (1 / (L : ℝ)) * ∑ ij ∈ pairs,
          (∏ p ∈ Q.filter (fun p => p ∣ u ij.2 - u ij.1), (1 + K / (p : ℝ)) - 1) := by
    intro S hS
    have hSsub := (Finset.mem_powersetCard.mp hS).1
    have hScard := (Finset.mem_powersetCard.mp hS).2
    have h0not : 0 ∉ S := fun h0 => by have := (Finset.mem_Icc.mp (hSsub h0)).1; omega
    let T := insert 0 S
    have hTcard : T.card = r + 1 := by rw [Finset.card_insert_of_notMem h0not, hScard]
    let lst := T.sort (· ≤ ·)
    have hlen : lst.length = r + 1 := by rw [Finset.length_sort, hTcard]
    let u : Fin (r + 1) → ℕ := fun i => lst.getD i.1 0
    have hu_mono : StrictMono u := fun i j hij => by
      have hi : i.1 < lst.length := by omega
      have hj : j.1 < lst.length := by omega
      change lst.getD i.1 0 < lst.getD j.1 0
      rw [getD_eq_get hi, getD_eq_get hj]
      exact (List.pairwise_iff_getElem.mp (T.sortedLT_sort.pairwise)) i.1 j.1 hi hj hij
    have hu_mem : ∀ i : Fin (r + 1), u i ∈ T := fun i => by
      have hi : i.1 < lst.length := by omega
      change lst.getD i.1 0 ∈ T
      rw [getD_eq_get hi]
      exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    have hu_surj : ∀ x ∈ T, ∃ i : Fin (r + 1), u i = x := fun x hx => by
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hx)
      have hidx_r : idx < r + 1 := by change idx < lst.length at hidx; omega
      exact ⟨⟨idx, hidx_r⟩, by
        change lst.getD idx 0 = x; rw [getD_eq_get hidx]; exact hget⟩
    -- Every bad prime p divides u j - u i for some i < j
    have hbad_sub : Q.filter (fun p => numRes p T < r + 1) ⊆
        pairs.biUnion (fun ij => Q.filter (fun p => p ∣ u ij.2 - u ij.1)) := by
      intro p hp
      have ⟨hpQ, hlt⟩ := Finset.mem_filter.mp hp
      have hnot_inj : ¬ Set.InjOn (fun t : ℕ => (t : ZMod p)) (T : Set ℕ) := fun hinj => by
        have := Finset.card_image_of_injOn hinj
        rw [hTcard] at this
        change (T.image (fun t : ℕ => (t : ZMod p))).card < r + 1 at hlt; omega
      unfold Set.InjOn at hnot_inj; push Not at hnot_inj
      obtain ⟨a, ha, b, hb, hab_mod, hab_ne⟩ := hnot_inj
      obtain ⟨i, rfl⟩ := hu_surj a ha
      obtain ⟨j, rfl⟩ := hu_surj b hb
      rcases lt_or_gt_of_ne (fun h => hab_ne (congrArg u h)) with hij | hji
      · refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
          Finset.mem_filter.mpr ⟨hpQ, (Nat.modEq_iff_dvd' (hu_mono hij).le).mp
            ((ZMod.natCast_eq_natCast_iff (u i) (u j) p).mp hab_mod)⟩⟩
      · refine Finset.mem_biUnion.mpr ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩,
          Finset.mem_filter.mpr ⟨hpQ, (Nat.modEq_iff_dvd' (hu_mono hji).le).mp
            ((ZMod.natCast_eq_natCast_iff (u j) (u i) p).mp hab_mod.symm)⟩⟩
    let y (ij : Fin (r + 1) × Fin (r + 1)) : ℝ :=
      ∏ p ∈ Q.filter (fun p => p ∣ u ij.2 - u ij.1), (1 + C₁ / (p : ℝ))
    have h1_le_C : ∀ p : ℕ, (1 : ℝ) ≤ 1 + C₁ / (p : ℝ) := fun p => by
      linarith [div_nonneg hC₁ (Nat.cast_nonneg p)]
    have hy_ge1 : ∀ ij ∈ pairs, 1 ≤ y ij := fun _ _ =>
      rone_le_prod fun p _ => h1_le_C p
    have hprod_le : ∏ p ∈ Q.filter (fun p => numRes p T < r + 1), (1 + C₁ / (p : ℝ)) ≤
        ∏ ij ∈ pairs, y ij := by
      have h1 : ∏ p ∈ Q.filter (fun p => numRes p T < r + 1), (1 + C₁ / (p : ℝ)) ≤
          ∏ p ∈ pairs.biUnion (fun ij => Q.filter (fun p => p ∣ u ij.2 - u ij.1)), (1 + C₁ / (p : ℝ)) :=
        rprod_le_prod_of_subset_of_one_le hbad_sub fun p _ => h1_le_C p
      have h2 : ∀ A : Finset (Fin (r + 1) × Fin (r + 1)),
          ∏ p ∈ A.biUnion (fun ij => Q.filter (fun p => p ∣ u ij.2 - u ij.1)), (1 + C₁ / (p : ℝ)) ≤
          ∏ ij ∈ A, y ij := fun A => by
        induction A using Finset.induction_on with
        | empty => simp
        | @insert a A ha ih =>
          rw [Finset.biUnion_insert, Finset.prod_insert ha]
          have hmul := Finset.prod_union_inter (s₁ := Q.filter (fun p => p ∣ u a.2 - u a.1))
            (s₂ := A.biUnion (fun ij => Q.filter (fun p => p ∣ u ij.2 - u ij.1)))
            (f := fun p => 1 + C₁ / (p : ℝ))
          have hge1 : 1 ≤ ∏ p ∈ Q.filter (fun p => p ∣ u a.2 - u a.1) ∩
              A.biUnion (fun ij => Q.filter (fun p => p ∣ u ij.2 - u ij.1)), (1 + C₁ / (p : ℝ)) :=
            rone_le_prod fun p _ => h1_le_C p
          have hnn : 0 ≤ ∏ p ∈ Q.filter (fun p => p ∣ u a.2 - u a.1) ∪
              A.biUnion (fun ij => Q.filter (fun p => p ∣ u ij.2 - u ij.1)), (1 + C₁ / (p : ℝ)) :=
            Finset.prod_nonneg fun p _ => by linarith [h1_le_C p]
          calc _ ≤ (∏ p ∈ Q.filter (fun p => p ∣ u a.2 - u a.1), (1 + C₁ / (p : ℝ))) *
                ∏ p ∈ A.biUnion (fun ij => Q.filter (fun p => p ∣ u ij.2 - u ij.1)), (1 + C₁ / (p : ℝ)) := by
                nlinarith
            _ ≤ y a * ∏ ij ∈ A, y ij :=
                mul_le_mul_of_nonneg_left ih (Finset.prod_nonneg fun p _ => by linarith [h1_le_C p])
      exact h1.trans (h2 pairs)
    have hamgm : ∏ ij ∈ pairs, y ij ≤ (1 / (L : ℝ)) * ∑ ij ∈ pairs, (y ij) ^ L := by
      have hw_nn : ∀ _ij ∈ pairs, (0 : ℝ) ≤ 1 / (L : ℝ) := fun _ _ => by positivity
      have hw_sum : ∑ _ij ∈ pairs, (1 / (L : ℝ)) = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, hpairs_card, mul_one_div_cancel hL_pos_r.ne']
      have hgm := Real.geom_mean_le_arith_mean_weighted pairs (fun _ => 1 / (L : ℝ))
        (fun ij => (y ij) ^ L) hw_nn hw_sum (fun ij hij => pow_nonneg (by linarith [hy_ge1 ij hij]) L)
      have hlhs : ∏ ij ∈ pairs, ((y ij) ^ L) ^ (1 / (L : ℝ)) = ∏ ij ∈ pairs, y ij :=
        Finset.prod_congr rfl fun ij hij => by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hy_ge1 ij hij]),
            mul_one_div_cancel hL_pos_r.ne', Real.rpow_one]
      rw [hlhs, ← Finset.mul_sum] at hgm
      exact hgm
    have hpow_le : ∀ ij ∈ pairs,
        (y ij) ^ L ≤ ∏ p ∈ Q.filter (fun p => p ∣ u ij.2 - u ij.1), (1 + K / (p : ℝ)) := fun ij _ => by
      dsimp only [y]; rw [← Finset.prod_pow]
      refine rprod_le_prod (fun _ _ => by positivity) fun p hp => ?_
      have hp_gt : B < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
      have hpr_gt : (B : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt
      have hu1 : C₁ / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      exact (one_add_pow_le (by positivity) hu1).trans_eq (by dsimp only [K]; ring)
    have hsub1 : (1 / (L : ℝ)) * ∑ ij ∈ pairs, (y ij) ^ L - 1 =
        (1 / (L : ℝ)) * ∑ ij ∈ pairs, ((y ij) ^ L - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hpairs_card, mul_one]; field_simp [hL_pos_r.ne']
    calc ∏ p ∈ Q.filter (fun p => numRes p T < r + 1), (1 + C₁ / (p : ℝ)) - 1
        ≤ (1 / (L : ℝ)) * ∑ ij ∈ pairs, (y ij) ^ L - 1 := sub_le_sub_right (hprod_le.trans hamgm) 1
      _ = (1 / (L : ℝ)) * ∑ ij ∈ pairs, ((y ij) ^ L - 1) := hsub1
      _ ≤ (1 / (L : ℝ)) * ∑ ij ∈ pairs,
            (∏ p ∈ Q.filter (fun p => p ∣ u ij.2 - u ij.1), (1 + K / (p : ℝ)) - 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ij hij => sub_le_sub_right (hpow_le ij hij) 1) (by positivity)
  have hsum := Finset.sum_le_sum hpointwise
  rw [← Finset.mul_sum, Finset.sum_comm] at hsum
  -- For each pair (i, j), bound ∑_S (∏_{p∣u_j - u_i} (1 + K/p) - 1) ≤ h^(r-1) * ∑_{m=1}^h (...)
  have hpair_bd : ∀ ij ∈ pairs,
      ∑ S ∈ (Finset.Icc 1 h).powersetCard r,
        (∏ p ∈ Q.filter (fun p =>
          p ∣ ((insert 0 S).sort (· ≤ ·)).getD ij.2.1 0 - ((insert 0 S).sort (· ≤ ·)).getD ij.1.1 0),
          (1 + K / (p : ℝ)) - 1) ≤
      (h : ℝ) ^ r * (Real.exp (K / (B : ℝ)) - 1) := by
    intro ⟨i, j⟩ hij
    have hlt : i.1 < j.1 := (Finset.mem_filter.mp hij).2
    have hi_bd : i.1 < r + 1 := i.2
    have hj_bd : j.1 < r + 1 := j.2
    have hj_pos : 1 ≤ j.1 := by omega
    let g (m : ℕ) : ℝ := ∏ p ∈ Q.filter (fun p => p ∣ m), (1 + K / (p : ℝ)) - 1
    have hg_nn : ∀ m, 0 ≤ g m := fun m => by
      dsimp only [g]; linarith [rone_le_prod fun p (_ : p ∈ Q.filter (fun p => p ∣ m)) =>
        show (1 : ℝ) ≤ 1 + K / (p : ℝ) by linarith [div_nonneg (show 0 ≤ K by positivity) (Nat.cast_nonneg p)]]
    let encode (S : Finset ℕ) : ℕ × (Fin (r - 1) → ℕ) :=
      let u (k : ℕ) := ((insert 0 S).sort (· ≤ ·)).getD k 0
      (u j.1 - u i.1, fun t => u (if t.1 + 1 < j.1 then t.1 + 1 else t.1 + 2))
    let cod := Finset.Icc 1 h ×ˢ Fintype.piFinset (fun _ : Fin (r - 1) => Finset.Icc 1 h)
    have hmaps : ∀ S ∈ (Finset.Icc 1 h).powersetCard r, encode S ∈ cod := fun S hS => by
      have hSsub := (Finset.mem_powersetCard.mp hS).1
      have hScard := (Finset.mem_powersetCard.mp hS).2
      have h0not : 0 ∉ S := fun h0 => by have := (Finset.mem_Icc.mp (hSsub h0)).1; omega
      let lst := (insert 0 S).sort (· ≤ ·)
      have hlen : lst.length = r + 1 := by
        rw [Finset.length_sort, Finset.card_insert_of_notMem h0not, hScard]
      have hget_mem : ∀ k < r + 1, lst.getD k 0 ∈ insert 0 S := fun k hk => by
        have hkl : k < lst.length := by omega
        rw [getD_eq_get hkl]
        exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hkl)
      have hget0 : lst.getD 0 0 = 0 := by
        have h0l : 0 < lst.length := by omega
        have hle0 : lst[0]'h0l ≤ 0 := by
          obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.mp
            ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_self 0 S))
          conv_rhs => rw [← hval]
          by_cases hz : idx = 0
          · subst hz; exact le_rfl
          · exact ((List.pairwise_iff_getElem.mp (insert 0 S).sortedLT_sort.pairwise) 0 idx h0l hidx (by omega)).le
        rw [getD_eq_get h0l]; omega
      have hget_Icc : ∀ k, 1 ≤ k → k < r + 1 → lst.getD k 0 ∈ Finset.Icc 1 h := fun k hk1 hkr => by
        have h0l : 0 < lst.length := by omega
        have hkl : k < lst.length := by omega
        have hlt_k : lst.getD 0 0 < lst.getD k 0 := by
          rw [getD_eq_get h0l, getD_eq_get hkl]
          exact (List.pairwise_iff_getElem.mp (insert 0 S).sortedLT_sort.pairwise) 0 k h0l hkl (by omega)
        have hm := hget_mem k hkr
        rcases Finset.mem_insert.mp hm with he | hs
        · omega
        · exact hSsub hs
      have hdiff_lt : lst.getD i.1 0 < lst.getD j.1 0 := by
        have hil : i.1 < lst.length := by omega
        have hjl : j.1 < lst.length := by omega
        rw [getD_eq_get hil, getD_eq_get hjl]
        exact (List.pairwise_iff_getElem.mp (insert 0 S).sortedLT_sort.pairwise) i.1 j.1 hil hjl hlt
      have huj_le : lst.getD j.1 0 ≤ h := (Finset.mem_Icc.mp (hget_Icc j.1 hj_pos j.2)).2
      have hdiff_pos : 1 ≤ lst.getD j.1 0 - lst.getD i.1 0 := by omega
      have hdiff_le : lst.getD j.1 0 - lst.getD i.1 0 ≤ h := by omega
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hdiff_pos, hdiff_le⟩,
        Fintype.mem_piFinset.mpr fun t => ?_⟩
      have ht_bd : t.1 < r - 1 := t.2
      dsimp only [encode]; split_ifs with ht
      · exact hget_Icc (t.1 + 1) (by omega) (by omega)
      · exact hget_Icc (t.1 + 2) (by omega) (by omega)
    have hinj : Set.InjOn encode ((Finset.Icc 1 h).powersetCard r : Set (Finset ℕ)) := by
      intro S₁ hS₁ S₂ hS₂ heq
      have he1 := congrArg Prod.fst heq
      have he2 := congrArg Prod.snd heq
      have h01 : 0 ∉ S₁ := fun h0 => by have := (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hS₁).1 h0)).1; omega
      have h02 : 0 ∉ S₂ := fun h0 => by have := (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hS₂).1 h0)).1; omega
      let l₁ := (insert 0 S₁).sort (· ≤ ·)
      let l₂ := (insert 0 S₂).sort (· ≤ ·)
      have hl1 : l₁.length = r + 1 := by rw [Finset.length_sort, Finset.card_insert_of_notMem h01, (Finset.mem_powersetCard.mp hS₁).2]
      have hl2 : l₂.length = r + 1 := by rw [Finset.length_sort, Finset.card_insert_of_notMem h02, (Finset.mem_powersetCard.mp hS₂).2]
      have hget0_of : ∀ S : Finset ℕ, 0 ∉ S → S.card = r → ((insert 0 S).sort (· ≤ ·)).getD 0 0 = 0 := fun S h0 hc => by
        let l := (insert 0 S).sort (· ≤ ·)
        have hlen : l.length = r + 1 := by rw [Finset.length_sort, Finset.card_insert_of_notMem h0, hc]
        have h0l : 0 < l.length := by omega
        obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_self 0 S))
        have hle0 : l[0]'h0l ≤ 0 := by
          conv_rhs => rw [← hval]
          by_cases hz : idx = 0
          · subst hz; exact le_rfl
          · exact ((List.pairwise_iff_getElem.mp (insert 0 S).sortedLT_sort.pairwise) 0 idx h0l hidx (by omega)).le
        change l.getD 0 0 = 0; rw [getD_eq_get h0l]; omega
      have hall_eq : ∀ k < r + 1, l₁.getD k 0 = l₂.getD k 0 := fun k hk => by
        by_cases hk0 : k = 0
        · subst hk0; exact (hget0_of S₁ h01 (Finset.mem_powersetCard.mp hS₁).2).trans
            (hget0_of S₂ h02 (Finset.mem_powersetCard.mp hS₂).2).symm
        · by_cases hkj : k = j.1
          · subst hkj
            have hi_eq : l₁.getD i.1 0 = l₂.getD i.1 0 := by
              by_cases hi0 : i.1 = 0
              · rw [hi0]; exact (hget0_of S₁ h01 (Finset.mem_powersetCard.mp hS₁).2).trans
                  (hget0_of S₂ h02 (Finset.mem_powersetCard.mp hS₂).2).symm
              · have := congrFun he2 ⟨i.1 - 1, by omega⟩
                dsimp only [encode] at this
                rwa [ite_eq_left (by omega : i.1 - 1 + 1 < j.1), show i.1 - 1 + 1 = i.1 by omega] at this
            have hi1 : i.1 < l₁.length := by omega
            have hj1 : j.1 < l₁.length := by omega
            have hi2 : i.1 < l₂.length := by omega
            have hj2 : j.1 < l₂.length := by omega
            have hlt1 : l₁.getD i.1 0 < l₁.getD j.1 0 := by
              rw [getD_eq_get hi1, getD_eq_get hj1]
              exact (List.pairwise_iff_getElem.mp (insert 0 S₁).sortedLT_sort.pairwise) i.1 j.1 hi1 hj1 hlt
            have hlt2 : l₂.getD i.1 0 < l₂.getD j.1 0 := by
              rw [getD_eq_get hi2, getD_eq_get hj2]
              exact (List.pairwise_iff_getElem.mp (insert 0 S₂).sortedLT_sort.pairwise) i.1 j.1 hi2 hj2 hlt
            have he1' : l₁.getD j.1 0 - l₁.getD i.1 0 = l₂.getD j.1 0 - l₂.getD i.1 0 := he1
            omega
          · by_cases hlt_kj : k < j.1
            · have := congrFun he2 ⟨k - 1, by omega⟩
              dsimp only [encode] at this
              rwa [ite_eq_left (by omega : k - 1 + 1 < j.1), show k - 1 + 1 = k by omega] at this
            · have := congrFun he2 ⟨k - 2, by omega⟩
              dsimp only [encode] at this
              rwa [ite_eq_right (by omega : ¬ k - 2 + 1 < j.1), show k - 2 + 2 = k by omega] at this
      have hl_eq : l₁ = l₂ := List.ext_getElem (by omega) fun k h1 h2 => by
        have := hall_eq k (by omega)
        rwa [getD_eq_get h1, getD_eq_get h2] at this
      have hT_eq : insert 0 S₁ = insert 0 S₂ := by
        ext x; rw [← Finset.mem_sort (· ≤ ·), ← Finset.mem_sort (· ≤ ·)]
        change x ∈ l₁ ↔ x ∈ l₂; rw [hl_eq]
      have := congrArg (fun T => T.erase 0) hT_eq
      simpa [Finset.erase_insert h01, Finset.erase_insert h02] using this
    calc ∑ S ∈ (Finset.Icc 1 h).powersetCard r, g ((encode S).1)
        = ∑ p ∈ ((Finset.Icc 1 h).powersetCard r).image encode, g p.1 :=
          (Finset.sum_image (f := fun p : ℕ × (Fin (r - 1) → ℕ) => g p.1) hinj).symm
      _ ≤ ∑ p ∈ cod, g p.1 := Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp => let ⟨S, hS, hSe⟩ := Finset.mem_image.mp hp; hSe ▸ hmaps S hS)
          (fun p _ _ => hg_nn p.1)
      _ = (∑ m ∈ Finset.Icc 1 h, g m) * (h : ℝ) ^ (r - 1) := by
          simp only [cod, Finset.sum_product, Finset.sum_const, nsmul_eq_mul,
            Fintype.card_piFinset, Finset.prod_const, Finset.card_fin, Nat.card_Icc,
            show h + 1 - 1 = h by omega, Nat.cast_pow]
          rw [mul_comm, ← Finset.mul_sum, mul_comm]
      _ ≤ ((h : ℝ) * (Real.exp (K / (B : ℝ)) - 1)) * (h : ℝ) ^ (r - 1) :=
          mul_le_mul_of_nonneg_right (sum_diff_excess_le hB (by positivity)) (by positivity)
      _ = (h : ℝ) ^ r * (Real.exp (K / (B : ℝ)) - 1) := by
          rw [show (h : ℝ) * (Real.exp (K / (B : ℝ)) - 1) * (h : ℝ) ^ (r - 1) =
              (h : ℝ) ^ (1 + (r - 1)) * (Real.exp (K / (B : ℝ)) - 1) by rw [pow_add, pow_one]; ring,
            show 1 + (r - 1) = r by omega]
  calc ∑ S ∈ (Finset.Icc 1 h).powersetCard r, _
      ≤ (1 / (L : ℝ)) * ∑ ij ∈ pairs, ((h : ℝ) ^ r * (Real.exp (K / (B : ℝ)) - 1)) :=
        hsum.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpair_bd) (by positivity))
    _ = (h : ℝ) ^ r * (Real.exp (K / (B : ℝ)) - 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, hpairs_card]; field_simp [hL_pos_r.ne']

/-- Small-primes periodic sum converges to `(φ(M_B) / M_B)^r / r!` as `h → ∞`. -/
private lemma small_primes_sum_tendsto {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (r : ℕ) :
    let M := ∏ p ∈ P, p
    Tendsto (fun h : ℕ =>
      (∑ S ∈ (Finset.Icc 1 h).powersetCard r, wPrimes P (insert 0 S)) / (h : ℝ) ^ r)
      atTop (𝓝 (((∏ p ∈ P, ((p : ℝ) - 1)) / (M : ℝ)) ^ r / (r.factorial : ℝ))) := by
  intro M
  have hM_pos : 0 < M := Finset.prod_pos fun p hp => (hP p hp).pos
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hφ_eq := sum_small_weight_eq hP r
  -- Compare r! * ∑_S wPrimes P (insert 0 S) with ∑_{t : Fin r → Icc 1 h} wPrimes P (insert 0 (image t))
  let W (t : Fin r → ℕ) : ℝ := wPrimes P (insert 0 (Finset.univ.image t))
  have hW_nn : ∀ t, 0 ≤ W t := fun t => wPrimes_nonneg P _
  have hW_le1 : ∀ t, W t ≤ 1 := fun t => wPrimes_le_one hP (Finset.insert_nonempty _ _)
  let allT (h : ℕ) : Finset (Fin r → ℕ) := Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 h)
  let injT (h : ℕ) : Finset (Fin r → ℕ) := (allT h).filter Function.Injective
  have hinj_sum : ∀ h : ℕ,
      ∑ t ∈ injT h, W t = (r.factorial : ℝ) * ∑ S ∈ (Finset.Icc 1 h).powersetCard r, wPrimes P (insert 0 S) := by
    intro h
    have hfib := Finset.sum_fiberwise_of_maps_to (s := injT h) (t := (Finset.Icc 1 h).powersetCard r)
      (g := fun t => Finset.univ.image t) (f := W) fun t ht => by
        have ⟨ha, hi⟩ := Finset.mem_filter.mp ht
        refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, ?_⟩
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact Fintype.mem_piFinset.mp ha i
        · rw [Finset.card_image_of_injective _ hi, Finset.card_fin]
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hcon : ∑ t ∈ (injT h).filter (fun t => Finset.univ.image t = S), W t =
        ∑ _t ∈ (injT h).filter (fun t => Finset.univ.image t = S), wPrimes P (insert 0 S) :=
      Finset.sum_congr rfl fun t ht => by dsimp only [W]; rw [(Finset.mem_filter.mp ht).2]
    rw [hcon, Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- |{t : Fin r → Icc 1 h | Injective t ∧ image t = S}| = r!
    let eS : Fin r ≃ S := Fintype.equivOfCardEq (by simp [(Finset.mem_powersetCard.mp hS).2])
    have hcard : ((injT h).filter (fun t => Finset.univ.image t = S)).card = r.factorial := by
      refine (Finset.card_bij (fun (σ : Equiv.Perm (Fin r)) _ => fun i => (eS (σ i)).1)
        ?_ ?_ ?_).symm.trans (by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin])
      · intro σ _
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
          (Finset.mem_powersetCard.mp hS).1 (eS (σ i)).2,
          fun i j hij => σ.injective (eS.injective (Subtype.ext hij))⟩, ?_⟩
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ (eS (σ i)).2,
          fun hx => ⟨σ.symm (eS.symm ⟨x, hx⟩), by simp⟩⟩
      · intro σ₁ _ σ₂ _ h; ext i
        have := congrFun h i
        exact congrArg Fin.val (eS.injective (Subtype.ext this))
      · intro t ht
        have ⟨hinj_t, himg⟩ := Finset.mem_filter.mp ht
        have hinj_f := (Finset.mem_filter.mp hinj_t).2
        have hmem_t : ∀ i : Fin r, t i ∈ S := fun i => himg ▸ Finset.mem_image_of_mem t (Finset.mem_univ i)
        let f : Fin r → Fin r := fun i => eS.symm ⟨t i, hmem_t i⟩
        have hf_inj : Function.Injective f := fun i j hij =>
          hinj_f (congrArg Subtype.val (eS.symm.injective hij))
        refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), Finset.mem_univ _, ?_⟩
        ext i; simp [Equiv.ofBijective_apply, f]
    exact_mod_cast hcard
  have hdiag_le : ∀ h : ℕ, ((allT h \ injT h).card : ℝ) ≤ (r.choose 2 : ℝ) * (h : ℝ) ^ (r - 1) := fun h => by
    have hsub : allT h \ injT h ⊆
        (Finset.univ.filter fun ij : Fin r × Fin r => ij.1 < ij.2).biUnion
          (fun ij => (allT h).filter fun t => t ij.1 = t ij.2) := by
      intro t ht
      have ⟨ha, hni⟩ := Finset.mem_sdiff.mp ht
      have hnot : ¬ Function.Injective t := fun h' => hni (Finset.mem_filter.mpr ⟨ha, h'⟩)
      simp only [Function.Injective, not_forall] at hnot
      obtain ⟨i, j, hij, hne⟩ := hnot
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
          Finset.mem_filter.mpr ⟨ha, hij⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
          Finset.mem_filter.mpr ⟨ha, hij.symm⟩⟩
    have hpc : (Finset.univ.filter fun ij : Fin r × Fin r => ij.1 < ij.2).card = r.choose 2 := by
      refine Finset.card_bij (fun ij _ => {ij.1.1, ij.2.1}) ?_ ?_ ?_ |>.trans (by
        rw [Finset.card_powersetCard, Finset.card_range])
      · intro ⟨i, j⟩ hij
        have hlt : i.1 < j.1 := (Finset.mem_filter.mp hij).2
        have hi2 : i.1 < r := i.2
        have hj2 : j.1 < r := j.2
        refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, Finset.card_pair (Nat.ne_of_lt hlt)⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_range]; rcases hx with rfl | rfl <;> omega
      · intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
        have l1 : i₁.1 < j₁.1 := (Finset.mem_filter.mp h₁).2
        have l2 : i₂.1 < j₂.1 := (Finset.mem_filter.mp h₂).2
        have h1 : i₁.1 ∈ ({i₂.1, j₂.1} : Finset ℕ) := heq ▸ Finset.mem_insert_self _ _
        have h2 : j₁.1 ∈ ({i₂.1, j₂.1} : Finset ℕ) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        exact Prod.ext (Fin.ext (by rcases h1 with h | h <;> rcases h2 with h' | h' <;> omega))
          (Fin.ext (by rcases h1 with h | h <;> rcases h2 with h' | h' <;> omega))
      · intro T hT
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hT).2
        have ha := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hT).1 (Finset.mem_insert_self _ _))
        have hb := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hT).1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        rcases lt_or_gt_of_ne hab with h | h
        · exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
        · exact ⟨(⟨b, hb⟩, ⟨a, ha⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, Finset.pair_comm _ _⟩
    have heach : ∀ ij ∈ Finset.univ.filter (fun ij : Fin r × Fin r => ij.1 < ij.2),
        ((allT h).filter fun t => t ij.1 = t ij.2).card ≤ h ^ (r - 1) := by
      intro ⟨i, j⟩ hij
      have hlt : i.1 < j.1 := (Finset.mem_filter.mp hij).2
      have hcard_map : ((allT h).filter fun t => t i = t j).card ≤
          (Fintype.piFinset (fun _ : Fin (r - 1) => Finset.Icc 1 h)).card := by
        refine Finset.card_le_card_of_injOn (fun t k => t ⟨if k.1 < j.1 then k.1 else k.1 + 1, by
          split_ifs <;> omega⟩) ?_ ?_
        · intro t ht
          exact Fintype.mem_piFinset.mpr fun k =>
            Fintype.mem_piFinset.mp (Finset.mem_filter.mp ht).1 _
        · intro t₁ ht₁ t₂ ht₂ heq
          have he₁ := (Finset.mem_filter.mp ht₁).2
          have he₂ := (Finset.mem_filter.mp ht₂).2
          have hval : ∀ k : Fin r, k ≠ j → t₁ k = t₂ k := fun k hkj => by
            by_cases hlt_k : k.1 < j.1
            · have := congrFun heq ⟨k.1, by omega⟩
              simpa [hlt_k] using this
            · have := congrFun heq ⟨k.1 - 1, by omega⟩
              have hnot : ¬ k.1 - 1 < j.1 := by
                have : k.1 ≠ j.1 := fun h => hkj (Fin.ext h); omega
              have hkeq : k.1 - 1 + 1 = k.1 := by omega
              simpa [hnot, hkeq] using this
          ext k
          by_cases hkj : k = j
          · subst hkj; rw [← he₁, ← he₂]; exact hval i (fun h => by have := congrArg Fin.val h; omega)
          · exact hval k hkj
      simpa [Fintype.card_piFinset, Nat.card_Icc] using hcard_map
    have hnat : (allT h \ injT h).card ≤ r.choose 2 * h ^ (r - 1) :=
      ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans
        ((Finset.sum_le_sum heach).trans_eq (by rw [Finset.sum_const, smul_eq_mul, hpc]))
    exact_mod_cast hnat
  -- Periodic residue-class sandwich for ∑_{t ∈ allT h} W t
  let φM := ∏ p ∈ P, ((p : ℝ) - 1)
  have hall_sandwich : ∀ h : ℕ,
      (((h / M : ℕ) : ℝ) * φM) ^ r ≤ ∑ t ∈ allT h, W t ∧
      ∑ t ∈ allT h, W t ≤ (((h / M + 1 : ℕ) : ℝ) * φM) ^ r := by
    intro h
    have hfib := Finset.sum_fiberwise_of_maps_to (s := allT h)
      (t := (Finset.univ : Finset (Fin r → Fin M)))
      (g := fun t i => ⟨t i % M, Nat.mod_lt _ hM_pos⟩) (f := W) (fun _ _ => Finset.mem_univ _)
    rw [← hfib]
    have hW_mod : ∀ t : Fin r → ℕ, W t = W (fun i => t i % M) := fun t => by
      dsimp only [W]; unfold wPrimes
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpM : p ∣ M := Finset.dvd_prod_of_mem id hp
      congr 2
      have hcast : ∀ m : ℕ, ((m % M : ℕ) : ZMod p) = (m : ZMod p) := fun m =>
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq m M).of_dvd hpM)
      have himg : (insert 0 (Finset.univ.image t)).image (fun x : ℕ => (x : ZMod p)) =
          (insert 0 (Finset.univ.image fun i => t i % M)).image (fun x : ℕ => (x : ZMod p)) := by
        ext x; simp only [Finset.mem_image, Finset.mem_insert, exists_eq_or_imp, Nat.cast_zero,
          exists_exists_and_eq_and]
        exact ⟨fun h => h.elim Or.inl (fun ⟨i, _, hi⟩ => Or.inr ⟨i, Finset.mem_univ _, (hcast _).trans hi⟩),
               fun h => h.elim Or.inl (fun ⟨i, _, hi⟩ => Or.inr ⟨i, Finset.mem_univ _, (hcast _).symm.trans hi⟩)⟩
      unfold numRes; rw [himg]
    have hcls_bounds : ∀ a : Fin M,
        h / M ≤ ((Finset.Icc 1 h).filter fun m => m % M = a.1).card ∧
        ((Finset.Icc 1 h).filter fun m => m % M = a.1).card ≤ h / M + 1 := fun a => by
      constructor
      · have hle := Finset.card_le_card_of_injOn (fun k => if a.1 = 0 then (k + 1) * M else k * M + a.1)
          (s := Finset.range (h / M)) (t := (Finset.Icc 1 h).filter fun m => m % M = a.1) ?_ ?_
        · simpa [Finset.card_range] using hle
        · intro k hk; rw [Finset.mem_coe, Finset.mem_range] at hk
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
          split_ifs with ha0
          · refine ⟨⟨by nlinarith, ?_⟩, by rw [Nat.mul_mod_left, ha0]⟩
            have := Nat.div_mul_le_self h M; nlinarith
          · have ha_pos : 1 ≤ a.1 := Nat.pos_of_ne_zero ha0
            have ha_lt : a.1 < M := a.2
            refine ⟨⟨Nat.le_add_left_of_le ha_pos, ?_⟩, by
              rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ha_lt]⟩
            have hdm := Nat.div_mul_le_self h M; nlinarith
        · intro k₁ _ k₂ _ heq; dsimp only at heq; split_ifs at heq with ha0
          · have := Nat.eq_of_mul_eq_mul_right hM_pos heq; omega
          · exact Nat.eq_of_mul_eq_mul_right hM_pos (by omega)
      · have hle := Finset.card_le_card_of_injOn (fun m => m / M)
          (s := (Finset.Icc 1 h).filter fun m => m % M = a.1) (t := Finset.range (h / M + 1)) ?_ ?_
        · simpa [Finset.card_range] using hle
        · intro m hm; rw [Finset.mem_coe, Finset.mem_range]
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
          exact Nat.lt_succ_of_le (Nat.div_le_div_right (c := M) this)
        · intro m₁ hm₁ m₂ hm₂ heq; dsimp only at heq
          have h1 := (Finset.mem_filter.mp hm₁).2
          have h2 := (Finset.mem_filter.mp hm₂).2
          rw [← Nat.div_add_mod m₁ M, ← Nat.div_add_mod m₂ M, heq, h1, h2]
    have hfib_card : ∀ a : Fin r → Fin M,
        (h / M) ^ r ≤ ((allT h).filter fun t => (fun i => (⟨t i % M, Nat.mod_lt _ hM_pos⟩ : Fin M)) = a).card ∧
        ((allT h).filter fun t => (fun i => (⟨t i % M, Nat.mod_lt _ hM_pos⟩ : Fin M)) = a).card ≤ (h / M + 1) ^ r := by
      intro a
      have heq_pi : ((allT h).filter fun t => (fun i => (⟨t i % M, Nat.mod_lt _ hM_pos⟩ : Fin M)) = a) =
          Fintype.piFinset (fun i : Fin r => (Finset.Icc 1 h).filter fun m => m % M = (a i).1) := by
        ext t; simp only [allT, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
          funext_iff, Fin.ext_iff]
        exact ⟨fun ⟨ht, hmod⟩ i => ⟨ht i, hmod i⟩, fun hall => ⟨fun i => (hall i).1, fun i => (hall i).2⟩⟩
      rw [heq_pi, Fintype.card_piFinset]
      constructor
      · calc (h / M) ^ r = ∏ _i : Fin r, (h / M) := by rw [Finset.prod_const, Finset.card_fin]
          _ ≤ ∏ i : Fin r, ((Finset.Icc 1 h).filter fun m => m % M = (a i).1).card :=
              Finset.prod_le_prod (f := fun _ => h / M)
                (g := fun i : Fin r => ((Finset.Icc 1 h).filter fun m => m % M = (a i).1).card)
                fun i _ => (hcls_bounds (a i)).1
      · calc ∏ i : Fin r, ((Finset.Icc 1 h).filter fun m => m % M = (a i).1).card
            ≤ ∏ _i : Fin r, (h / M + 1) :=
              Finset.prod_le_prod
                (f := fun i : Fin r => ((Finset.Icc 1 h).filter fun m => m % M = (a i).1).card)
                (g := fun _ => h / M + 1) fun i _ => (hcls_bounds (a i)).2
          _ = (h / M + 1) ^ r := by rw [Finset.prod_const, Finset.card_fin]
    have hcon : ∀ a : Fin r → Fin M,
        ∑ t ∈ (allT h).filter (fun t => (fun i => (⟨t i % M, Nat.mod_lt _ hM_pos⟩ : Fin M)) = a), W t =
        (((allT h).filter fun t => (fun i => (⟨t i % M, Nat.mod_lt _ hM_pos⟩ : Fin M)) = a).card : ℝ) * W (fun i => (a i).1) := by
      intro a
      rw [show ∑ t ∈ _, W t = ∑ _t ∈ _, W (fun i => (a i).1) from
        Finset.sum_congr rfl fun t ht => by
          rw [hW_mod t]; congr 1; ext i
          exact congrArg Fin.val (congrFun (Finset.mem_filter.mp ht).2 i),
        Finset.sum_const, nsmul_eq_mul]
    simp_rw [hcon]
    constructor
    · calc (((h / M : ℕ) : ℝ) * φM) ^ r
          = ((h / M : ℕ) : ℝ) ^ r * φM ^ r := mul_pow _ _ _
        _ = ∑ a : Fin r → Fin M, ((h / M : ℕ) : ℝ) ^ r * W (fun i => (a i).1) := by
            rw [← Finset.mul_sum]; congr 1; exact hφ_eq.symm
        _ ≤ _ := Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_right (by exact_mod_cast (hfib_card a).1) (hW_nn _)
    · calc _ ≤ ∑ a : Fin r → Fin M, ((h / M + 1 : ℕ) : ℝ) ^ r * W (fun i => (a i).1) :=
            Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_right (by exact_mod_cast (hfib_card a).2) (hW_nn _)
        _ = ((h / M + 1 : ℕ) : ℝ) ^ r * φM ^ r := by
            rw [← Finset.mul_sum]; exact congrArg _ hφ_eq
        _ = (((h / M + 1 : ℕ) : ℝ) * φM) ^ r := (mul_pow _ _ _).symm
  -- Squeeze as h → ∞
  have hinv_h : Tendsto (fun h : ℕ => (1 : ℝ) / (h : ℝ)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun h => (one_div (h : ℝ)).symm
  have hq_lo : Tendsto (fun h : ℕ => (((h / M : ℕ) : ℝ) * φM / (h : ℝ)) ^ r / (r.factorial : ℝ))
      atTop (𝓝 ((φM / (M : ℝ)) ^ r / (r.factorial : ℝ))) := by
    have hq : Tendsto (fun h : ℕ => ((h / M : ℕ) : ℝ) / (h : ℝ)) atTop (𝓝 (1 / (M : ℝ))) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun h : ℕ => 1 / (M : ℝ) - 1 / (h : ℝ))
        (h := fun _ => 1 / (M : ℝ)) ?_ tendsto_const_nhds ?_ ?_
      · simpa using tendsto_const_nhds.sub hinv_h
      · exact eventually_atTop.mpr ⟨1, fun h hh => by
          have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
          have h1 : (h : ℝ) - (M : ℝ) ≤ ((h / M : ℕ) : ℝ) * (M : ℝ) := by
            have hnat : h ≤ h / M * M + M := by
              have hd := Nat.div_add_mod h M
              have hm := Nat.mod_lt h hM_pos
              rw [mul_comm] at hd; omega
            have hr : (h : ℝ) ≤ ((h / M : ℕ) : ℝ) * (M : ℝ) + (M : ℝ) := by exact_mod_cast hnat
            linarith
          have h2 : ((h : ℝ) - (M : ℝ)) / ((M : ℝ) * (h : ℝ)) ≤ ((h / M : ℕ) : ℝ) / (h : ℝ) := by
            rw [div_le_div_iff₀ (mul_pos hM_pos_r hhpos) hhpos]; nlinarith
          have heq : ((h : ℝ) - (M : ℝ)) / ((M : ℝ) * (h : ℝ)) = 1 / (M : ℝ) - 1 / (h : ℝ) := by
            field_simp [hM_pos_r.ne', hhpos.ne']
          linarith⟩
      · exact eventually_atTop.mpr ⟨1, fun h hh => by
          have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
          rw [div_le_div_iff₀ hhpos hM_pos_r]
          have : ((h / M : ℕ) : ℝ) * (M : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.div_mul_le_self h M
          linarith⟩
    have hmul := ((hq.mul_const φM).pow r).div_const (r.factorial : ℝ)
    rw [show (1 : ℝ) / (M : ℝ) * φM = φM / (M : ℝ) by ring] at hmul
    exact hmul.congr fun h => by ring
  have hq_hi : Tendsto (fun h : ℕ => (((h / M + 1 : ℕ) : ℝ) * φM / (h : ℝ)) ^ r / (r.factorial : ℝ))
      atTop (𝓝 ((φM / (M : ℝ)) ^ r / (r.factorial : ℝ))) := by
    have hq : Tendsto (fun h : ℕ => ((h / M + 1 : ℕ) : ℝ) / (h : ℝ)) atTop (𝓝 (1 / (M : ℝ))) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun _ => 1 / (M : ℝ))
        (h := fun h : ℕ => 1 / (M : ℝ) + 1 / (h : ℝ)) tendsto_const_nhds ?_ ?_ ?_
      · simpa using tendsto_const_nhds.add hinv_h
      · exact eventually_atTop.mpr ⟨1, fun h hh => by
          have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
          rw [div_le_div_iff₀ hM_pos_r hhpos]
          have hd := Nat.div_add_mod h M; have hm := Nat.mod_lt h hM_pos
          have : (h : ℝ) ≤ ((h / M + 1 : ℕ) : ℝ) * (M : ℝ) := by
            exact_mod_cast (by nlinarith : h ≤ (h / M + 1) * M)
          linarith⟩
      · exact eventually_atTop.mpr ⟨1, fun h hh => by
          have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
          have h1 : ((h / M : ℕ) : ℝ) * (M : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.div_mul_le_self h M
          have heq : 1 / (M : ℝ) + 1 / (h : ℝ) = ((h : ℝ) + (M : ℝ)) / ((M : ℝ) * (h : ℝ)) := by
            field_simp [hM_pos_r.ne', hhpos.ne']
          rw [heq, div_le_div_iff₀ hhpos (mul_pos hM_pos_r hhpos)]
          push_cast; nlinarith⟩
    have hmul := ((hq.mul_const φM).pow r).div_const (r.factorial : ℝ)
    rw [show (1 : ℝ) / (M : ℝ) * φM = φM / (M : ℝ) by ring] at hmul
    exact hmul.congr fun h => by ring
  have herr_zero : Tendsto (fun h : ℕ =>
      (r.choose 2 : ℝ) / ((r.factorial : ℝ) * (h : ℝ))) atTop (𝓝 0) := by
    have h1 := hinv_h.const_mul ((r.choose 2 : ℝ) / (r.factorial : ℝ))
    rw [mul_zero] at h1
    exact h1.congr fun h => by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun h : ℕ => (((h / M : ℕ) : ℝ) * φM / (h : ℝ)) ^ r / (r.factorial : ℝ) -
      (r.choose 2 : ℝ) / ((r.factorial : ℝ) * (h : ℝ)))
    (h := fun h : ℕ => (((h / M + 1 : ℕ) : ℝ) * φM / (h : ℝ)) ^ r / (r.factorial : ℝ))
    (by simpa using hq_lo.sub herr_zero) hq_hi ?_ ?_
  · exact eventually_atTop.mpr ⟨1, fun h hh => by
      have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
      have hfac : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
      have hdiff : ∑ t ∈ allT h, W t - ∑ t ∈ injT h, W t ≤ (r.choose 2 : ℝ) * (h : ℝ) ^ (r - 1) := by
        have hpart := Finset.sum_sdiff (s₁ := injT h) (s₂ := allT h) (f := W) (Finset.filter_subset _ _)
        have h1 : ∑ t ∈ allT h \ injT h, W t ≤ ∑ _t ∈ allT h \ injT h, (1 : ℝ) :=
          Finset.sum_le_sum fun t _ => hW_le1 t
        rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
        linarith [hdiag_le h]
      have hlo := (hall_sandwich h).1
      have hsum_inj := hinj_sum h
      have hrhs_eq : (((h / M : ℕ) : ℝ) * φM / (h : ℝ)) ^ r / (r.factorial : ℝ) =
          (((h / M : ℕ) : ℝ) * φM) ^ r / ((r.factorial : ℝ) * (h : ℝ) ^ r) := by
        rw [div_pow, div_div]; ring
      rw [hrhs_eq]
      have hpow_eq : (r.choose 2 : ℝ) / ((r.factorial : ℝ) * (h : ℝ)) =
          (r.choose 2 : ℝ) * (h : ℝ) ^ (r - 1) / ((r.factorial : ℝ) * (h : ℝ) ^ r) := by
        cases r with
        | zero => simp
        | succ r' =>
          have : (h : ℝ) ^ (r' + 1) = (h : ℝ) ^ r' * (h : ℝ) := by rw [pow_succ]
          simp only [Nat.add_sub_cancel]; rw [this]; field_simp [hhpos.ne', hfac.ne']
      rw [hpow_eq, ← sub_div]
      have hmain : (((h / M : ℕ) : ℝ) * φM) ^ r - (r.choose 2 : ℝ) * (h : ℝ) ^ (r - 1) ≤
          (r.factorial : ℝ) * ∑ S ∈ (Finset.Icc 1 h).powersetCard r, wPrimes P (insert 0 S) := by
        linarith
      calc _ ≤ ((r.factorial : ℝ) * ∑ S ∈ (Finset.Icc 1 h).powersetCard r, wPrimes P (insert 0 S)) /
              ((r.factorial : ℝ) * (h : ℝ) ^ r) :=
            div_le_div_of_nonneg_right hmain (by positivity)
        _ = _ := by field_simp [hfac.ne']⟩
  · exact eventually_atTop.mpr ⟨1, fun h hh => by
      have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
      have hfac : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
      have hle_all : ∑ t ∈ injT h, W t ≤ ∑ t ∈ allT h, W t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun t _ _ => hW_nn t
      have hhi := (hall_sandwich h).2
      have hsum_inj := hinj_sum h
      have hrhs_eq : (((h / M + 1 : ℕ) : ℝ) * φM / (h : ℝ)) ^ r / (r.factorial : ℝ) =
          (((h / M + 1 : ℕ) : ℝ) * φM) ^ r / ((r.factorial : ℝ) * (h : ℝ) ^ r) := by
        rw [div_pow, div_div]; ring
      rw [hrhs_eq]
      calc _ = ((r.factorial : ℝ) * ∑ S ∈ (Finset.Icc 1 h).powersetCard r, wPrimes P (insert 0 S)) /
              ((r.factorial : ℝ) * (h : ℝ) ^ r) := by field_simp [hfac.ne']
        _ ≤ (((h / M + 1 : ℕ) : ℝ) * φM) ^ r / ((r.factorial : ℝ) * (h : ℝ) ^ r) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)⟩

/-- `r`-th binomial moment `M_r(k, h) = (1/φ(N_k)) ∑_{a coprime to N_k} C(X(a, h), r)`. -/
private noncomputable def binomMoment (r k h : ℕ) : ℝ :=
  (∑ S ∈ (Finset.Icc 1 h).powersetCard r,
    wPrimes ((Finset.range (Nat.nth Nat.Prime k + 1)).filter Nat.Prime) (insert 0 S))

private lemma binomMoment_eq (r k h : ℕ) :
    binomMoment r k h =
      (∑ a ∈ (Finset.range (N k)).filter (N k).Coprime,
        ((((Finset.Icc 1 h).filter fun t => (N k).Coprime (a + t)).card).choose r : ℝ)) /
        ((N k).totient : ℝ) := by
  let S_k := (Finset.range (Nat.nth Nat.Prime k + 1)).filter Nat.Prime
  have hSk_pr : ∀ p ∈ S_k, p.Prime := fun _ hp => (Finset.mem_filter.mp hp).2
  have hNk_eq : N k = ∏ p ∈ S_k, p := rfl
  have hφ_pos : (0 : ℝ) < ((N k).totient : ℝ) := by exact_mod_cast totient_N_pos k
  have hφ_eq : ((N k).totient : ℝ) = ∏ p ∈ S_k, ((p : ℝ) - 1) := by
    unfold N; rw [primorial_totient_eq, Nat.cast_prod]
    exact Finset.prod_congr rfl fun p hp => by rw [Nat.cast_sub (hSk_pr p hp).one_lt.le, Nat.cast_one]
  have hswap : ∑ a ∈ (Finset.range (N k)).filter (N k).Coprime,
        ((((Finset.Icc 1 h).filter fun t => (N k).Coprime (a + t)).card).choose r) =
      ∑ S ∈ (Finset.Icc 1 h).powersetCard r,
        ((Finset.range (N k)).filter fun a => ∀ t ∈ insert 0 S, (N k).Coprime (a + t)).card := by
    have hch : ∀ a : ℕ, (((Finset.Icc 1 h).filter fun t => (N k).Coprime (a + t)).card).choose r =
        (((Finset.Icc 1 h).powersetCard r).filter fun S => ∀ t ∈ S, (N k).Coprime (a + t)).card := by
      intro a
      rw [← Finset.card_powersetCard]
      congr 1; ext S; simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨fun t ht => (h1 ht).1, h2⟩, fun t ht => (h1 ht).2⟩,
             fun ⟨⟨h1, h2⟩, h3⟩ => ⟨fun t ht => ⟨h1 ht, h3 t ht⟩, h2⟩⟩
    simp_rw [hch, Finset.card_eq_sum_ones, Finset.sum_filter]
    have hpull : ∀ a : ℕ,
        (if (N k).Coprime a then
          ∑ S ∈ (Finset.Icc 1 h).powersetCard r, if ∀ t ∈ S, (N k).Coprime (a + t) then (1 : ℕ) else 0
         else 0) =
        ∑ S ∈ (Finset.Icc 1 h).powersetCard r,
          if ∀ t ∈ insert 0 S, (N k).Coprime (a + t) then (1 : ℕ) else 0 := fun a => by
      by_cases ha : (N k).Coprime a
      · rw [ite_eq_left ha]
        refine Finset.sum_congr rfl fun S _ => ?_
        simp only [Finset.mem_insert, forall_eq_or_imp, add_zero]
        exact if_congr (iff_of_eq (propext ⟨fun h => ⟨ha, h⟩, fun h => h.2⟩)) rfl rfl
      · rw [ite_eq_right ha]
        exact (Finset.sum_eq_zero fun S _ => by
          simp only [Finset.mem_insert, forall_eq_or_imp, add_zero]
          exact ite_eq_right fun h => ha h.1).symm
    simp_rw [hpull]
    exact Finset.sum_comm
  have hcast : ∑ a ∈ (Finset.range (N k)).filter (N k).Coprime,
        ((((Finset.Icc 1 h).filter fun t => (N k).Coprime (a + t)).card).choose r : ℝ) =
      ∑ S ∈ (Finset.Icc 1 h).powersetCard r,
        (((Finset.range (N k)).filter fun a => ∀ t ∈ insert 0 S, (N k).Coprime (a + t)).card : ℝ) := by
    exact_mod_cast hswap
  rw [hcast, Finset.sum_div]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hc := card_avoid_primes hSk_pr (insert 0 S)
  rw [← hNk_eq] at hc
  rw [hc, hφ_eq, Nat.cast_prod, ← Finset.prod_div_distrib]; rfl

private lemma fac_rew {p ν r : ℕ} (hp : 2 ≤ p) (hν : ν ≤ p) :
    (((p - ν : ℕ) : ℝ) / ((p : ℝ) - 1)) / (1 - 1 / (p : ℝ)) ^ r =
      (1 - (ν : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ (r + 1) := by
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have h1p_eq : (1 : ℝ) - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by field_simp [hp_ne]
  rw [Nat.cast_sub hν, h1p_eq, div_pow, div_pow,
    pow_succ ((p : ℝ) - 1) r, pow_succ (p : ℝ) r]
  field_simp [hp_ne, hp1_ne, pow_ne_zero r hp_ne, pow_ne_zero r hp1_ne]

private lemma fac_hi_bad {p ν r : ℕ} (hp : 2 * r + 2 ≤ p) (hν : 1 ≤ ν) :
    (1 - (ν : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ (r + 1) ≤
      1 + ((r : ℝ) * (2 : ℝ) ^ (r + 1)) / (p : ℝ) := by
  have hp_r : (2 * r + 2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h1p_pos : 0 < 1 - 1 / (p : ℝ) := sub_pos.mpr ((div_lt_one hp_pos).mpr (by linarith))
  have hden_pos : 0 < (1 - 1 / (p : ℝ)) ^ (r + 1) := pow_pos h1p_pos _
  have hnum_le : 1 - (ν : ℝ) / (p : ℝ) ≤ 1 - 1 / (p : ℝ) :=
    sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast hν) hp_pos.le) 1
  calc (1 - (ν : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ (r + 1)
      ≤ (1 - 1 / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ (r + 1) :=
        div_le_div_of_nonneg_right hnum_le hden_pos.le
    _ = (1 + 1 / ((p : ℝ) - 1)) ^ r := by
        rw [pow_succ']
        have hinv_eq : (1 - 1 / (p : ℝ)) / ((1 - 1 / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ r) =
            ((1 - 1 / (p : ℝ)) ^ r)⁻¹ := by field_simp [h1p_pos.ne']
        have hbase : (1 - 1 / (p : ℝ))⁻¹ = 1 + 1 / ((p : ℝ) - 1) := by
          field_simp [hp_pos.ne', hp1_pos.ne']; ring
        rw [hinv_eq, ← inv_pow, hbase]
    _ ≤ (1 + 2 / (p : ℝ)) ^ r := by
        have h1p1_nn : 0 ≤ 1 + 1 / ((p : ℝ) - 1) := add_nonneg zero_le_one (div_nonneg zero_le_one hp1_pos.le)
        have hle_step : 1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
          rw [div_le_div_iff₀ hp1_pos hp_pos]; linarith
        exact pow_le_pow_left₀ h1p1_nn (by linarith) r
    _ ≤ 1 + ((r : ℝ) * (2 : ℝ) ^ (r + 1)) / (p : ℝ) := by
        have h2p_nn : 0 ≤ 2 / (p : ℝ) := div_nonneg (by norm_num) hp_pos.le
        have h2p_1 : 2 / (p : ℝ) ≤ 1 := by rw [div_le_one hp_pos]; linarith
        exact (one_add_pow_le (L := r) (u := 2 / (p : ℝ)) h2p_nn h2p_1).trans_eq (by
          rw [pow_succ]; ring)

private lemma fac_hi_good {p r : ℕ} (hp : 2 * r + 2 ≤ p) :
    (1 - ((r + 1 : ℕ) : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ (r + 1) ≤ 1 := by
  have hp_r : (2 * r + 2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have h1p_pos : 0 < 1 - 1 / (p : ℝ) := sub_pos.mpr ((div_lt_one hp_pos).mpr (by linarith))
  have hden_pos : 0 < (1 - 1 / (p : ℝ)) ^ (r + 1) := pow_pos h1p_pos _
  rw [div_le_one hden_pos]
  have h1p_le : 1 / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr (by linarith)
  have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(1 / (p : ℝ))) (r + 1)
  have hlhs : 1 + ((r + 1 : ℕ) : ℝ) * (-(1 / (p : ℝ))) = 1 - ((r + 1 : ℕ) : ℝ) / (p : ℝ) := by ring
  have hrhs : 1 + -(1 / (p : ℝ)) = 1 - 1 / (p : ℝ) := by ring
  rwa [hlhs, hrhs] at hbern

private lemma fac_nonneg {p ν r : ℕ} (hp : 2 ≤ p) :
    0 ≤ (((p - ν : ℕ) : ℝ) / ((p : ℝ) - 1)) / (1 - 1 / (p : ℝ)) ^ r := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have h1p_nn : 0 ≤ 1 - 1 / (p : ℝ) := sub_nonneg.mpr ((div_le_one hp_pos).mpr (by linarith))
  exact div_nonneg (div_nonneg (Nat.cast_nonneg _) (by linarith)) (pow_nonneg h1p_nn r)

private lemma bm_combine_bounds {α : Type*} (I : Finset α) (w R U : α → ℝ)
    {tailProd mainK bm target c δ ε₀ ε expTail : ℝ} {r : ℕ}
    (hδ_pos : 0 < δ) (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ ε)
    (htail_nn : 0 ≤ tailProd)
    (hw0 : ∀ S ∈ I, 0 ≤ w S) (hw1 : ∀ S ∈ I, w S ≤ 1)
    (hR_lo : ∀ S ∈ I, 1 - δ ≤ R S)
    (hR_hi : ∀ S ∈ I, R S ≤ U S)
    (hU1 : ∀ S ∈ I, 1 ≤ U S)
    (hmainK_eq : mainK = (∑ S ∈ I, w S) * tailProd)
    (hmainK_le : mainK ≤ c ^ r + 1)
    (hbm_eq : bm = ∑ S ∈ I, w S * tailProd * R S)
    (hsumU : ∑ S ∈ I, (U S - 1) ≤ expTail)
    (hbound_prod : tailProd * expTail ≤ δ * c ^ r)
    (hδ_eq : δ * (c ^ r + 1) = ε₀ / 4)
    (hsm : |mainK - target| < ε₀ / 4) :
    dist bm target < ε := by
  have hbm_lo : (1 - δ) * mainK ≤ bm := by
    rw [hmainK_eq, hbm_eq]
    calc (1 - δ) * ((∑ S ∈ I, w S) * tailProd)
        = ∑ S ∈ I, w S * tailProd * (1 - δ) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ S ∈ I, w S * tailProd * R S := Finset.sum_le_sum fun S hS =>
          mul_le_mul_of_nonneg_left (hR_lo S hS) (mul_nonneg (hw0 S hS) htail_nn)
  have hsplit : ∑ S ∈ I, w S * tailProd * R S =
      (∑ S ∈ I, w S) * tailProd + tailProd * ∑ S ∈ I, w S * (R S - 1) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hex_le : ∑ S ∈ I, w S * (R S - 1) ≤ expTail := by
    refine (Finset.sum_le_sum fun S hS => ?_).trans hsumU
    have h1 : w S * (R S - 1) ≤ w S * (U S - 1) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right (hR_hi S hS) 1) (hw0 S hS)
    have h2 : w S * (U S - 1) ≤ 1 * (U S - 1) :=
      mul_le_mul_of_nonneg_right (hw1 S hS) (sub_nonneg.mpr (hU1 S hS))
    exact h1.trans (by rwa [one_mul] at h2)
  have hbm_hi : bm ≤ mainK + δ * c ^ r := by
    rw [hbm_eq, hsplit, ← hmainK_eq]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hex_le htail_nn).trans hbound_prod)
  have hδ_main : δ * mainK ≤ ε₀ / 4 :=
    (mul_le_mul_of_nonneg_left hmainK_le hδ_pos.le).trans hδ_eq.le
  have hδ_c : δ * c ^ r ≤ ε₀ / 4 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ_pos.le).trans hδ_eq.le
  have h1 := abs_lt.mp hsm
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma bm_prod_ex {c ratioK M_B_r φ_B_r K B_r boundM δ : ℝ} {h r : ℕ}
    (hc : 0 < c) (hrk_pos : 0 < ratioK) (hK_nn : 0 ≤ K) (hB_nn : 0 ≤ B_r)
    (hMB_nn : 0 ≤ M_B_r) (hφB_pos : 0 < φ_B_r)
    (hh_le : (h : ℝ) ≤ c * ratioK)
    (hratioB_le : M_B_r / φ_B_r ≤ boundM)
    (htail_up : boundM ^ r * (Real.exp (K / B_r) - 1) < δ) :
    ((1 / ratioK) ^ r * (M_B_r / φ_B_r) ^ r) * ((h : ℝ) ^ r * (Real.exp (K / B_r) - 1)) ≤
      δ * c ^ r := by
  have hh_div_nn : 0 ≤ (h : ℝ) / ratioK := div_nonneg (Nat.cast_nonneg _) hrk_pos.le
  have hh_div_le : (h : ℝ) / ratioK ≤ c := (div_le_iff₀ hrk_pos).mpr hh_le
  have h1 : (1 / ratioK) ^ r * (h : ℝ) ^ r = ((h : ℝ) / ratioK) ^ r := by
    rw [← mul_pow]; congr 1; ring
  have h2 : ((h : ℝ) / ratioK) ^ r ≤ c ^ r := pow_le_pow_left₀ hh_div_nn hh_div_le r
  have hexp_nn : 0 ≤ Real.exp (K / B_r) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (div_nonneg hK_nn hB_nn))
  have hratB_nn : 0 ≤ M_B_r / φ_B_r := div_nonneg hMB_nn hφB_pos.le
  have h3 : (M_B_r / φ_B_r) ^ r * (Real.exp (K / B_r) - 1) ≤ δ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hratB_nn hratioB_le r) hexp_nn).trans htail_up.le
  have hrhs_nn : 0 ≤ (M_B_r / φ_B_r) ^ r * (Real.exp (K / B_r) - 1) :=
    mul_nonneg (pow_nonneg hratB_nn r) hexp_nn
  calc (1 / ratioK) ^ r * (M_B_r / φ_B_r) ^ r * ((h : ℝ) ^ r * (Real.exp (K / B_r) - 1))
      = ((1 / ratioK) ^ r * (h : ℝ) ^ r) *
          ((M_B_r / φ_B_r) ^ r * (Real.exp (K / B_r) - 1)) := by ring
    _ ≤ c ^ r * δ := mul_le_mul (h1 ▸ h2) h3 hrhs_nn (pow_nonneg hc.le r)
    _ = δ * c ^ r := mul_comm _ _

private lemma tendsto_binomMoment {c : ℝ} (hc : 0 < c) (r : ℕ) :
    Tendsto (fun k : ℕ => binomMoment r k ⌊c * ((N k : ℝ) / ((N k).totient : ℝ))⌋₊)
      atTop (𝓝 (c ^ r / (r.factorial : ℝ))) := by
  let ratio (k : ℕ) : ℝ := (N k : ℝ) / ((N k).totient : ℝ)
  let h_seq (k : ℕ) : ℕ := ⌊c * ratio k⌋₊
  have hratio_top : Tendsto ratio atTop atTop := ratio_N_tendsto_atTop
  have hratio_pos : ∀ k : ℕ, 0 < ratio k := fun k =>
    div_pos (by exact_mod_cast primorial_pos _) (by exact_mod_cast totient_N_pos k)
  have hh_top : Tendsto h_seq atTop atTop := by
    refine tendsto_atTop.mpr fun m => ?_
    filter_upwards [hratio_top.eventually_ge_atTop ((m : ℝ) / c)] with k hk
    have : (m : ℝ) ≤ c * ratio k := by rwa [div_le_iff₀ hc, mul_comm] at hk
    exact Nat.le_floor this
  have hhr_lim : Tendsto (fun k : ℕ => (h_seq k : ℝ) / ratio k) atTop (𝓝 c) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun k => c - 1 / ratio k) (h := fun _ => c)
      (by simpa [one_div] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hratio_top))
      tendsto_const_nhds ?_ ?_
    · exact Eventually.of_forall fun k => by
        have h1 : c * ratio k - 1 ≤ (h_seq k : ℝ) := by
          linarith [Nat.lt_floor_add_one (c * ratio k)]
        rw [show c - 1 / ratio k = (c * ratio k - 1) / ratio k by field_simp [(hratio_pos k).ne']]
        exact div_le_div_of_nonneg_right h1 (hratio_pos k).le
    · exact Eventually.of_forall fun k =>
        (div_le_iff₀ (hratio_pos k)).mpr (Nat.floor_le (mul_nonneg hc.le (hratio_pos k).le))
  cases r with
  | zero =>
    have heq : ∀ k, binomMoment 0 k (h_seq k) = 1 := fun k => by
      unfold binomMoment wPrimes numRes
      simp only [Finset.powersetCard_zero, Finset.sum_singleton]
      refine Finset.prod_eq_one fun p hp => ?_
      have hp1 : 1 ≤ p := (Finset.mem_filter.mp hp).2.one_lt.le
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      change ((p - 1 : ℕ) : ℝ) / ((p : ℝ) - 1) = 1
      rw [Nat.cast_sub hp1, Nat.cast_one, div_self (by linarith)]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact tendsto_const_nhds.congr fun k => (heq k).symm
  | succ r' =>
    let r := r' + 1
    have hr1 : 1 ≤ r := by omega
    let L := (r + 1).choose 2
    let C₁ : ℝ := (r : ℝ) * (2 : ℝ) ^ (r + 1)
    let K : ℝ := (L : ℝ) * (2 : ℝ) ^ L * C₁
    have hL_pos : 0 < L := Nat.choose_pos (by omega)
    have hC₁_nn : 0 ≤ C₁ := by positivity
    have hK_nn : 0 ≤ K := by positivity
    -- Show ∀ ε > 0, ∀ᶠ k, |binomMoment r k (h_seq k) - c^r / r!| < ε
    rw [Metric.tendsto_atTop]
    intro ε hε
    let ε₀ : ℝ := min ε 4
    have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
    have hε₀_le : ε₀ ≤ ε := min_le_left _ _
    have hε₀_4 : ε₀ ≤ 4 := min_le_right _ _
    -- Pick J ≥ 1 so large that B = 2^(J+1) makes both lower and upper tail errors tiny
    have htail_lim : Tendsto (fun J : ℕ =>
        (2 * Real.exp 8 * (J : ℝ) ^ 8) ^ r * (Real.exp (K / (2 ^ (J + 1) : ℝ)) - 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun J : ℕ => ((J : ℝ) ^ (8 * r)) / (2 : ℝ) ^ J) atTop (𝓝 0) :=
        tendsto_pow_const_div_const_pow_of_one_lt (8 * r) (by norm_num : (1 : ℝ) < 2)
      have hbd : ∀ᶠ J : ℕ in atTop,
          (2 * Real.exp 8 * (J : ℝ) ^ 8) ^ r * (Real.exp (K / (2 ^ (J + 1) : ℝ)) - 1) ≤
          ((2 * Real.exp 8) ^ r * K) * (((J : ℝ) ^ (8 * r)) / (2 : ℝ) ^ J) := by
        have hpow_top : Tendsto (fun J : ℕ => (2 : ℝ) ^ (J + 1)) atTop atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp (tendsto_add_atTop_nat 1)
        filter_upwards [hpow_top.eventually_ge_atTop K] with J hJ
        have hu0 : 0 ≤ K / (2 ^ (J + 1) : ℝ) := by positivity
        have hu1 : K / (2 ^ (J + 1) : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hJ
        have hexp_le : Real.exp (K / (2 ^ (J + 1) : ℝ)) - 1 ≤ 2 * (K / (2 ^ (J + 1) : ℝ)) := by
          have := Real.exp_bound (by rwa [abs_of_nonneg hu0]) (n := 2) (by norm_num)
          have habs := abs_sub_le_iff.mp this
          have hsq : (K / (2 ^ (J + 1) : ℝ)) ^ 2 ≤ K / (2 ^ (J + 1) : ℝ) := by nlinarith
          have hsum : ∑ m ∈ Finset.range 2, (K / (2 ^ (J + 1) : ℝ)) ^ m / (m.factorial : ℝ) =
              1 + K / (2 ^ (J + 1) : ℝ) := by simp [Finset.sum_range_succ]
          rw [hsum] at habs
          have herr : |(K / (2 ^ (J + 1) : ℝ))| ^ 2 * ((2 : ℕ).succ / ((2 : ℕ).factorial * (2 : ℕ))) =
              (3 / 4 : ℝ) * (K / (2 ^ (J + 1) : ℝ)) ^ 2 := by
            rw [abs_of_nonneg hu0]; push_cast [Nat.factorial]; ring
          rw [herr] at habs; linarith
        have heq_rhs : 2 * (K / (2 ^ (J + 1) : ℝ)) = K / (2 : ℝ) ^ J := by rw [pow_succ]; ring
        rw [mul_pow, ← pow_mul]
        calc (2 * Real.exp 8) ^ r * (J : ℝ) ^ (8 * r) * (Real.exp (K / (2 ^ (J + 1) : ℝ)) - 1)
            ≤ (2 * Real.exp 8) ^ r * (J : ℝ) ^ (8 * r) * (K / (2 : ℝ) ^ J) :=
              mul_le_mul_of_nonneg_left (hexp_le.trans_eq heq_rhs) (by positivity)
          _ = (2 * Real.exp 8) ^ r * K * ((J : ℝ) ^ (8 * r) / (2 : ℝ) ^ J) := by ring
      exact squeeze_zero' (Eventually.of_forall fun J =>
        mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp (by positivity)))) hbd
        (by simpa using h1.const_mul ((2 * Real.exp 8) ^ r * K))
    have hlow_lim : Tendsto (fun J : ℕ => 2 * (L : ℝ) / (2 ^ (J + 1) : ℝ)) atTop (𝓝 0) := by
      have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      have h2 := h1.comp (tendsto_add_atTop_nat 1)
      simpa [one_div, div_eq_mul_inv] using h2.const_mul (2 * (L : ℝ))
    have hcr_pos : 0 < c ^ r / (r.factorial : ℝ) := by positivity
    let δ : ℝ := ε₀ / (4 * (c ^ r + 1))
    have hδ_pos : 0 < δ := by positivity
    have hJ_ev : ∀ᶠ J : ℕ in atTop,
        1 ≤ J ∧ 2 * r + 2 ≤ 2 ^ (J + 1) ∧ C₁ ≤ (2 ^ (J + 1) : ℝ) ∧
        (2 * Real.exp 8 * (J : ℝ) ^ 8) ^ r * (Real.exp (K / (2 ^ (J + 1) : ℝ)) - 1) < δ ∧
        2 * (L : ℝ) / (2 ^ (J + 1) : ℝ) < δ := by
      have hp_top : Tendsto (fun J : ℕ => (2 : ℝ) ^ (J + 1)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp (tendsto_add_atTop_nat 1)
      filter_upwards [eventually_ge_atTop 1,
        hp_top.eventually_ge_atTop ((2 * r + 2 : ℕ) : ℝ),
        hp_top.eventually_ge_atTop C₁,
        htail_lim.eventually (gt_mem_nhds hδ_pos),
        hlow_lim.eventually (gt_mem_nhds hδ_pos)] with J h1 h2 h3 h4 h5
      exact ⟨h1, by exact_mod_cast h2, h3, h4, h5⟩
    obtain ⟨J, hJ1, hB_ge_r, hB_ge_C1, htail_up, htail_lo⟩ := hJ_ev.exists
    let B := 2 ^ (J + 1)
    have hB1 : 1 ≤ B := Nat.one_le_pow (J + 1) 2 (by norm_num)
    let P_B := (Finset.range (B + 1)).filter Nat.Prime
    have hPB_pr : ∀ p ∈ P_B, p.Prime := fun _ hp => (Finset.mem_filter.mp hp).2
    let M_B := ∏ p ∈ P_B, p
    let φ_B := ∏ p ∈ P_B, ((p : ℝ) - 1)
    have hMB_pos : (0 : ℝ) < (M_B : ℝ) := by exact_mod_cast Finset.prod_pos fun p hp => (hPB_pr p hp).pos
    have hφB_pos : 0 < φ_B := Finset.prod_pos fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPB_pr p hp).two_le
      linarith
    have hratioB_le : (M_B : ℝ) / φ_B ≤ 2 * Real.exp 8 * (J : ℝ) ^ 8 := by
      have heq : (M_B : ℝ) / φ_B = ∏ p ∈ P_B, (p : ℝ) / ((p : ℝ) - 1) := by
        dsimp only [M_B, φ_B]; rw [Nat.cast_prod, ← Finset.prod_div_distrib]
      rw [heq]; exact prod_prime_ratio_le_pow hJ1
    -- Small primes factor limit: (sum_S w_B / h^r) * (h / ratio)^r * (M_B / φ_B)^r → c^r / r!
    have hsmall_k : Tendsto (fun k : ℕ =>
        ((∑ S ∈ (Finset.Icc 1 (h_seq k)).powersetCard r, wPrimes P_B (insert 0 S)) / (h_seq k : ℝ) ^ r) *
        ((h_seq k : ℝ) / ratio k) ^ r * ((M_B : ℝ) / φ_B) ^ r) atTop (𝓝 (c ^ r / (r.factorial : ℝ))) := by
      have hs := (((small_primes_sum_tendsto hPB_pr r).comp hh_top).mul (hhr_lim.pow r)).mul_const (((M_B : ℝ) / φ_B) ^ r)
      have hlim_eq : (φ_B / (M_B : ℝ)) ^ r / (r.factorial : ℝ) * c ^ r * ((M_B : ℝ) / φ_B) ^ r =
          c ^ r / (r.factorial : ℝ) := by
        have h1 : (φ_B / (M_B : ℝ)) * ((M_B : ℝ) / φ_B) = 1 := by field_simp [hMB_pos.ne', hφB_pos.ne']
        calc (φ_B / (M_B : ℝ)) ^ r / (r.factorial : ℝ) * c ^ r * ((M_B : ℝ) / φ_B) ^ r
            = ((φ_B / (M_B : ℝ)) * ((M_B : ℝ) / φ_B)) ^ r * (c ^ r / (r.factorial : ℝ)) := by
              rw [mul_pow]; ring
          _ = c ^ r / (r.factorial : ℝ) := by rw [h1, one_pow, one_mul]
      rw [hlim_eq] at hs; exact hs
    -- Combine small primes + tail bounds for k with p_k ≥ B and h_k ≥ 1
    have hpk_ev : ∀ᶠ k : ℕ in atTop, B ≤ Nat.nth Nat.Prime k :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop.eventually_ge_atTop B
    have hhk_ev : ∀ᶠ k : ℕ in atTop, 1 ≤ h_seq k := hh_top.eventually_ge_atTop 1
    have hsm_ev : ∀ᶠ k : ℕ in atTop,
        |((∑ S ∈ (Finset.Icc 1 (h_seq k)).powersetCard r, wPrimes P_B (insert 0 S)) / (h_seq k : ℝ) ^ r) *
          ((h_seq k : ℝ) / ratio k) ^ r * ((M_B : ℝ) / φ_B) ^ r - c ^ r / (r.factorial : ℝ)| < ε₀ / 4 := by
      filter_upwards [hsmall_k.eventually (Metric.ball_mem_nhds (c ^ r / (r.factorial : ℝ)) (show 0 < ε₀ / 4 by linarith))] with k hk
      simpa [Metric.mem_ball, Real.dist_eq] using hk
    refine Filter.eventually_atTop.mp ?_
    filter_upwards [hpk_ev, hhk_ev, hsm_ev] with k hpk_geB hhk1 hsm_ball
    let S_k := (Finset.range (Nat.nth Nat.Prime k + 1)).filter Nat.Prime
    let Q_k := (Finset.Ioc B (Nat.nth Nat.Prime k)).filter Nat.Prime
    have hPB_sub : P_B ⊆ S_k := fun p hp => by
      have ⟨h1, h2⟩ := Finset.mem_filter.mp hp
      have hpB : p < B + 1 := Finset.mem_range.mp h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h2⟩
    have hSk_part : S_k = P_B ∪ Q_k := by
      ext p; simp only [S_k, P_B, Q_k, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩; by_cases hpB : p ≤ B
        · exact Or.inl ⟨by omega, h2⟩
        · exact Or.inr ⟨⟨by omega, by omega⟩, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨⟨_, h1⟩, h2⟩) <;> exact ⟨by omega, h2⟩
    have hSk_disj : Disjoint P_B Q_k := Finset.disjoint_left.mpr fun p h1 h2 => by
      have hp1 : p < B + 1 := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
      have hp2 : B < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
      omega
    let tailProd := ∏ p ∈ Q_k, (1 - 1 / (p : ℝ)) ^ r
    have htail_eq : tailProd = (1 / ratio k) ^ r * ((M_B : ℝ) / φ_B) ^ r := by
      have h1 : ∏ p ∈ S_k, (1 - 1 / (p : ℝ)) = 1 / ratio k := by
        dsimp only [ratio]; unfold N
        rw [primorial_totient_eq, primorial, one_div_div, Nat.cast_prod, Nat.cast_prod,
          ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpr := (Finset.mem_filter.mp hp).2
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        rw [Nat.cast_sub hpr.one_lt.le, Nat.cast_one]; field_simp [hp_pos.ne']
      have h2 : ∏ p ∈ P_B, (1 - 1 / (p : ℝ)) = φ_B / (M_B : ℝ) := by
        dsimp only [φ_B, M_B]; rw [Nat.cast_prod, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hPB_pr p hp).pos
        field_simp [hp_pos.ne']
      have hsplit : ∏ p ∈ S_k, (1 - 1 / (p : ℝ)) = (φ_B / (M_B : ℝ)) * ∏ p ∈ Q_k, (1 - 1 / (p : ℝ)) := by
        rw [hSk_part, Finset.prod_union hSk_disj, h2]
      have hq : ∏ p ∈ Q_k, (1 - 1 / (p : ℝ)) = (1 / ratio k) * ((M_B : ℝ) / φ_B) := by
        rw [h1] at hsplit; field_simp [hMB_pos.ne', hφB_pos.ne'] at hsplit ⊢; linarith
      dsimp only [tailProd]; rw [Finset.prod_pow, hq, mul_pow]
    have htail_nn : 0 ≤ tailProd := Finset.prod_nonneg fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have h1p : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      exact pow_nonneg (by linarith) r
    -- Rewrite wPrimes S_k (insert 0 S) = wPrimes P_B (insert 0 S) * tailProd * R(S)
    let R_fac (S : Finset ℕ) : ℝ :=
      ∏ p ∈ Q_k, (((p - numRes p (insert 0 S) : ℕ) : ℝ) / ((p : ℝ) - 1)) / (1 - 1 / (p : ℝ)) ^ r
    have hw_split : ∀ S : Finset ℕ,
        wPrimes S_k (insert 0 S) = wPrimes P_B (insert 0 S) * tailProd * R_fac S := fun S => by
      unfold wPrimes; rw [hSk_part, Finset.prod_union hSk_disj, mul_assoc]
      congr 1; dsimp only [tailProd, R_fac]; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
      have h1p : 1 / (p : ℝ) < 1 := by rw [div_lt_one hp_pos]; linarith
      have hpos : 0 < (1 - 1 / (p : ℝ)) ^ r := pow_pos (by linarith) r
      field_simp [hpos.ne', hp1_ne]
    let mainK : ℝ :=
      ((∑ S ∈ (Finset.Icc 1 (h_seq k)).powersetCard r, wPrimes P_B (insert 0 S)) / (h_seq k : ℝ) ^ r) *
      ((h_seq k : ℝ) / ratio k) ^ r * ((M_B : ℝ) / φ_B) ^ r
    have hmainK_eq : mainK =
        (∑ S ∈ (Finset.Icc 1 (h_seq k)).powersetCard r, wPrimes P_B (insert 0 S)) * tailProd := by
      dsimp only [mainK, ratio]; rw [htail_eq]; dsimp only [ratio]
      have hh_pos : (0 : ℝ) < (h_seq k : ℝ) := by exact_mod_cast hhk1
      have hNk_pos : (0 : ℝ) < (N k : ℝ) := by exact_mod_cast primorial_pos _
      have hφk_pos : (0 : ℝ) < ((N k).totient : ℝ) := by exact_mod_cast totient_N_pos k
      rw [div_pow, div_pow, one_div, inv_pow, div_pow, div_pow]
      field_simp [hh_pos.ne', hNk_pos.ne', hφk_pos.ne', hMB_pos.ne', hφB_pos.ne']
    have hmainK_le : mainK ≤ c ^ r + 1 := by
      have hcr_le : c ^ r / (r.factorial : ℝ) ≤ c ^ r :=
        div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos r)
      linarith [(abs_lt.mp hsm_ball).2]
    -- Lower bound on R_fac S: R_fac S ≥ 1 - δ
    have hR_lo : ∀ S ∈ (Finset.Icc 1 (h_seq k)).powersetCard r, 1 - δ ≤ R_fac S := fun S hS => by
      have hTcard : (insert 0 S).card ≤ r + 1 :=
        (Finset.card_insert_le _ _).trans (by rw [(Finset.mem_powersetCard.mp hS).2])
      have hfac_lo : ∀ p ∈ Q_k,
          1 - 2 * (L : ℝ) / (p : ℝ) ^ 2 ≤
          (((p - numRes p (insert 0 S) : ℕ) : ℝ) / ((p : ℝ) - 1)) / (1 - 1 / (p : ℝ)) ^ r := fun p hp => by
        have hp_gt : B < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        have hp_ge : 2 * r + 2 ≤ p := by omega
        have hp_r : (2 * r + 2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have hν_le : numRes p (insert 0 S) ≤ r + 1 := (numRes_le_card p _).trans hTcard
        have hν_le_p : numRes p (insert 0 S) ≤ p := by omega
        have hrew := fac_rew (p := p) (ν := numRes p (insert 0 S)) (r := r) (by omega) hν_le_p
        rw [hrew]
        have hnum_ge : 1 - ((r + 1 : ℕ) : ℝ) / (p : ℝ) ≤ 1 - (numRes p (insert 0 S) : ℝ) / (p : ℝ) :=
          sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast hν_le) hp_pos.le) 1
        have hden_le : (1 - 1 / (p : ℝ)) ^ (r + 1) ≤
            1 - ((r + 1 : ℕ) : ℝ) / (p : ℝ) + (L : ℝ) / (p : ℝ) ^ 2 := by
          have := bernoulli_upper (m := r + 1) (t := 1 / (p : ℝ)) (by positivity)
            (by rw [div_le_one hp_pos]; linarith)
          simpa [L, mul_one_div, one_div, inv_pow, div_eq_mul_inv] using this
        have hnum_pos : (1 / 2 : ℝ) ≤ 1 - ((r + 1 : ℕ) : ℝ) / (p : ℝ) := by
          have : ((r + 1 : ℕ) : ℝ) / (p : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hp_pos (by norm_num)]; push_cast; linarith
          linarith
        have hden_pos : 0 < (1 - 1 / (p : ℝ)) ^ (r + 1) := by
          have h1p : 1 / (p : ℝ) < 1 := by rw [div_lt_one hp_pos]; linarith
          exact pow_pos (by linarith) _
        have hup_pos : 0 < 1 - ((r + 1 : ℕ) : ℝ) / (p : ℝ) + (L : ℝ) / (p : ℝ) ^ 2 := by
          have : 0 ≤ (L : ℝ) / (p : ℝ) ^ 2 := by positivity
          linarith
        calc 1 - 2 * (L : ℝ) / (p : ℝ) ^ 2
            ≤ (1 - ((r + 1 : ℕ) : ℝ) / (p : ℝ)) /
                (1 - ((r + 1 : ℕ) : ℝ) / (p : ℝ) + (L : ℝ) / (p : ℝ) ^ 2) := by
              rw [le_div_iff₀ hup_pos]
              have h1 : 0 ≤ (L : ℝ) / (p : ℝ) ^ 2 := by positivity
              have h2 : (2 * (L : ℝ) / (p : ℝ) ^ 2) * (1 - ((r + 1 : ℕ) : ℝ) / (p : ℝ) + (L : ℝ) / (p : ℝ) ^ 2) ≥
                  (L : ℝ) / (p : ℝ) ^ 2 := by
                have : 1 / 2 ≤ 1 - ((r + 1 : ℕ) : ℝ) / (p : ℝ) + (L : ℝ) / (p : ℝ) ^ 2 := by linarith
                have : 2 * (L : ℝ) / (p : ℝ) ^ 2 = 2 * ((L : ℝ) / (p : ℝ) ^ 2) := by ring
                nlinarith
              linarith
          _ ≤ (1 - (numRes p (insert 0 S) : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ (r + 1) :=
              div_le_div₀ (by linarith) hnum_ge hden_pos hden_le
      have hδ_le_1 : δ ≤ 1 := by
        dsimp only [δ]
        have hden : 4 ≤ 4 * (c ^ r + 1) := by linarith [pow_nonneg hc.le r]
        rw [div_le_one (by linarith)]; linarith
      have hprod_ge : 1 - ∑ p ∈ Q_k, 2 * (L : ℝ) / (p : ℝ) ^ 2 ≤ R_fac S :=
        (prod_one_sub_ge_one_sub_sum Q_k (fun p => 2 * (L : ℝ) / (p : ℝ) ^ 2)
          (fun _ _ => by positivity) fun p hp => by
            have hp_gt : B < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
            have : (2 * (L : ℝ) / (p : ℝ) ^ 2) ≤ 2 * (L : ℝ) / (B : ℝ) := by
              apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hB1)
              have hpr : (B : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_gt.le
              have hB1r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
              nlinarith
            have htail_B : 2 * (L : ℝ) / (B : ℝ) < δ := by simpa [B] using htail_lo
            linarith)
        |>.trans (rprod_le_prod (fun p hp => by
            have hp_gt : B < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
            have h1 : 2 * (L : ℝ) / (p : ℝ) ^ 2 ≤ 2 * (L : ℝ) / (B : ℝ) := by
              apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hB1)
              have hpr : (B : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_gt.le
              have hB1r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
              nlinarith
            have htail_B : 2 * (L : ℝ) / (B : ℝ) < δ := by simpa [B] using htail_lo
            linarith) hfac_lo)
      have hsum_le : ∑ p ∈ Q_k, 2 * (L : ℝ) / (p : ℝ) ^ 2 ≤ 2 * (L : ℝ) / (B : ℝ) := by
        have h2L_nn : (0 : ℝ) ≤ 2 * (L : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg L)
        rw [show ∑ p ∈ Q_k, 2 * (L : ℝ) / (p : ℝ) ^ 2 =
            2 * (L : ℝ) * ∑ p ∈ Q_k, (1 : ℝ) / (p : ℝ) ^ 2 by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
        calc 2 * (L : ℝ) * ∑ p ∈ Q_k, (1 : ℝ) / (p : ℝ) ^ 2
            ≤ 2 * (L : ℝ) * (1 / (B : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_inv_primes_Ioc_le (M := Nat.nth Nat.Prime k) hB1) h2L_nn
          _ = 2 * (L : ℝ) / (B : ℝ) := by ring
      have htail_B : 2 * (L : ℝ) / (B : ℝ) < δ := by
        change 2 * (L : ℝ) / ((2 ^ (J + 1) : ℕ) : ℝ) < δ
        rw [Nat.cast_pow, Nat.cast_ofNat]; exact htail_lo
      linarith
    -- Upper bound on R_fac S: R_fac S ≤ ∏_{p ∈ Q_k ∩ (B, h_k], ν_p < r+1} (1 + C₁ / p)
    let Q_h := (Finset.Ioc B (h_seq k)).filter Nat.Prime
    have hR_hi : ∀ S ∈ (Finset.Icc 1 (h_seq k)).powersetCard r,
        R_fac S ≤ ∏ p ∈ Q_h.filter (fun p => numRes p (insert 0 S) < r + 1), (1 + C₁ / (p : ℝ)) := by
      intro S hS
      have hSsub := (Finset.mem_powersetCard.mp hS).1
      have hScard := (Finset.mem_powersetCard.mp hS).2
      have h0not : 0 ∉ S := fun h0 => by have := (Finset.mem_Icc.mp (hSsub h0)).1; omega
      have hTcard : (insert 0 S).card = r + 1 := by rw [Finset.card_insert_of_notMem h0not, hScard]
      have hfac_hi : ∀ p ∈ Q_k,
          (((p - numRes p (insert 0 S) : ℕ) : ℝ) / ((p : ℝ) - 1)) / (1 - 1 / (p : ℝ)) ^ r ≤
          if p ∈ Q_h ∧ numRes p (insert 0 S) < r + 1 then 1 + C₁ / (p : ℝ) else 1 := by
        intro p hp
        have hp_gt : B < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        have hp_pr := (Finset.mem_filter.mp hp).2
        have hp_ge : 2 * r + 2 ≤ p := le_trans hB_ge_r hp_gt.le
        have hp_r : (2 * r + 2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have hν_pos : 1 ≤ numRes p (insert 0 S) := numRes_pos (Finset.insert_nonempty _ _)
        have hν_le_p : numRes p (insert 0 S) ≤ p := by
          have : NeZero p := ⟨hp_pr.ne_zero⟩; exact numRes_le_p _
        have hrew := fac_rew (p := p) (ν := numRes p (insert 0 S)) (r := r) hp_pr.two_le hν_le_p
        rw [hrew]
        by_cases hbad : numRes p (insert 0 S) < r + 1
        · have hp_le_h : p ≤ h_seq k := by
            by_contra hgt; push Not at hgt
            have hinj_p : Set.InjOn (fun t : ℕ => (t : ZMod p)) ((insert 0 S : Finset ℕ) : Set ℕ) := by
              intro a ha b hb heq
              have ha_le : a ≤ h_seq k := by
                rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | hs
                · exact Nat.zero_le _
                · exact (Finset.mem_Icc.mp (hSsub hs)).2
              have hb_le : b ≤ h_seq k := by
                rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hs
                · exact Nat.zero_le _
                · exact (Finset.mem_Icc.mp (hSsub hs)).2
              have ha_lt_p : a < p := Nat.lt_of_le_of_lt ha_le hgt
              have hb_lt_p : b < p := Nat.lt_of_le_of_lt hb_le hgt
              have hv := congrArg ZMod.val heq
              rwa [ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt_p, ZMod.val_natCast, Nat.mod_eq_of_lt hb_lt_p] at hv
            have : numRes p (insert 0 S) = r + 1 := by
              unfold numRes; rw [Finset.card_image_of_injOn hinj_p, hTcard]
            omega
          rw [ite_eq_left ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gt, hp_le_h⟩, hp_pr⟩, hbad⟩]
          exact fac_hi_bad hp_ge hν_pos
        · have hfull : numRes p (insert 0 S) = r + 1 :=
            le_antisymm ((numRes_le_card p _).trans hTcard.le) (by omega)
          rw [ite_eq_right (fun h => hbad h.2), hfull]
          exact fac_hi_good hp_ge
      calc R_fac S
          ≤ ∏ p ∈ Q_k, (if p ∈ Q_h ∧ numRes p (insert 0 S) < r + 1 then 1 + C₁ / (p : ℝ) else 1) := by
            dsimp only [R_fac]
            exact rprod_le_prod
              (fun p hp => fac_nonneg (Finset.mem_filter.mp hp).2.two_le) hfac_hi
        _ = ∏ p ∈ Q_k.filter (fun p => p ∈ Q_h ∧ numRes p (insert 0 S) < r + 1), (1 + C₁ / (p : ℝ)) := by
            rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        _ ≤ ∏ p ∈ Q_h.filter (fun p => numRes p (insert 0 S) < r + 1), (1 + C₁ / (p : ℝ)) :=
            rprod_le_prod_of_subset_of_one_le
              (fun p hp => by
                have ⟨_, h1, h2⟩ := Finset.mem_filter.mp hp
                exact Finset.mem_filter.mpr ⟨h1, h2⟩)
              (fun p _ => le_add_of_nonneg_right (div_nonneg hC₁_nn (Nat.cast_nonneg p)))
    have hbm_eq : binomMoment r k (h_seq k) =
        ∑ S ∈ (Finset.Icc 1 (h_seq k)).powersetCard r, wPrimes P_B (insert 0 S) * tailProd * R_fac S := by
      change ∑ S ∈ (Finset.Icc 1 (h_seq k)).powersetCard r, wPrimes S_k (insert 0 S) = _
      exact Finset.sum_congr rfl fun S _ => hw_split S
    have hB_cast : (B : ℝ) = (2 : ℝ) ^ (J + 1) := by
      change ((2 ^ (J + 1) : ℕ) : ℝ) = _
      rw [Nat.cast_pow, Nat.cast_ofNat]
    have hB_ge_C1' : C₁ ≤ (B : ℝ) := hB_cast ▸ hB_ge_C1
    have hprod_ex : tailProd * ((h_seq k : ℝ) ^ r * (Real.exp (K / (B : ℝ)) - 1)) ≤ δ * c ^ r := by
      rw [htail_eq, hB_cast]
      exact bm_prod_ex hc (hratio_pos k) hK_nn (by positivity) hMB_pos.le hφB_pos
        (Nat.floor_le (mul_nonneg hc.le (hratio_pos k).le)) hratioB_le htail_up
    have hδ_eq : δ * (c ^ r + 1) = ε₀ / 4 := by
      dsimp only [δ]
      have hden : c ^ r + 1 ≠ 0 := ne_of_gt (add_pos (pow_pos hc r) one_pos)
      field_simp [hden]
    exact bm_combine_bounds (r := r)
      (I := (Finset.Icc 1 (h_seq k)).powersetCard r)
      (w := fun S => wPrimes P_B (insert 0 S)) (R := R_fac)
      (U := fun S => ∏ p ∈ Q_h.filter (fun p => numRes p (insert 0 S) < r + 1), (1 + C₁ / (p : ℝ)))
      (expTail := (h_seq k : ℝ) ^ r * (Real.exp (K / (B : ℝ)) - 1))
      hδ_pos hε₀_pos hε₀_le htail_nn
      (fun _ _ => wPrimes_nonneg _ _)
      (fun S _ => wPrimes_le_one hPB_pr (Finset.insert_nonempty 0 S))
      hR_lo hR_hi
      (fun _ _ => rone_le_prod fun p _ => le_add_of_nonneg_right (div_nonneg hC₁_nn (Nat.cast_nonneg p)))
      hmainK_eq hmainK_le hbm_eq
      (sum_tail_excess_le (h := h_seq k) hB1 hr1 hC₁_nn hB_ge_C1')
      hprod_ex hδ_eq hsm_ball

/-! ### Section 5: Gap-Count Reduction & Main Theorems -/

private lemma countGaps_eq_nat (n : ℕ) (c : ℝ) :
    countGaps n c =
      (gaps n).countP (fun g : ℕ => decide ((g : ℝ) ≤ c * (n : ℝ) / (n.totient : ℝ))) := by
  unfold countGaps
  have hmap : ∀ l : List ℕ,
      (do let a ← l; pure (a : ℝ)) = l.map (Nat.cast : ℕ → ℝ) := fun l => by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      show ((x : ℝ) :: (do let a ← xs; pure (a : ℝ))) = (x : ℝ) :: xs.map (Nat.cast : ℕ → ℝ)
      rw [ih]
  rw [hmap (gaps n), List.countP_map]
  rfl

/-- Exact relation between `1 - proportion k c` and `#{a < N_k, coprime : X(a, h_k) = 0} / φ(N_k)`. -/
private lemma abs_one_sub_proportion_sub_zero_count_le {k : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hh1 : 1 ≤ ⌊c * ((N k : ℝ) / ((N k).totient : ℝ))⌋₊) :
    let n := N k
    let h := ⌊c * ((n : ℝ) / (n.totient : ℝ))⌋₊
    let U := (Finset.range n).filter n.Coprime
    let G0 := (U.filter fun a => ((Finset.Icc 1 h).filter fun t => n.Coprime (a + t)).card = 0).card
    |(1 - proportion k c) - (G0 : ℝ) / (n.totient : ℝ)| ≤ ((h + 1 : ℕ) : ℝ) / (n.totient : ℝ) := by
  intro n h U G0
  have hn_pos : 0 < n := primorial_pos _
  have hn_ge2 : 2 ≤ n := by
    have hle2 : Nat.nth Nat.Prime 0 ≤ Nat.nth Nat.Prime k :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.zero_le k)
    rw [Nat.nth_prime_zero_eq_two] at hle2
    have h2dvd : 2 ∣ n := Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩)
    exact Nat.le_of_dvd hn_pos h2dvd
  have hφ_pos : 0 < n.totient := totient_N_pos k
  have hφ_pos_r : (0 : ℝ) < (n.totient : ℝ) := by exact_mod_cast hφ_pos
  let lst := coprimeList n
  have hlen : lst.length = n.totient := coprimeList_length n
  have hpw : lst.Pairwise (· < ·) := U.sortedLT_sort.pairwise
  have hmem_lst : ∀ a, a ∈ lst ↔ a ∈ U := fun a => Finset.mem_sort (· ≤ ·)
  have hgap_len : (gaps n).length = n.totient - 1 := by
    unfold gaps; rw [List.length_zipWith, List.length_tail, hlen]; omega
  -- Gap condition: (g : ℝ) ≤ c * n / φ(n) ↔ g ≤ h
  have hcond : ∀ g : ℕ, (g : ℝ) ≤ c * (n : ℝ) / (n.totient : ℝ) ↔ g ≤ h := fun g =>
    (by simp only [mul_div_assoc] : (g : ℝ) ≤ c * (n : ℝ) / (n.totient : ℝ) ↔ (g : ℝ) ≤ c * ((n : ℝ) / (n.totient : ℝ))).trans
      (Nat.le_floor_iff (show (0 : ℝ) ≤ c * ((n : ℝ) / (n.totient : ℝ)) by positivity)).symm
  let bigIdx := (Finset.range (n.totient - 1)).filter fun i => h < lst.getD (i + 1) 0 - lst.getD i 0
  have hbig_eq : bigIdx.card = (n.totient - 1) - countGaps n c := by
    have htot : (gaps n).length =
        countGaps n c + (gaps n).countP (fun (g : ℕ) => !decide ((g : ℝ) ≤ c * (n : ℝ) / (n.totient : ℝ))) := by
      rw [countGaps_eq_nat]
      have hlen_p : ∀ (l : List ℕ) (p : ℕ → Bool), l.length = l.countP p + l.countP (fun g => !p g) :=
        fun l p => by
          induction l with
          | nil => simp
          | cons x xs ih =>
            simp only [List.length_cons, List.countP_cons]
            cases p x <;> simp <;> omega
      exact hlen_p (gaps n) (fun (g : ℕ) => decide ((g : ℝ) ≤ c * (n : ℝ) / (n.totient : ℝ)))
    have hbig_cnt : bigIdx.card =
        (gaps n).countP (fun (g : ℕ) => !decide ((g : ℝ) ≤ c * (n : ℝ) / (n.totient : ℝ))) := by
      have hsub : ∀ l : List ℕ, l.countP (fun (g : ℕ) => !decide ((g : ℝ) ≤ c * (n : ℝ) / (n.totient : ℝ))) =
          ((Finset.range l.length).filter fun i => h < l.getD i 0).card := fun l => by
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.countP_cons, List.length_cons, ih]
          have hsplit : Finset.range (xs.length + 1) = insert 0 ((Finset.range xs.length).image Nat.succ) := by
            ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
            cases i with
            | zero => simp
            | succ i => simp
          rw [hsplit, Finset.filter_insert, Finset.filter_image]
          have hnot : 0 ∉ ((Finset.range xs.length).filter fun i => h < (x :: xs).getD i.succ 0).image Nat.succ := by
            simp
          have hcard_im : (((Finset.range xs.length).filter fun i => h < (x :: xs).getD i.succ 0).image Nat.succ).card =
              ((Finset.range xs.length).filter fun i => h < xs.getD i 0).card :=
            Finset.card_image_of_injective _ Nat.succ_injective
          by_cases hx : h < x
          · have hbx : (!decide ((x : ℝ) ≤ c * (n : ℝ) / (n.totient : ℝ))) = true := by
              rw [Bool.not_eq_true', decide_eq_false_iff_not, hcond x]; omega
            simp only [hbx, ↓reduceIte, show (x :: xs).getD 0 0 = x from rfl, hx,
              Finset.card_insert_of_notMem hnot, hcard_im]
          · have hbx : (!decide ((x : ℝ) ≤ c * (n : ℝ) / (n.totient : ℝ))) = false := by
              rw [Bool.not_eq_false', decide_eq_true_iff, hcond x]; omega
            simp only [hbx, Bool.false_eq_true, ↓reduceIte, show (x :: xs).getD 0 0 = x from rfl, hx, hcard_im]; omega
      rw [hsub (gaps n), hgap_len]
      have hcard_eq : bigIdx = (Finset.range (n.totient - 1)).filter fun i => h < (gaps n).getD i 0 := by
        ext i; simp only [bigIdx, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hi, hgt⟩
          have hgi : i < (gaps n).length := by omega
          have hi1 : i < lst.length := by omega
          have hg : (gaps n).getD i 0 = lst.getD (i + 1) 0 - lst.getD i 0 := by
            rw [getD_eq_get hgi, getD_eq_get (by omega : i + 1 < lst.length), getD_eq_get hi1]
            have hz : (lst.zipWith (fun a b : ℕ => b - a) lst.tail)[i]'hgi =
                lst.tail[i]'(by rw [List.length_tail]; omega) - lst[i]'hi1 :=
              List.getElem_zipWith ..
            exact hz.trans (by rw [List.getElem_tail])
          exact ⟨hi, hg.symm ▸ hgt⟩
        · rintro ⟨hi, hgt⟩
          have hgi : i < (gaps n).length := by omega
          have hi1 : i < lst.length := by omega
          have hg : (gaps n).getD i 0 = lst.getD (i + 1) 0 - lst.getD i 0 := by
            rw [getD_eq_get hgi, getD_eq_get (by omega : i + 1 < lst.length), getD_eq_get hi1]
            have hz : (lst.zipWith (fun a b : ℕ => b - a) lst.tail)[i]'hgi =
                lst.tail[i]'(by rw [List.length_tail]; omega) - lst[i]'hi1 :=
              List.getElem_zipWith ..
            exact hz.trans (by rw [List.getElem_tail])
          exact ⟨hi, hg ▸ hgt⟩
      exact congrArg Finset.card hcard_eq
    omega
  -- Map i ∈ bigIdx injectively to a = lst[i] ∈ G0_set
  let G0_set := U.filter fun a => ((Finset.Icc 1 h).filter fun t => n.Coprime (a + t)).card = 0
  have hbig_le_G0 : bigIdx.card ≤ G0 := by
    refine Finset.card_le_card_of_injOn (fun i => lst.getD i 0) ?_ ?_
    · intro i hi
      have ⟨hir, hgt⟩ := Finset.mem_filter.mp hi
      rw [Finset.mem_range] at hir
      have hi1 : i < lst.length := by omega
      have hi2 : i + 1 < lst.length := by omega
      have hmem : lst.getD i 0 ∈ U := (hmem_lst _).mp (by
        rw [getD_eq_get hi1]; exact List.getElem_mem hi1)
      refine Finset.mem_filter.mpr ⟨hmem, Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)⟩
      intro t ht hcop
      have ⟨ht1, hth⟩ := Finset.mem_Icc.mp ht
      have hlt_next : lst.getD i 0 + t < lst.getD (i + 1) 0 := by omega
      have hnext_lt_n : lst.getD (i + 1) 0 < n := Finset.mem_range.mp (Finset.mem_filter.mp
        ((hmem_lst _).mp (by rw [getD_eq_get hi2]; exact List.getElem_mem hi2))).1
      have hmem_at : lst.getD i 0 + t ∈ lst :=
        (hmem_lst _).mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcop⟩)
      obtain ⟨j, hj, hgetj⟩ := List.mem_iff_getElem.mp hmem_at
      have hgt_i : i < j := by
        by_contra hle; push Not at hle
        have : lst[j] ≤ lst[i] := by
          rcases eq_or_lt_of_le hle with rfl | hlt'
          · exact le_rfl
          · exact (List.pairwise_iff_getElem.mp hpw j i hj hi1 hlt').le
        rw [getD_eq_get hi1] at hlt_next hgetj
        omega
      have hlt_j : j < i + 1 := by
        by_contra hge; push Not at hge
        have : lst[i + 1] ≤ lst[j] := by
          rcases eq_or_lt_of_le hge with rfl | hlt'
          · exact le_rfl
          · exact (List.pairwise_iff_getElem.mp hpw (i + 1) j hi2 hj hlt').le
        rw [getD_eq_get hi2] at hlt_next; omega
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      dsimp only at heq
      have h1 : i₁ < lst.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1; omega
      have h2 : i₂ < lst.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1; omega
      rw [getD_eq_get h1, getD_eq_get h2] at heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd heq (List.pairwise_iff_getElem.mp hpw i₁ i₂ h1 h2 hlt).ne
      · exact absurd heq.symm (List.pairwise_iff_getElem.mp hpw i₂ i₁ h2 h1 hgt).ne
  -- Conversely, G0_set.filter (a < n - h) injects into bigIdx
  have hG0_le_big : G0 ≤ bigIdx.card + h := by
    have hsub : G0_set.filter (fun a => a < n - h) ⊆ bigIdx.image (fun i => lst.getD i 0) := by
      intro a ha
      have ⟨haG, hlt_nh⟩ := Finset.mem_filter.mp ha
      have ⟨haU, hX0⟩ := Finset.mem_filter.mp haG
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp ((hmem_lst a).mpr haU)
      have hn1_mem : n - 1 ∈ lst := (hmem_lst _).mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by
          have : Nat.Coprime n (n - 1) := by
            have := Nat.coprime_self_sub_right (by omega : 1 ≤ n)
            exact this.mpr (Nat.coprime_one_right n)
          exact this⟩)
      obtain ⟨j_last, hj_last, hget_last⟩ := List.mem_iff_getElem.mp hn1_mem
      have hi_lt : i < n.totient - 1 := by
        have h1h : 1 ≤ h := hh1
        have hge_1 : 1 ≤ n.totient := hφ_pos
        have ha_lt_n1 : a < n - 1 := by omega
        have hlt_a : lst[i] < lst[j_last] := by rw [hget, hget_last]; exact ha_lt_n1
        have hij : i < j_last := by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with rfl | h'
          · omega
          · exact absurd (List.pairwise_iff_getElem.mp hpw j_last i hj_last hi h') (by omega)
        omega
      refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, ?_⟩, ?_⟩
      · by_contra hle; push Not at hle
        have hi2 : i + 1 < lst.length := by omega
        have hgt_i : lst[i] < lst[i + 1] := List.pairwise_iff_getElem.mp hpw i (i + 1) hi hi2 (by omega)
        rw [getD_eq_get hi2, getD_eq_get hi] at hle
        let t := lst[i + 1] - lst[i]
        have ht_mem : t ∈ Finset.Icc 1 h := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hcop_t : n.Coprime (a + t) := by
          rw [← hget, show lst[i] + t = lst[i + 1] by omega]
          exact (Finset.mem_filter.mp ((hmem_lst _).mp (List.getElem_mem hi2))).2
        have hne0 : 0 < ((Finset.Icc 1 h).filter fun t => n.Coprime (a + t)).card :=
          Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht_mem, hcop_t⟩⟩
        omega
      · rw [getD_eq_get hi]; exact hget
    have hsplit := Finset.card_filter_add_card_filter_not (s := G0_set) (p := fun a => a < n - h)
    have hrem : (G0_set.filter fun a => ¬ a < n - h).card ≤ h := by
      have hsub2 : G0_set.filter (fun a => ¬ a < n - h) ⊆ Finset.Ico (n - h) n := fun a ha => by
        have ⟨h1, h2⟩ := Finset.mem_filter.mp ha
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
        exact Finset.mem_Ico.mpr ⟨by omega, hlt⟩
      exact (Finset.card_le_card hsub2).trans (by rw [Nat.card_Ico]; omega)
    have h1 : (G0_set.filter fun a => a < n - h).card ≤ bigIdx.card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    have hG0_eq : G0 = G0_set.card := rfl
    omega
  -- Translate integer difference |bigIdx.card - G0| ≤ h into final inequality
  have hcnt_le : countGaps n c ≤ n.totient - 1 := by
    rw [countGaps_eq_nat]
    exact List.countP_le_length.trans_eq hgap_len
  have hbig_r : (bigIdx.card : ℝ) = (n.totient : ℝ) - 1 - (countGaps n c : ℝ) := by
    have h1 : (bigIdx.card : ℝ) = ((n.totient - 1 : ℕ) : ℝ) - (countGaps n c : ℝ) := by
      rw [hbig_eq, Nat.cast_sub hcnt_le]
    rw [h1, Nat.cast_sub hφ_pos, Nat.cast_one]
  have hdiff : |(bigIdx.card : ℝ) - (G0 : ℝ)| ≤ (h : ℝ) := by
    rw [abs_le]; constructor
    · have : (G0 : ℝ) ≤ (bigIdx.card : ℝ) + (h : ℝ) := by exact_mod_cast hG0_le_big
      linarith
    · have : (bigIdx.card : ℝ) ≤ (G0 : ℝ) := by exact_mod_cast hbig_le_G0
      linarith
  have heq : (1 - proportion k c) - (G0 : ℝ) / (n.totient : ℝ) =
      ((bigIdx.card : ℝ) - (G0 : ℝ) + 1) / (n.totient : ℝ) := by
    have hcnt_r : (countGaps n c : ℝ) = (n.totient : ℝ) - 1 - (bigIdx.card : ℝ) := by
      linarith [hbig_r]
    have hN_eq : N k = n := rfl
    unfold proportion; rw [hN_eq, hcnt_r]
    field_simp [hφ_pos_r.ne']; ring
  rw [heq, abs_div, abs_of_pos hφ_pos_r]
  refine div_le_div_of_nonneg_right ?_ hφ_pos_r.le
  calc |(bigIdx.card : ℝ) - (G0 : ℝ) + 1|
      ≤ |(bigIdx.card : ℝ) - (G0 : ℝ)| + |1| := abs_add_le _ _
    _ ≤ (h : ℝ) + 1 := by norm_num; linarith
    _ = ((h + 1 : ℕ) : ℝ) := by push_cast; rfl

/--
Hooley [Ho65] proved that the limit in `erdos_235` is $1-e^{-c}$.
For each fixed $c\geq 0$,
$$f(c)=(1+o(1))(1-e^{-c})$$
as $k\to\infty$.
-/
theorem erdos_235.variants.hooley (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun k ↦ proportion k c) atTop (𝓝 (1 - Real.exp (-c))) := by
  by_cases hc0 : c = 0
  · subst hc0
    have hzero : ∀ k, proportion k 0 = 0 := fun k => by
      unfold proportion; rw [countGaps_eq_nat]
      have hcnt : (gaps (N k)).countP (fun (g : ℕ) => decide ((g : ℝ) ≤ 0 * (N k : ℝ) / ((N k).totient : ℝ))) = 0 := by
        rw [List.countP_eq_zero]
        intro g hg
        simp only [zero_mul, zero_div, decide_eq_true_eq, not_le]
        unfold gaps at hg
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
        have hi' : i < ((coprimeList (N k)).zipWith (fun a b : ℕ => b - a) (coprimeList (N k)).tail).length := hi
        have hlen : ((coprimeList (N k)).zipWith (fun a b : ℕ => b - a) (coprimeList (N k)).tail).length =
            min (coprimeList (N k)).length (coprimeList (N k)).tail.length :=
          List.length_zipWith ..
        have hi1 : i < (coprimeList (N k)).length :=
          Nat.lt_of_lt_of_le hi' (hlen ▸ Nat.min_le_left _ _)
        have hi2 : i + 1 < (coprimeList (N k)).length := by
          have hlt_t := Nat.lt_of_lt_of_le hi' (hlen ▸ Nat.min_le_right _ _)
          have htl : (coprimeList (N k)).tail.length = (coprimeList (N k)).length - 1 := List.length_tail ..
          omega
        rw [List.getElem_zipWith, List.getElem_tail]
        have hlt : (coprimeList (N k))[i] < (coprimeList (N k))[i + 1] :=
          List.pairwise_iff_getElem.mp
            (((Finset.range (N k)).filter (N k).Coprime).sortedLT_sort.pairwise) i (i + 1) hi1 hi2 (Nat.lt_succ_self i)
        exact_mod_cast Nat.sub_pos_of_lt hlt
      rw [hcnt]; simp
    simp_rw [hzero]; simp
  · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    let ratio (k : ℕ) : ℝ := (N k : ℝ) / ((N k).totient : ℝ)
    let h_seq (k : ℕ) : ℕ := ⌊c * ratio k⌋₊
    let U (k : ℕ) := (Finset.range (N k)).filter (N k).Coprime
    let G0_prob (k : ℕ) : ℝ :=
      (((U k).filter fun a => ((Finset.Icc 1 (h_seq k)).filter fun t => (N k).Coprime (a + t)).card = 0).card : ℝ) /
        ((N k).totient : ℝ)
    have hG0_tend : Tendsto G0_prob atTop (𝓝 (Real.exp (-c))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hhas : HasSum (fun r : ℕ => (-c) ^ r / (r.factorial : ℝ)) (Real.exp (-c)) := by
        simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-c)
      have hpart := hhas.tendsto_sum_nat
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hpart (ε / 2) (by linarith)
      have hK_even := hK (2 * K + 1) (by omega)
      have hK_odd := hK (2 * K + 2) (by omega)
      rw [Real.dist_eq] at hK_even hK_odd
      have hmom : ∀ᶠ k : ℕ in atTop, ∀ r ∈ Finset.range (2 * K + 2),
          |binomMoment r k (h_seq k) - c ^ r / (r.factorial : ℝ)| < ε / (2 * ((2 * K + 2 : ℕ) : ℝ)) := by
        rw [Finset.eventually_all]
        intro r _
        have hm := tendsto_binomMoment hc_pos r
        exact Filter.eventually_atTop.mpr (by
          obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hm (ε / (2 * ((2 * K + 2 : ℕ) : ℝ))) (by positivity)
          exact ⟨M, fun k hk => by
            have := hM k hk
            rwa [Real.dist_eq] at this⟩)
      refine Filter.eventually_atTop.mp ?_
      filter_upwards [hmom] with k hk
      have hsum_lo : ∑ r ∈ Finset.range (2 * K + 2), (-1 : ℝ) ^ r * binomMoment r k (h_seq k) ≤ G0_prob k := by
        simp_rw [binomMoment_eq, mul_div_assoc', ← Finset.sum_div]
        have h1 : ∀ a ∈ U k,
            ∑ r ∈ Finset.range (2 * K + 2), (-1 : ℝ) ^ r *
              ((((Finset.Icc 1 (h_seq k)).filter fun t => (N k).Coprime (a + t)).card).choose r : ℝ) ≤
            if ((Finset.Icc 1 (h_seq k)).filter fun t => (N k).Coprime (a + t)).card = 0 then 1 else 0 :=
          fun _ _ => bonferroni_lower _ K
        have h2 := Finset.sum_le_sum h1
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
        have hswap : ∑ r ∈ Finset.range (2 * K + 2), (-1 : ℝ) ^ r * ∑ a ∈ U k,
              ((((Finset.Icc 1 (h_seq k)).filter fun t => (N k).Coprime (a + t)).card).choose r : ℝ) =
            ∑ a ∈ U k, ∑ r ∈ Finset.range (2 * K + 2), (-1 : ℝ) ^ r *
              ((((Finset.Icc 1 (h_seq k)).filter fun t => (N k).Coprime (a + t)).card).choose r : ℝ) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        rw [hswap]
        exact div_le_div_of_nonneg_right h2 (by exact_mod_cast (totient_N_pos k).le : (0 : ℝ) ≤ ((N k).totient : ℝ))
      have hsum_hi : G0_prob k ≤ ∑ r ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ r * binomMoment r k (h_seq k) := by
        simp_rw [binomMoment_eq, mul_div_assoc', ← Finset.sum_div]
        have h1 : ∀ a ∈ U k,
            (if ((Finset.Icc 1 (h_seq k)).filter fun t => (N k).Coprime (a + t)).card = 0 then (1 : ℝ) else 0) ≤
            ∑ r ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ r *
              ((((Finset.Icc 1 (h_seq k)).filter fun t => (N k).Coprime (a + t)).card).choose r : ℝ) :=
          fun _ _ => bonferroni_upper _ K
        have h2 := Finset.sum_le_sum h1
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
        have hswap : ∑ r ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ r * ∑ a ∈ U k,
              ((((Finset.Icc 1 (h_seq k)).filter fun t => (N k).Coprime (a + t)).card).choose r : ℝ) =
            ∑ a ∈ U k, ∑ r ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ r *
              ((((Finset.Icc 1 (h_seq k)).filter fun t => (N k).Coprime (a + t)).card).choose r : ℝ) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        rw [hswap]
        exact div_le_div_of_nonneg_right h2 (by exact_mod_cast (totient_N_pos k).le : (0 : ℝ) ≤ ((N k).totient : ℝ))
      have hdiff_ev : |∑ r ∈ Finset.range (2 * K + 2), (-1 : ℝ) ^ r * binomMoment r k (h_seq k) -
          ∑ r ∈ Finset.range (2 * K + 2), (-c) ^ r / (r.factorial : ℝ)| < ε / 2 := by
        rw [← Finset.sum_sub_distrib]
        calc |∑ r ∈ Finset.range (2 * K + 2),
              ((-1 : ℝ) ^ r * binomMoment r k (h_seq k) - (-c) ^ r / (r.factorial : ℝ))|
            ≤ ∑ r ∈ Finset.range (2 * K + 2),
              |(-1 : ℝ) ^ r * binomMoment r k (h_seq k) - (-c) ^ r / (r.factorial : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ r ∈ Finset.range (2 * K + 2),
              |binomMoment r k (h_seq k) - c ^ r / (r.factorial : ℝ)| :=
              Finset.sum_congr rfl fun r _ => by
                rw [show (-c) ^ r / (r.factorial : ℝ) = (-1 : ℝ) ^ r * (c ^ r / (r.factorial : ℝ)) by
                  rw [show -c = (-1 : ℝ) * c by ring, mul_pow]; ring,
                  ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          _ < ∑ _r ∈ Finset.range (2 * K + 2), ε / (2 * ((2 * K + 2 : ℕ) : ℝ)) :=
              Finset.sum_lt_sum_of_nonempty (by simp) hk
          _ = ε / 2 := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]; field_simp
      have hdiff_od : |∑ r ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ r * binomMoment r k (h_seq k) -
          ∑ r ∈ Finset.range (2 * K + 1), (-c) ^ r / (r.factorial : ℝ)| < ε / 2 := by
        rw [← Finset.sum_sub_distrib]
        calc |∑ r ∈ Finset.range (2 * K + 1),
              ((-1 : ℝ) ^ r * binomMoment r k (h_seq k) - (-c) ^ r / (r.factorial : ℝ))|
            ≤ ∑ r ∈ Finset.range (2 * K + 1),
              |(-1 : ℝ) ^ r * binomMoment r k (h_seq k) - (-c) ^ r / (r.factorial : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ r ∈ Finset.range (2 * K + 1),
              |binomMoment r k (h_seq k) - c ^ r / (r.factorial : ℝ)| :=
              Finset.sum_congr rfl fun r _ => by
                rw [show (-c) ^ r / (r.factorial : ℝ) = (-1 : ℝ) ^ r * (c ^ r / (r.factorial : ℝ)) by
                  rw [show -c = (-1 : ℝ) * c by ring, mul_pow]; ring,
                  ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          _ < ∑ _r ∈ Finset.range (2 * K + 1), ε / (2 * ((2 * K + 2 : ℕ) : ℝ)) :=
              Finset.sum_lt_sum_of_nonempty (by simp) fun r hr => hk r (Finset.mem_range.mpr (by
                have := Finset.mem_range.mp hr; omega))
          _ ≤ ε / 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
              have hle_n : ((2 * K + 1 : ℕ) : ℝ) ≤ ((2 * K + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
              have h2K_pos : (0 : ℝ) < 2 * ((2 * K + 2 : ℕ) : ℝ) := by positivity
              rw [mul_div_assoc']
              exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle_n hε.le) h2K_pos.le).trans_eq
                (by field_simp [h2K_pos.ne'])
      rw [Real.dist_eq, abs_lt]
      have a1 := abs_lt.mp hK_even; have a2 := abs_lt.mp hK_odd
      have b1 := abs_lt.mp hdiff_ev; have b2 := abs_lt.mp hdiff_od
      constructor <;> linarith
    have herr_tend : Tendsto (fun k : ℕ => ((h_seq k + 1 : ℕ) : ℝ) / ((N k).totient : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (c * ratio k + 1) / ((N k).totient : ℝ)) atTop (𝓝 0) := by
        have hφ_top : Tendsto (fun k : ℕ => ((N k).totient : ℝ)) atTop atTop := by
          have hge_k : ∀ m : ℕ, 1 ≤ m → m ≤ 2 ^ (m - 1) := by
            intro m
            induction m with
            | zero => intro h; omega
            | succ m ih =>
              intro _
              by_cases h1 : m ≤ 1
              · interval_cases m <;> norm_num
              · have hpow : 2 ^ m = 2 ^ (m - 1) * 2 := by
                  conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
                have hm_sub : m + 1 - 1 = m := by omega
                have h1_le : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by norm_num)
                rw [hm_sub, hpow]
                calc m + 1 ≤ 2 ^ (m - 1) + 2 ^ (m - 1) := Nat.add_le_add (ih (by omega)) h1_le
                  _ = 2 ^ (m - 1) * 2 := (Nat.mul_two _).symm
          have hge : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ ((N k).totient : ℝ) := fun k hk => by
            let S := (Finset.range (Nat.nth Nat.Prime k + 1)).filter Nat.Prime
            have : (∏ p ∈ S, (p - 1)) ≥ 2 ^ (k - 1) := by
              have h3 : 3 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
                have hle3 : Nat.nth Nat.Prime 1 ≤ Nat.nth Nat.Prime k :=
                  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hk
                rw [Nat.nth_prime_one_eq_three] at hle3; omega), Nat.prime_three⟩
              have h2 : 2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
                have hle2 : Nat.nth Nat.Prime 0 ≤ Nat.nth Nat.Prime k :=
                  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.zero_le k)
                rw [Nat.nth_prime_zero_eq_two] at hle2; omega), Nat.prime_two⟩
              rw [← Finset.mul_prod_erase S _ h2]
              have hcard : (S.erase 2).card = k := by
                have hSc : S.card = k + 1 := by
                  have hbij : S = (Finset.range (k + 1)).image (Nat.nth Nat.Prime) := by
                    ext p; simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
                    constructor
                    · rintro ⟨hplt, hpr⟩
                      refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hpr⟩
                      have hle := Nat.count_monotone Nat.Prime (show p ≤ Nat.nth Nat.Prime k by omega)
                      rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at hle; omega
                    · rintro ⟨i, hi, rfl⟩
                      have hle_i : Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime k :=
                        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (show i ≤ k by omega)
                      exact ⟨by omega, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i⟩
                  rw [hbij, Finset.card_image_of_injective _ (Nat.nth_injective Nat.infinite_setOfPred_prime), Finset.card_range]
                rw [Finset.card_erase_of_mem h2, hSc]; omega
              calc 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
                _ = ∏ _p ∈ S.erase 2, 2 := by rw [Finset.prod_const, hcard]
                _ ≤ ∏ p ∈ S.erase 2, (p - 1) :=
                    Finset.prod_le_prod (f := fun _ => 2) (g := fun p => p - 1) fun p hp => by
                      have hne2 := Finset.ne_of_mem_erase hp
                      have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2.two_le; omega
                _ = 1 * ∏ p ∈ S.erase 2, (p - 1) := (one_mul _).symm
            have htot : (N k).totient = ∏ p ∈ S, (p - 1) := primorial_totient_eq _
            exact_mod_cast (hge_k k hk).trans this |>.trans_eq htot.symm
          exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨1, hge⟩) tendsto_natCast_atTop_atTop
        have hpart1 : Tendsto (fun k => c * (ratio k / ((N k).totient : ℝ))) atTop (𝓝 0) := by
          simpa using ratio_div_totient_tendsto_zero.const_mul c
        have hpart2 : Tendsto (fun k => 1 / ((N k).totient : ℝ)) atTop (𝓝 0) :=
          (tendsto_inv_atTop_zero.comp hφ_top).congr fun k => (one_div _).symm
        have hsum := hpart1.add hpart2
        rw [add_zero] at hsum
        exact hsum.congr fun k => by ring
      exact squeeze_zero (fun k => by positivity) (fun k => by
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        push_cast; linarith [Nat.floor_le (mul_nonneg hc_pos.le (by positivity : 0 ≤ ratio k))]) h1
    have hdiff_tend : Tendsto (fun k => (1 - proportion k c) - G0_prob k) atTop (𝓝 0) := by
      have hh1 : ∀ᶠ k : ℕ in atTop, 1 ≤ h_seq k := by
        filter_upwards [ratio_N_tendsto_atTop.eventually_ge_atTop (1 / c)] with k hk
        exact Nat.le_floor (by
          rw [Nat.cast_one]
          have hmul := (div_le_iff₀ hc_pos).mp hk
          linarith [mul_comm (ratio k) c])
      refine squeeze_zero_norm' ?_ herr_tend
      filter_upwards [hh1] with k hk
      simpa [Real.norm_eq_abs, G0_prob, U, h_seq, ratio] using abs_one_sub_proportion_sub_zero_count_le hc hk
    have h1_sub : Tendsto (fun k => 1 - proportion k c) atTop (𝓝 (Real.exp (-c))) := by
      have hsum := hdiff_tend.add hG0_tend
      rw [zero_add] at hsum
      exact hsum.congr fun k => by ring
    have hres := tendsto_const_nhds (x := (1 : ℝ)).sub h1_sub
    exact hres.congr fun k => by ring

/--
Let $N_k=2\cdot 3\cdots p_k$ and $\{a_1<a_2<\cdots <a_{\phi(N_k)}\}$ be the integers $<N_k$ which
are relatively prime to $N_k$. Then, for any $c\geq 0$, the limit
$$\frac{\#\{ a_i-a_{i-1}\leq c \frac{N_k}{\phi(N_k)} : 2\leq i\leq \phi(N_k)\}}{\phi(N_k)}$$
exists and is a continuous function of $c$.

Solved by Hooley [Ho65], who proved that these gaps have an exponential distribution: that is, if
$f(c)$ is the function in question, then
$$f(c)=(1+o(1))(1-e^{-c})$$
(where the $o(1)$ goes to $0$ uniformly as $k\to \infty$).
-/
theorem erdos_235 :
    ∃ f : ℝ → ℝ, ContinuousOn f (Set.Ici (0 : ℝ)) ∧
      ∀ c, 0 ≤ c → Tendsto (fun k ↦ proportion k c) atTop (𝓝 (f c)) :=
  ⟨fun c => 1 - Real.exp (-c),
    (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn,
    fun c hc => erdos_235.variants.hooley c hc⟩

end Erdos235
