/-
Copyright 2026 Hong Haomiao (洪浩淼).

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

public import Mathlib

/-!
# Erdős Problem 661 (Grid Upper Bound) — Complete Formal Proof

Formalized by **Gemini Neon** (author/maintainer: Hong Haomiao / 洪浩淼, `@dumbjack`).

We prove `Erdos661.erdos_661.variants.grid_upper_bound`:
$$F(n) = O\!\left(\frac{n}{\sqrt{\log n}}\right),$$
where $F(n)$ is the minimum number of distinct cross-distances between two disjoint $n$-element
subsets of $\mathbb{R}^2$.

## Proof Overview (Self-Contained, Elementary)
1. **Elementary $\chi_4$ convolution & Rankin bound**: For $s > 1$, the non-principal character
   $\chi_4$ satisfies $\sum_{n=1}^N \chi_4(n) n^{-s} \le 1$, and its finite Dirichlet convolution
   with squarefree $3\pmod 4$ numbers isolates $1\pmod 4$ numbers. Taking $N \to \infty$ gives
   $T_1(z, s)^2 \le 1 + (s-1)^{-1}$, hence for $s = 1 + 1/\log z$,
   $$B_1(z) = \sum_{\substack{b \le z \\ p \mid b \implies p \equiv 1 \pmod 4}} \frac{1}{b}
     \le e \sqrt{1 + \log z}.$$
2. **Reciprocal lower bound for $3\pmod 4$ numbers**: Factoring every odd $n \le z$ into its
   $1\pmod 4$ and $3\pmod 4$ parts gives $A_3(z) B_1(z) \ge \sum_{n \le z,\text{ odd}} 1/n \ge \frac{1}{2}\log z$,
   so the Selberg denominator $G(z) = \sum_{d \le z,\text{ sqfree}, d \in \mathcal{A}_3} 1/\varphi(d) \ge A_3(z) \ge c_0 \sqrt{\log z}$.
3. **Selberg upper bound sieve**: Using optimal weights $\lambda_d$ (with $\lambda_1 = 1$ and
   $|\lambda_d| \le 1$), the count $S(Y)$ of integers $1 \le m \le Y$ free of primes $p \equiv 3 \pmod 4$
   satisfies $S(Y) \le Y / G(z) + z^2 \ll Y / \sqrt{\log Y}$ for $z = \lfloor Y^{1/4} \rfloor$.
4. **Sums of two squares**: Every positive $n = a^2 + b^2 \le X$ factors as $n = d^2 m$ with
   $m$ free of primes $p \equiv 3 \pmod 4$, giving $B(X) \le 1 + \sum_{d \le \sqrt{X}} S(X / d^2) \ll X / \sqrt{\log X}$.
5. **Square grid construction**: Taking $2n$ points from $\{0, \dots, \lfloor\sqrt{2n}\rfloor\}^2$
   and splitting into two disjoint sets $A, B$ of size $n$ yields at most $B(2(\lfloor\sqrt{2n}\rfloor+1)^2)
   = O(n / \sqrt{\log n})$ distinct cross-distances.
-/

@[expose] public section

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open Filter Finset EuclideanGeometry

namespace Erdos661

variable {X : Type*} [MetricSpace X]

/-- The set of distances $d(x, y)$ with $x \in A$ and $y \in B$. -/
noncomputable def crossDistanceSet (A B : Finset X) : Finset ℝ :=
  (A ×ˢ B).image fun p : X × X => dist p.1 p.2

variable (X) in
/-- The minimal number of distinct distances $d(x_i, y_j)$ over all choices of $2n$ distinct
points $x_1, \ldots, x_n, y_1, \ldots, y_n$ in `X`.

The $x_i$ form a set `A` of $n$ points, the $y_j$ form a set `B` of $n$ points, and `A` and `B`
are disjoint, so all $2n$ points are distinct. -/
noncomputable def minimalCrossDistances (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ A B : Finset X, #A = n ∧ #B = n ∧ Disjoint A B ∧
    #(crossDistanceSet A B) = m}

section ProofHelpers

/-! ### Part 1: Multiplicative predicates for primes mod 4 and `chi4` -/

private def IsMod1 (n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1

private def IsMod3 (n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 3

private def NoMod3 (n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p % 4 ≠ 3

private noncomputable instance : DecidablePred IsMod1 := Classical.decPred _
private noncomputable instance : DecidablePred IsMod3 := Classical.decPred _
private noncomputable instance : DecidablePred NoMod3 := Classical.decPred _

private def chi4 (n : ℕ) : ℝ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

private lemma chi4_mul (a b : ℕ) : chi4 (a * b) = chi4 a * chi4 b := by
  unfold chi4
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rw [Nat.mul_mod]
  rcases ha with h1 | h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2 | h2 <;>
    simp [h1, h2]

private lemma chi4_one : chi4 1 = 1 := by simp [chi4]

private lemma abs_chi4_le_one (n : ℕ) : |chi4 n| ≤ 1 := by
  unfold chi4
  split_ifs <;> norm_num

private lemma isMod1_one : IsMod1 1 :=
  ⟨by omega, fun p hp h => absurd (Nat.eq_one_of_dvd_one h) hp.ne_one⟩

private lemma isMod3_one : IsMod3 1 :=
  ⟨by omega, fun p hp h => absurd (Nat.eq_one_of_dvd_one h) hp.ne_one⟩

private lemma isMod1_mul {a b : ℕ} (ha : IsMod1 a) (hb : IsMod1 b) : IsMod1 (a * b) := by
  refine ⟨Nat.mul_pos ha.1 hb.1, fun p hp h => ?_⟩
  rcases hp.dvd_mul.mp h with h1 | h2
  · exact ha.2 p hp h1
  · exact hb.2 p hp h2

private lemma isMod3_mul {a b : ℕ} (ha : IsMod3 a) (hb : IsMod3 b) : IsMod3 (a * b) := by
  refine ⟨Nat.mul_pos ha.1 hb.1, fun p hp h => ?_⟩
  rcases hp.dvd_mul.mp h with h1 | h2
  · exact ha.2 p hp h1
  · exact hb.2 p hp h2

private lemma isMod1_of_dvd {a b : ℕ} (hb : IsMod1 b) (ha : 0 < a) (hd : a ∣ b) : IsMod1 a :=
  ⟨ha, fun p hp h => hb.2 p hp (h.trans hd)⟩

private lemma isMod3_of_dvd {a b : ℕ} (hb : IsMod3 b) (ha : 0 < a) (hd : a ∣ b) : IsMod3 a :=
  ⟨ha, fun p hp h => hb.2 p hp (h.trans hd)⟩

private lemma coprime_of_isMod1_isMod3 {a b : ℕ} (ha : IsMod1 a) (hb : IsMod3 b) :
    Nat.Coprime a b := by
  refine Nat.coprime_of_dvd' fun p hp hpa hpb => ?_
  have h1 := ha.2 p hp hpa
  have h3 := hb.2 p hp hpb
  omega

private lemma chi4_of_isMod1 {n : ℕ} (hn : IsMod1 n) : chi4 n = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n = 1
    · subst h1; exact chi4_one
    · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨k, rfl⟩ := hpn
      have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · exact absurd hn.1 (by simp)
        · exact hk
      have hklt : k < p * k := lt_mul_of_one_lt_left hk0 hp.one_lt
      have hk1 : IsMod1 k := isMod1_of_dvd hn hk0 (dvd_mul_left k p)
      have hp4 : p % 4 = 1 := hn.2 p hp (dvd_mul_right p k)
      rw [chi4_mul, ih k hklt hk1]
      simp [chi4, hp4]

private lemma odd_factor_mod1_mod3 {n : ℕ} (hn : 0 < n) (hodd : n % 2 = 1) :
    ∃ a b : ℕ, IsMod1 a ∧ IsMod3 b ∧ n = a * b := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n = 1
    · subst h1; exact ⟨1, 1, isMod1_one, isMod3_one, by ring⟩
    · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨k, rfl⟩ := hpn
      have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · exact absurd hn (by simp)
        · exact hk
      have hklt : k < p * k := lt_mul_of_one_lt_left hk0 hp.one_lt
      have hkodd : k % 2 = 1 := by
        by_contra h
        have hk2 : k % 2 = 0 := by omega
        have : (p * k) % 2 = 0 := by rw [Nat.mul_mod, hk2]; simp
        omega
      have hpodd : p % 2 = 1 := by
        by_contra h
        have hp2 : p % 2 = 0 := by omega
        have : (p * k) % 2 = 0 := by rw [Nat.mul_mod, hp2]; simp
        omega
      obtain ⟨a, b, ha, hb, rfl⟩ := ih k hklt hk0 hkodd
      have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hp4 with hp1 | hp3
      · refine ⟨p * a, b, isMod1_mul ⟨hp.pos, ?_⟩ ha, hb, by ring⟩
        intro q hq hqp
        have : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
        subst this; exact hp1
      · refine ⟨a, p * b, ha, isMod3_mul ⟨hp.pos, ?_⟩ hb, by ring⟩
        intro q hq hqp
        have : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
        subst this; exact hp3

private lemma odd_factor_unique {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : IsMod1 a₁) (hb₁ : IsMod3 b₁) (ha₂ : IsMod1 a₂) (hb₂ : IsMod3 b₂)
    (heq : a₁ * b₁ = a₂ * b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hc1 : Nat.Coprime a₁ b₂ := coprime_of_isMod1_isMod3 ha₁ hb₂
  have hc2 : Nat.Coprime a₂ b₁ := coprime_of_isMod1_isMod3 ha₂ hb₁
  have h1 : a₁ ∣ a₂ := hc1.dvd_of_dvd_mul_right ⟨b₁, heq.symm⟩
  have h2 : a₂ ∣ a₁ := hc2.dvd_of_dvd_mul_right ⟨b₂, heq⟩
  have ha : a₁ = a₂ := Nat.dvd_antisymm h1 h2
  subst ha
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left ha₁.1 heq⟩

/-! ### Part 2: Finite Dirichlet convolution for `chi4` -/

/-- For any positive integer `m`, the sum of `chi4 (m / d)` over squarefree `IsMod3` divisors `d`
of `m` equals `1` if `IsMod1 m` and `0` otherwise. -/
private lemma sum_chi4_div_sqfree_mod3 (m : ℕ) (hm : 0 < m) :
    ∑ d ∈ m.divisors.filter (fun d => IsMod3 d ∧ Squarefree d), chi4 (m / d) =
      if IsMod1 m then 1 else 0 := by
  by_cases hodd : m % 2 = 0
  · -- If m is even, every d ∈ IsMod3 is odd, so m / d is even and chi4 (m / d) = 0, and ¬ IsMod1 m.
    have hnot1 : ¬ IsMod1 m := by
      intro h1
      have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero hodd
      have := h1.2 2 Nat.prime_two h2m
      omega
    rw [ite_eq_right_iff.mpr fun h => absurd h hnot1]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdm, _⟩, hd3, _⟩ := hd
    have hd_odd : d % 2 = 1 := by
      by_contra h
      have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
      have := hd3.2 2 Nat.prime_two h2d
      omega
    have hq_even : (m / d) % 2 = 0 := by
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdm
      by_contra h
      have hq_odd : (m / d) % 2 = 1 := by omega
      have : (d * (m / d)) % 2 = 1 := by rw [Nat.mul_mod, hd_odd, hq_odd]
      omega
    unfold chi4
    have hq4 : (m / d) % 4 = 0 ∨ (m / d) % 4 = 2 := by omega
    rcases hq4 with h0 | h2
    · simp [h0]
    · simp [h2]
  · -- m is odd: write m = a * b with IsMod1 a and IsMod3 b.
    have hodd1 : m % 2 = 1 := by omega
    obtain ⟨a, b, ha, hb, rfl⟩ := odd_factor_mod1_mod3 hm hodd1
    -- Every IsMod3 divisor d of a * b must divide b (by coprimality).
    have hfilt : (a * b).divisors.filter (fun d => IsMod3 d ∧ Squarefree d) =
        b.divisors.filter Squarefree := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hdab, _⟩, hd3, hsq⟩
        have hc : Nat.Coprime d a := (coprime_of_isMod1_isMod3 ha hd3).symm
        exact ⟨⟨hc.dvd_of_dvd_mul_left hdab, hb.1.ne'⟩, hsq⟩
      · rintro ⟨⟨hdb, _⟩, hsq⟩
        have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdb hb.1
        exact ⟨⟨hdb.trans (dvd_mul_left b a), hm.ne'⟩, isMod3_of_dvd hb hd0 hdb, hsq⟩
    rw [hfilt]
    -- For d ∣ b, (a * b) / d = a * (b / d), so chi4 ((a * b) / d) = chi4 a * chi4 (b / d) = chi4 (b / d).
    have hterm : ∀ d ∈ b.divisors.filter Squarefree, chi4 (a * b / d) = chi4 (b / d) := by
      intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      rw [Nat.mul_div_assoc a hd.1.1, chi4_mul, chi4_of_isMod1 ha, one_mul]
    rw [Finset.sum_congr rfl hterm]
    -- Now check IsMod1 (a * b) ↔ b = 1.
    have hiff : IsMod1 (a * b) ↔ b = 1 := by
      constructor
      · intro h1
        by_contra hb1
        obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd hb1
        have h1p := h1.2 p hp (hpb.trans (dvd_mul_left b a))
        have h3p := hb.2 p hp hpb
        omega
      · rintro rfl; simpa using ha
    by_cases hb1 : b = 1
    · subst hb1
      rw [ite_eq_left_iff.mpr fun h => absurd (hiff.mpr rfl) h]
      have hset : (1 : ℕ).divisors.filter Squarefree = {1} := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hd, _⟩, _⟩; exact Nat.eq_one_of_dvd_one hd
        · rintro rfl; exact ⟨⟨dvd_refl 1, one_ne_zero⟩, squarefree_one⟩
      rw [hset, Finset.sum_singleton, Nat.div_one, chi4_one]
    · rw [ite_eq_right_iff.mpr fun h => absurd (hiff.mp h) hb1]
      -- Since b > 1 and IsMod3 b, pick a prime p ∣ b; pair d (with p ∤ d) with p * d.
      obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd hb1
      have hp3 : p % 4 = 3 := hb.2 p hp hpb
      have hchip : chi4 p = -1 := by simp [chi4, hp3]
      let S0 := (b.divisors.filter Squarefree).filter (fun d => ¬ p ∣ d)
      let S1 := (b.divisors.filter Squarefree).filter (fun d => p ∣ d)
      have hsplit : b.divisors.filter Squarefree = S0 ∪ S1 := by
        ext d; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]
        intro d h0 h1
        exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
      rw [hsplit, Finset.sum_union hdisj]
      have hbij : ∑ d ∈ S1, chi4 (b / d) = ∑ d ∈ S0, chi4 (b / (p * d)) := by
        symm
        refine Finset.sum_nbij (fun d => p * d) ?_ ?_ ?_ ?_
        · intro d hd
          simp only [S0, S1, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
          obtain ⟨⟨⟨hdb, _⟩, hsq⟩, hnd⟩ := hd
          have hcop : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hnd
          refine ⟨⟨⟨hcop.mul_dvd_of_dvd_of_dvd hpb hdb, hb.1.ne'⟩, ?_⟩, dvd_mul_right p d⟩
          exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hsq⟩
        · intro d₁ _ d₂ _ h
          exact Nat.eq_of_mul_eq_mul_left hp.pos h
        · intro e he
          have he' : e ∈ S1 := Finset.mem_coe.mp he
          simp only [S1, Finset.mem_filter, Nat.mem_divisors] at he'
          obtain ⟨⟨⟨heb, _⟩, hsq⟩, hpe⟩ := he'
          obtain ⟨d, rfl⟩ := hpe
          refine ⟨d, Finset.mem_coe.mpr ?_, rfl⟩
          simp only [S0, Finset.mem_filter, Nat.mem_divisors]
          have hsq' : Squarefree d := hsq.squarefree_of_dvd (dvd_mul_left d p)
          have hnd : ¬ p ∣ d := by
            intro hpd
            have hp2 : p * p ∣ p * d := Nat.mul_dvd_mul_left p hpd
            exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hp2))
          exact ⟨⟨⟨(dvd_mul_left d p).trans heb, hb.1.ne'⟩, hsq'⟩, hnd⟩
        · intro d _; rfl
      rw [hbij, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun d hd => ?_
      simp only [S0, Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨⟨hdb, _⟩, _⟩, hnd⟩ := hd
      have hcop : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hnd
      have hpdb : p * d ∣ b := hcop.mul_dvd_of_dvd_of_dvd hpb hdb
      have hdiv : b / d = p * (b / (p * d)) := by
        have h1 : d * (b / d) = b := Nat.mul_div_cancel' hdb
        have h2 : (p * d) * (b / (p * d)) = b := Nat.mul_div_cancel' hpdb
        have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdb hb.1
        have h3 : d * (b / d) = d * (p * (b / (p * d))) := by linarith
        exact Nat.eq_of_mul_eq_mul_left hd0 h3
      rw [hdiv, chi4_mul, hchip]
      ring

/-! ### Part 3: Elementary `rpow` sum bounds and alternating `chi4` bound -/

private lemma rpow_neg_le_diff {s : ℝ} (hs : 1 < s) {k : ℕ} (hk : 2 ≤ k) :
    ((k : ℝ) ^ s)⁻¹ ≤ (((k - 1 : ℕ) : ℝ) ^ (1 - s) - (k : ℝ) ^ (1 - s)) / (s - 1) := by
  have hk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : k - 1 < k)
  have hs1 : 0 < s - 1 := by linarith
  -- Apply MVT to f(x) = x^(1 - s) on [k - 1, k]
  let f : ℝ → ℝ := fun x => x ^ (1 - s)
  have hcont : ContinuousOn f (Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ)) := by
    intro x hx
    exact (Real.continuousAt_rpow_const x (1 - s) (Or.inl (lt_of_lt_of_le hk1 hx.1).ne')).continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo ((k - 1 : ℕ) : ℝ) (k : ℝ),
      HasDerivAt f ((1 - s) * x ^ (-s)) x := by
    intro x hx
    have hxpos : 0 < x := lt_trans hk1 hx.1
    have h := Real.hasDerivAt_rpow_const (p := 1 - s) (Or.inl hxpos.ne')
    have hexp : 1 - s - 1 = -s := by ring
    rwa [hexp] at h
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope f _ hlt hcont hdiff
  have hcpos : 0 < c := lt_trans hk1 hc.1
  have hsub : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
    have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
    linarith
  rw [hsub, div_one] at hmv
  -- hmv : (1 - s) * c ^ (-s) = k^(1-s) - (k-1)^(1-s)
  have hdiff_eq : (((k - 1 : ℕ) : ℝ) ^ (1 - s) - (k : ℝ) ^ (1 - s)) / (s - 1) = c ^ (-s) := by
    have h1 : ((k - 1 : ℕ) : ℝ) ^ (1 - s) - (k : ℝ) ^ (1 - s) = (s - 1) * c ^ (-s) := by
      dsimp [f] at hmv; linarith
    rw [h1, mul_div_cancel_left₀ _ hs1.ne']
  rw [hdiff_eq, Real.rpow_neg hcpos.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hcpos s)
    (Real.rpow_le_rpow hcpos.le hc.2.le (by linarith))

private lemma sum_rpow_neg_tail {s : ℝ} (hs : 1 < s) (M N : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc (M + 1) N, ((k : ℝ) ^ s)⁻¹ ≤ (M : ℝ) ^ (1 - s) / (s - 1) := by
  have hs1 : 0 < s - 1 := by linarith
  by_cases hMN : N < M + 1
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · have hMN' : M + 1 ≤ N := by omega
    calc ∑ k ∈ Finset.Icc (M + 1) N, ((k : ℝ) ^ s)⁻¹
        ≤ ∑ k ∈ Finset.Icc (M + 1) N,
            ((((k - 1 : ℕ) : ℝ) ^ (1 - s) - (k : ℝ) ^ (1 - s)) / (s - 1)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_Icc] at hk
          exact rpow_neg_le_diff hs (by omega)
      _ = (∑ k ∈ Finset.Icc (M + 1) N,
            (((k - 1 : ℕ) : ℝ) ^ (1 - s) - (k : ℝ) ^ (1 - s))) / (s - 1) := by
          rw [Finset.sum_div]
      _ = ((M : ℝ) ^ (1 - s) - (N : ℝ) ^ (1 - s)) / (s - 1) := by
          congr 1
          -- Telescoping sum
          clear hs1 hMN
          induction N, hMN' using Nat.le_induction with
          | base => simp
          | succ n hn ih =>
            rw [Finset.sum_Icc_succ_top (by omega), ih]
            simp only [Nat.add_sub_cancel]
            ring
      _ ≤ (M : ℝ) ^ (1 - s) / (s - 1) := by
          apply div_le_div_of_nonneg_right _ hs1.le
          have : 0 ≤ (N : ℝ) ^ (1 - s) := Real.rpow_nonneg (Nat.cast_nonneg N) _
          linarith

private lemma sum_rpow_neg_le {s : ℝ} (hs : 1 < s) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) ^ s)⁻¹ ≤ 1 + 1 / (s - 1) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp; positivity
  · have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h1 : ((1 : ℕ) : ℝ) ^ s = 1 := by simp
    rw [h1, inv_one]
    have htail := sum_rpow_neg_tail hs 1 N (le_refl 1)
    simp only [Nat.cast_one, Real.one_rpow] at htail
    linarith

/-- Alternating series upper bound: for any `s > 0` and any `N`,
`∑_{n=1}^N chi4(n) * n^(-s) ≤ 1`. -/
private lemma sum_chi4_rpow_le_one {s : ℝ} (hs : 0 < s) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, chi4 n * ((n : ℝ) ^ s)⁻¹ ≤ 1 := by
  have hstrong : ∀ N : ℕ,
      (3 ≤ N → (N % 4 = 3 ∨ N % 4 = 0) →
        ∑ n ∈ Finset.Icc 1 N, chi4 n * ((n : ℝ) ^ s)⁻¹ ≤ 1 - ((N : ℝ) ^ s)⁻¹) ∧
      (∑ n ∈ Finset.Icc 1 N, chi4 n * ((n : ℝ) ^ s)⁻¹ ≤ 1) := by
    intro N
    induction N with
    | zero =>
      refine ⟨fun h => by omega, by simp⟩
    | succ m ih =>
      have hstep : ∑ n ∈ Finset.Icc 1 (m + 1), chi4 n * ((n : ℝ) ^ s)⁻¹ =
          (∑ n ∈ Finset.Icc 1 m, chi4 n * ((n : ℝ) ^ s)⁻¹) +
          chi4 (m + 1) * (((m + 1 : ℕ) : ℝ) ^ s)⁻¹ := by
        rw [Finset.sum_Icc_succ_top (by omega)]
      have hmod : (m + 1) % 4 = 0 ∨ (m + 1) % 4 = 1 ∨ (m + 1) % 4 = 2 ∨ (m + 1) % 4 = 3 := by omega
      rcases hmod with h0 | h1 | h2 | h3
      · -- m + 1 ≡ 0 (mod 4), so m ≥ 3 and m % 4 = 3
        have hc : chi4 (m + 1) = 0 := by simp [chi4, h0]
        rw [hstep, hc, zero_mul, add_zero]
        have hm3 : 3 ≤ m := by omega
        have hle : ∑ n ∈ Finset.Icc 1 m, chi4 n * ((n : ℝ) ^ s)⁻¹ ≤ 1 - ((m : ℝ) ^ s)⁻¹ :=
          ih.1 hm3 (Or.inl (by omega))
        have hmono : (((m + 1 : ℕ) : ℝ) ^ s)⁻¹ ≤ ((m : ℝ) ^ s)⁻¹ := by
          apply inv_anti₀ (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < m)) s)
          exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : m ≤ m + 1)) hs.le
        exact ⟨fun _ _ => by linarith, ih.2⟩
      · -- m + 1 ≡ 1 (mod 4)
        have hc : chi4 (m + 1) = 1 := by simp [chi4, h1]
        rw [hstep, hc, one_mul]
        refine ⟨fun _ h => by omega, ?_⟩
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hm3 : 3 ≤ m := by omega
          have hle : ∑ n ∈ Finset.Icc 1 m, chi4 n * ((n : ℝ) ^ s)⁻¹ ≤ 1 - ((m : ℝ) ^ s)⁻¹ :=
            ih.1 hm3 (Or.inr (by omega))
          have hmono : (((m + 1 : ℕ) : ℝ) ^ s)⁻¹ ≤ ((m : ℝ) ^ s)⁻¹ := by
            apply inv_anti₀ (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < m)) s)
            exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : m ≤ m + 1)) hs.le
          linarith
      · -- m + 1 ≡ 2 (mod 4)
        have hc : chi4 (m + 1) = 0 := by simp [chi4, h2]
        rw [hstep, hc, zero_mul, add_zero]
        exact ⟨fun _ h => by omega, ih.2⟩
      · -- m + 1 ≡ 3 (mod 4)
        have hc : chi4 (m + 1) = -1 := by simp [chi4, h3]
        rw [hstep, hc]
        have hpos : 0 ≤ (((m + 1 : ℕ) : ℝ) ^ s)⁻¹ := by positivity
        refine ⟨fun _ _ => by linarith [ih.2], by linarith [ih.2]⟩
  exact (hstrong N).2

/-! ### Part 4: Bounds on `B1`, `A3`, and the Selberg denominator `G` -/

private noncomputable def T1 (z : ℕ) (s : ℝ) : ℝ :=
  ∑ b ∈ (Finset.Icc 1 z).filter IsMod1, ((b : ℝ) ^ s)⁻¹

private noncomputable def T3 (N : ℕ) (s : ℝ) : ℝ :=
  ∑ a ∈ (Finset.Icc 1 N).filter IsMod3, ((a : ℝ) ^ s)⁻¹

private noncomputable def D3 (z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter (fun d => IsMod3 d ∧ Squarefree d)

private noncomputable def T3sq (N : ℕ) (s : ℝ) : ℝ :=
  ∑ d ∈ D3 N, ((d : ℝ) ^ s)⁻¹

private lemma T1_nonneg (z : ℕ) (s : ℝ) : 0 ≤ T1 z s :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma T3sq_le_T3 (N : ℕ) (s : ℝ) : T3sq N s ≤ T3 N s := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro d hd
  simp only [D3, Finset.mem_filter] at hd ⊢
  exact ⟨hd.1, hd.2.1⟩

private lemma T1_mul_T3_le {s : ℝ} (hs : 1 < s) (z N : ℕ) :
    T1 z s * T3 N s ≤ 1 + 1 / (s - 1) := by
  unfold T1 T3
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  let S := ((Finset.Icc 1 z).filter IsMod1) ×ˢ ((Finset.Icc 1 N).filter IsMod3)
  have hterm : ∀ p ∈ S, ((p.1 : ℝ) ^ s)⁻¹ * ((p.2 : ℝ) ^ s)⁻¹ =
      (((p.1 * p.2 : ℕ) : ℝ) ^ s)⁻¹ := by
    intro p _
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_inv]
  rw [Finset.sum_congr rfl hterm]
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (S : Set (ℕ × ℕ)) := by
    intro p hp q hq h
    simp only [S, Finset.mem_coe, Finset.mem_product, Finset.mem_filter] at hp hq
    have ⟨h1, h2⟩ := odd_factor_unique hp.1.2 hp.2.2 hq.1.2 hq.2.2 h
    exact Prod.ext h1 h2
  have himg : ∑ p ∈ S, (((p.1 * p.2 : ℕ) : ℝ) ^ s)⁻¹ =
      ∑ m ∈ S.image (fun p : ℕ × ℕ => p.1 * p.2), ((m : ℝ) ^ s)⁻¹ :=
    (Finset.sum_image (f := fun m : ℕ => ((m : ℝ) ^ s)⁻¹) (fun p hp q hq h => hinj hp hq h)).symm
  rw [himg]
  have hsub : S.image (fun p => p.1 * p.2) ⊆ Finset.Icc 1 (z * N) := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_Icc]
    exact ⟨Nat.mul_pos hp.1.1.1 hp.2.1.1, Nat.mul_le_mul hp.1.1.2 hp.2.1.2⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
    (sum_rpow_neg_le hs (z * N))

private lemma T1_le_T3_add_err {s : ℝ} (hs : 1 < s) {z N : ℕ} (hzN : z ≤ N) (hN : 1 ≤ N) :
    T1 z s ≤ T3 N s + 2 * (1 + 1 / (s - 1)) * (((Nat.sqrt N : ℕ) : ℝ) ^ (1 - s) / (s - 1)) := by
  let P := (Finset.Icc 1 N) ×ˢ D3 N
  let Ple := P.filter (fun p => p.1 * p.2 ≤ N)
  let Pgt := P.filter (fun p => N < p.1 * p.2)
  have hP_split : ∑ p ∈ P, chi4 p.1 * ((p.1 : ℝ) ^ s)⁻¹ * ((p.2 : ℝ) ^ s)⁻¹ =
      (∑ p ∈ Ple, chi4 p.1 * ((p.1 : ℝ) ^ s)⁻¹ * ((p.2 : ℝ) ^ s)⁻¹) +
      (∑ p ∈ Pgt, chi4 p.1 * ((p.1 : ℝ) ^ s)⁻¹ * ((p.2 : ℝ) ^ s)⁻¹) := by
    have hu : P = Ple ∪ Pgt := by
      ext p
      simp only [Ple, Pgt, Finset.mem_union, Finset.mem_filter]
      by_cases hp : p ∈ P <;> simp [hp]; omega
    have hd : Disjoint Ple Pgt := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Ple, Pgt, Finset.mem_filter] at h1 h2; omega
    conv_lhs => rw [hu]
    exact Finset.sum_union hd
  -- 1. Evaluate sum over P = (sum chi4 n * n^(-s)) * T3sq N s ≤ T3 N s
  have hP_le : ∑ p ∈ P, chi4 p.1 * ((p.1 : ℝ) ^ s)⁻¹ * ((p.2 : ℝ) ^ s)⁻¹ ≤ T3 N s := by
    have hprod : ∑ p ∈ P, chi4 p.1 * ((p.1 : ℝ) ^ s)⁻¹ * ((p.2 : ℝ) ^ s)⁻¹ =
        (∑ n ∈ Finset.Icc 1 N, chi4 n * ((n : ℝ) ^ s)⁻¹) * T3sq N s := by
      unfold T3sq P
      rw [Finset.sum_mul_sum, Finset.sum_product]
    rw [hprod]
    have hT3sq_nonneg : 0 ≤ T3sq N s := Finset.sum_nonneg fun _ _ => by positivity
    have h1 := sum_chi4_rpow_le_one (by linarith : 0 < s) N
    calc (∑ n ∈ Finset.Icc 1 N, chi4 n * ((n : ℝ) ^ s)⁻¹) * T3sq N s
        ≤ 1 * T3sq N s := mul_le_mul_of_nonneg_right h1 hT3sq_nonneg
      _ = T3sq N s := one_mul _
      _ ≤ T3 N s := T3sq_le_T3 N s
  -- 2. Evaluate sum over Ple = T1 N s ≥ T1 z s
  have hPle_eq : ∑ p ∈ Ple, chi4 p.1 * ((p.1 : ℝ) ^ s)⁻¹ * ((p.2 : ℝ) ^ s)⁻¹ = T1 N s := by
    have hgroup : ∑ p ∈ Ple, chi4 p.1 * ((p.1 : ℝ) ^ s)⁻¹ * ((p.2 : ℝ) ^ s)⁻¹ =
        ∑ m ∈ Finset.Icc 1 N,
          ∑ p ∈ Ple.filter (fun p => p.1 * p.2 = m),
            chi4 p.1 * ((p.1 : ℝ) ^ s)⁻¹ * ((p.2 : ℝ) ^ s)⁻¹ := by
      symm
      refine Finset.sum_fiberwise_of_maps_to ?_ _
      intro p hp
      simp only [Ple, P, D3, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      exact ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1.1, hp.2⟩
    rw [hgroup]
    have hinner : ∀ m ∈ Finset.Icc 1 N,
        ∑ p ∈ Ple.filter (fun p => p.1 * p.2 = m),
          chi4 p.1 * ((p.1 : ℝ) ^ s)⁻¹ * ((p.2 : ℝ) ^ s)⁻¹ =
        if IsMod1 m then ((m : ℝ) ^ s)⁻¹ else 0 := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hterm : ∀ p ∈ Ple.filter (fun p => p.1 * p.2 = m),
          chi4 p.1 * ((p.1 : ℝ) ^ s)⁻¹ * ((p.2 : ℝ) ^ s)⁻¹ =
          chi4 (m / p.2) * ((m : ℝ) ^ s)⁻¹ := by
        intro p hp
        simp only [Ple, P, D3, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        have hmul : p.1 * p.2 = m := hp.2
        have hdiv : m / p.2 = p.1 := by rw [← hmul, Nat.mul_div_cancel _ hp.1.1.2.1.1]
        rw [hdiv, mul_assoc, ← mul_inv, ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          ← Nat.cast_mul, hmul]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hbij : ∑ p ∈ Ple.filter (fun p => p.1 * p.2 = m), chi4 (m / p.2) =
          ∑ d ∈ m.divisors.filter (fun d => IsMod3 d ∧ Squarefree d), chi4 (m / d) := by
        refine Finset.sum_nbij (fun p => p.2) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Ple, P, D3, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
            Nat.mem_divisors] at hp ⊢
          exact ⟨⟨⟨p.1, by rw [mul_comm, hp.2]⟩, by omega⟩, hp.1.1.2.2⟩
        · intro p₁ hp₁ p₂ hp₂ h
          have hp₁' := Finset.mem_coe.mp hp₁
          have hp₂' := Finset.mem_coe.mp hp₂
          simp only [Ple, P, D3, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp₁' hp₂'
          have hdpos : 0 < p₁.2 := hp₁'.1.1.2.1.1
          dsimp at h
          have h1 : p₁.1 * p₁.2 = p₂.1 * p₁.2 := by rw [hp₁'.2, ← hp₂'.2, h]
          exact Prod.ext (Nat.eq_of_mul_eq_mul_right hdpos h1) h
        · intro d hd
          have hd' := Finset.mem_coe.mp hd
          simp only [Finset.mem_filter, Nat.mem_divisors] at hd'
          refine ⟨(m / d, d), Finset.mem_coe.mpr ?_, rfl⟩
          simp only [Ple, P, D3, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          have hdm : m / d * d = m := Nat.div_mul_cancel hd'.1.1
          have hd0 : 0 < d := hd'.2.1.1
          have hq0 : 0 < m / d := by
            rcases Nat.eq_zero_or_pos (m / d) with h0 | hpos
            · rw [h0, zero_mul] at hdm; omega
            · exact hpos
          have hdN : d ≤ N := (Nat.le_of_dvd (by omega) hd'.1.1).trans hm.2
          have hqN : m / d ≤ N := (Nat.div_le_self m d).trans hm.2
          exact ⟨⟨⟨⟨hq0, hqN⟩, ⟨⟨hd0, hdN⟩, hd'.2⟩⟩, by rw [hdm]; exact hm.2⟩, hdm⟩
        · intro _ _; rfl
      rw [hbij, sum_chi4_div_sqfree_mod3 m (by omega)]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hinner]
    unfold T1
    rw [Finset.sum_filter]
  have hT1_mono : T1 z s ≤ T1 N s := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
    exact ⟨⟨hb.1.1, hb.1.2.trans hzN⟩, hb.2⟩
  -- 3. Bound |sum over Pgt|
  have hPgt_bound : |∑ p ∈ Pgt, chi4 p.1 * ((p.1 : ℝ) ^ s)⁻¹ * ((p.2 : ℝ) ^ s)⁻¹| ≤
      2 * (1 + 1 / (s - 1)) * (((Nat.sqrt N : ℕ) : ℝ) ^ (1 - s) / (s - 1)) := by
    let M := Nat.sqrt N
    have hM1 : 1 ≤ M := Nat.le_sqrt.mpr (by omega)
    let Q1 := (Finset.Icc (M + 1) N) ×ˢ (Finset.Icc 1 N)
    let Q2 := (Finset.Icc 1 N) ×ˢ (Finset.Icc (M + 1) N)
    have hsub : Pgt ⊆ Q1 ∪ Q2 := by
      intro p hp
      simp only [Pgt, P, D3, Q1, Q2, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc] at hp ⊢
      by_cases h1 : M + 1 ≤ p.1
      · exact Or.inl ⟨⟨h1, hp.1.1.2⟩, hp.1.2.1⟩
      · right
        refine ⟨hp.1.1, ?_, hp.1.2.1.2⟩
        by_contra h2
        have hp1 : p.1 ≤ M := by omega
        have hp2 : p.2 ≤ M := by omega
        have hmul : p.1 * p.2 ≤ M * M := Nat.mul_le_mul hp1 hp2
        have hsq : M * M ≤ N := Nat.sqrt_le N
        omega
    have h1 : |∑ p ∈ Pgt, chi4 p.1 * ((p.1 : ℝ) ^ s)⁻¹ * ((p.2 : ℝ) ^ s)⁻¹| ≤
        ∑ p ∈ Pgt, ((p.1 : ℝ) ^ s)⁻¹ * ((p.2 : ℝ) ^ s)⁻¹ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((p.1 : ℝ) ^ s)⁻¹),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((p.2 : ℝ) ^ s)⁻¹)]
      have hc := abs_chi4_le_one p.1
      have hpos : (0 : ℝ) ≤ ((p.1 : ℝ) ^ s)⁻¹ * ((p.2 : ℝ) ^ s)⁻¹ := by positivity
      nlinarith
    have h2 : ∑ p ∈ Pgt, ((p.1 : ℝ) ^ s)⁻¹ * ((p.2 : ℝ) ^ s)⁻¹ ≤
        (∑ p ∈ Q1, ((p.1 : ℝ) ^ s)⁻¹ * ((p.2 : ℝ) ^ s)⁻¹) +
        (∑ p ∈ Q2, ((p.1 : ℝ) ^ s)⁻¹ * ((p.2 : ℝ) ^ s)⁻¹) := by
      have hu := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun p : ℕ × ℕ => ((p.1 : ℝ) ^ s)⁻¹ * ((p.2 : ℝ) ^ s)⁻¹) (fun _ _ _ => by positivity)
      have hinter : 0 ≤ ∑ p ∈ Q1 ∩ Q2, ((p.1 : ℝ) ^ s)⁻¹ * ((p.2 : ℝ) ^ s)⁻¹ :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hsplit := Finset.sum_union_inter (s₁ := Q1) (s₂ := Q2)
        (f := fun p : ℕ × ℕ => ((p.1 : ℝ) ^ s)⁻¹ * ((p.2 : ℝ) ^ s)⁻¹)
      linarith
    have hQ1 : ∑ p ∈ Q1, ((p.1 : ℝ) ^ s)⁻¹ * ((p.2 : ℝ) ^ s)⁻¹ ≤
        (1 + 1 / (s - 1)) * (((M : ℕ) : ℝ) ^ (1 - s) / (s - 1)) := by
      unfold Q1
      rw [Finset.sum_product]
      dsimp only
      rw [← Finset.sum_mul_sum, mul_comm]
      exact mul_le_mul (sum_rpow_neg_le hs N) (sum_rpow_neg_tail hs M N hM1)
        (Finset.sum_nonneg fun _ _ => by positivity) (by have h1 : 0 < s - 1 := by { linarith }; positivity)
    have hQ2 : ∑ p ∈ Q2, ((p.1 : ℝ) ^ s)⁻¹ * ((p.2 : ℝ) ^ s)⁻¹ ≤
        (1 + 1 / (s - 1)) * (((M : ℕ) : ℝ) ^ (1 - s) / (s - 1)) := by
      unfold Q2
      rw [Finset.sum_product]
      dsimp only
      rw [← Finset.sum_mul_sum]
      exact mul_le_mul (sum_rpow_neg_le hs N) (sum_rpow_neg_tail hs M N hM1)
        (Finset.sum_nonneg fun _ _ => by positivity) (by have h1 : 0 < s - 1 := by { linarith }; positivity)
    linarith
  have hneg := neg_le_of_abs_le hPgt_bound
  linarith

private lemma T1_sq_le {s : ℝ} (hs : 1 < s) (z : ℕ) :
    (T1 z s) ^ 2 ≤ 1 + 1 / (s - 1) := by
  have hs1 : 0 < s - 1 := by linarith
  have hT1_nn : 0 ≤ T1 z s := T1_nonneg z s
  -- For every N ≥ max z 1, T1(z,s)^2 ≤ (1 + 1/(s-1)) + T1(z,s) * err(N), and err(N) → 0.
  by_contra hlt
  have hpos : 0 < (T1 z s) ^ 2 - (1 + 1 / (s - 1)) := by linarith
  set δ := (T1 z s) ^ 2 - (1 + 1 / (s - 1))
  set C := T1 z s * (2 * (1 + 1 / (s - 1)) / (s - 1)) + 1
  have hC : 0 < C := by positivity
  -- Choose M large enough that M^(1 - s) < δ / C, i.e., M^(s - 1) > C / δ
  -- Since x^(s-1) → ∞, take M = Nat.ceil ((C / δ + 1) ^ (1 / (s - 1))) + z + 1
  let M : ℕ := Nat.ceil ((C / δ + 1) ^ (1 / (s - 1))) + z + 1
  let N : ℕ := M * M
  have hM1 : 1 ≤ M := by omega
  have hzN : z ≤ N := by
    calc z ≤ M := by omega
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * M := Nat.mul_le_mul_left M hM1
  have hN1 : 1 ≤ N := Nat.mul_pos hM1 hM1
  have hsqrtN : Nat.sqrt N = M := Nat.sqrt_eq M
  have h1 := T1_le_T3_add_err hs hzN hN1
  have h2 := T1_mul_T3_le hs z N
  rw [hsqrtN] at h1
  have hsq : (T1 z s) ^ 2 ≤ (1 + 1 / (s - 1)) +
      T1 z s * (2 * (1 + 1 / (s - 1)) * ((M : ℝ) ^ (1 - s) / (s - 1))) := by
    have hm := mul_le_mul_of_nonneg_left h1 hT1_nn
    nlinarith
  have hM_gt : (C / δ + 1) ^ (1 / (s - 1)) < (M : ℝ) := by
    have hceil : (C / δ + 1) ^ (1 / (s - 1)) ≤ (Nat.ceil ((C / δ + 1) ^ (1 / (s - 1))) : ℝ) :=
      Nat.le_ceil _
    have hMcast : (Nat.ceil ((C / δ + 1) ^ (1 / (s - 1))) : ℝ) + 1 ≤ (M : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil ((C / δ + 1) ^ (1 / (s - 1))) + 1 ≤ M)
    linarith
  have hM_rpow : C / δ + 1 < (M : ℝ) ^ (s - 1) := by
    have hbase : 0 ≤ C / δ + 1 := by positivity
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hbase _) hM_gt hs1
    rw [← Real.rpow_mul hbase, one_div_mul_cancel hs1.ne', Real.rpow_one] at hpow
    exact hpow
  have hM_neg : (M : ℝ) ^ (1 - s) < δ / C := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have h1s : (1 : ℝ) - s = -(s - 1) := by ring
    rw [h1s, Real.rpow_neg hMpos.le]
    have hlt2 : C / δ < (M : ℝ) ^ (s - 1) := by linarith
    have hinv := inv_strictAnti₀ (by positivity : (0 : ℝ) < C / δ) hlt2
    rwa [inv_div] at hinv
  have herr_lt : T1 z s * (2 * (1 + 1 / (s - 1)) * ((M : ℝ) ^ (1 - s) / (s - 1))) < δ := by
    have heq : T1 z s * (2 * (1 + 1 / (s - 1)) * ((M : ℝ) ^ (1 - s) / (s - 1))) =
        (T1 z s * (2 * (1 + 1 / (s - 1)) / (s - 1))) * (M : ℝ) ^ (1 - s) := by ring
    rw [heq]
    have hC1 : T1 z s * (2 * (1 + 1 / (s - 1)) / (s - 1)) < C := by linarith
    have hMnn : 0 ≤ (M : ℝ) ^ (1 - s) := Real.rpow_nonneg (Nat.cast_nonneg M) _
    calc (T1 z s * (2 * (1 + 1 / (s - 1)) / (s - 1))) * (M : ℝ) ^ (1 - s)
        ≤ C * (M : ℝ) ^ (1 - s) := mul_le_mul_of_nonneg_right hC1.le hMnn
      _ < C * (δ / C) := mul_lt_mul_of_pos_left hM_neg hC
      _ = δ := mul_div_cancel₀ δ hC.ne'
  linarith

private noncomputable def B1 (z : ℕ) : ℝ :=
  ∑ b ∈ (Finset.Icc 1 z).filter IsMod1, (b : ℝ)⁻¹

private noncomputable def A3 (z : ℕ) : ℝ :=
  ∑ a ∈ (Finset.Icc 1 z).filter IsMod3, (a : ℝ)⁻¹

private noncomputable def G3 (z : ℕ) : ℝ :=
  ∑ d ∈ D3 z, (Nat.totient d : ℝ)⁻¹

private lemma B1_le {z : ℕ} (hz : 3 ≤ z) :
    B1 z ≤ Real.exp 1 * Real.sqrt (1 + Real.log (z : ℝ)) := by
  have hzpos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlog_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  let s : ℝ := 1 + 1 / Real.log (z : ℝ)
  have hs : 1 < s := by dsimp [s]; linarith [div_pos one_pos hlog_pos]
  have hs1 : s - 1 = 1 / Real.log (z : ℝ) := by dsimp [s]; ring
  have hB1_le : B1 z ≤ Real.exp 1 * T1 z s := by
    unfold B1 T1
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hbz : (b : ℝ) ≤ (z : ℝ) := by exact_mod_cast hb.1.2
    have hpow : (b : ℝ) ^ (1 / Real.log (z : ℝ)) ≤ Real.exp 1 := by
      calc (b : ℝ) ^ (1 / Real.log (z : ℝ))
          ≤ (z : ℝ) ^ (1 / Real.log (z : ℝ)) :=
            Real.rpow_le_rpow hbpos.le hbz (by positivity)
        _ = Real.exp (Real.log (z : ℝ) * (1 / Real.log (z : ℝ))) := by
            rw [Real.rpow_def_of_pos hzpos]
        _ = Real.exp 1 := by rw [mul_one_div_cancel hlog_pos.ne']
    have hsplit : (b : ℝ) ^ s = (b : ℝ) * (b : ℝ) ^ (1 / Real.log (z : ℝ)) := by
      dsimp [s]
      rw [Real.rpow_add hbpos, Real.rpow_one]
    rw [hsplit, mul_inv]
    have hbpow_pos : 0 < (b : ℝ) ^ (1 / Real.log (z : ℝ)) := Real.rpow_pos_of_pos hbpos _
    have h1 : (1 : ℝ) ≤ Real.exp 1 * ((b : ℝ) ^ (1 / Real.log (z : ℝ)))⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div hbpow_pos]
      exact hpow
    calc (b : ℝ)⁻¹ = (b : ℝ)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (b : ℝ)⁻¹ * (Real.exp 1 * ((b : ℝ) ^ (1 / Real.log (z : ℝ)))⁻¹) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Real.exp 1 * ((b : ℝ)⁻¹ * ((b : ℝ) ^ (1 / Real.log (z : ℝ)))⁻¹) := by ring
  have hT1_le : T1 z s ≤ Real.sqrt (1 + Real.log (z : ℝ)) := by
    have hsq := T1_sq_le hs z
    rw [hs1, one_div_one_div] at hsq
    calc T1 z s = Real.sqrt ((T1 z s) ^ 2) := (Real.sqrt_sq (T1_nonneg z s)).symm
      _ ≤ Real.sqrt (1 + Real.log (z : ℝ)) := Real.sqrt_le_sqrt hsq
  exact hB1_le.trans (mul_le_mul_of_nonneg_left hT1_le (Real.exp_pos 1).le)

private lemma sum_odd_inv_ge_half_log (z : ℕ) (hz : 1 ≤ z) :
    (1 / 2 : ℝ) * Real.log (z : ℝ) ≤
      ∑ n ∈ (Finset.Icc 1 z).filter (fun n => n % 2 = 1), (n : ℝ)⁻¹ := by
  let K : ℕ := (z - 1) / 2
  have hsub : (Finset.range (K + 1)).image (fun k => 2 * k + 1) ⊆
      (Finset.Icc 1 z).filter (fun n => n % 2 = 1) := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_range] at hk
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have h1 : ∑ k ∈ Finset.range (K + 1), ((2 * k + 1 : ℕ) : ℝ)⁻¹ ≤
      ∑ n ∈ (Finset.Icc 1 z).filter (fun n => n % 2 = 1), (n : ℝ)⁻¹ := by
    rw [← Finset.sum_image (f := fun n : ℕ => (n : ℝ)⁻¹)
      (g := fun k => 2 * k + 1) (fun a _ b _ h => by dsimp at h; omega)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h2 : (1 / 2 : ℝ) * Real.log ((2 * K + 3 : ℕ) : ℝ) ≤
      ∑ k ∈ Finset.range (K + 1), ((2 * k + 1 : ℕ) : ℝ)⁻¹ := by
    have htele : ∀ k : ℕ,
        (1 / 2 : ℝ) * (Real.log ((2 * (k + 1) + 1 : ℕ) : ℝ) - Real.log ((2 * k + 1 : ℕ) : ℝ)) ≤
        ((2 * k + 1 : ℕ) : ℝ)⁻¹ := by
      intro k
      have hp1 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
      have hp2 : (0 : ℝ) < ((2 * (k + 1) + 1 : ℕ) : ℝ) := by positivity
      rw [← Real.log_div hp2.ne' hp1.ne']
      have hlog := Real.log_le_sub_one_of_pos (div_pos hp2 hp1)
      have heq : ((2 * (k + 1) + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) - 1 =
          2 / ((2 * k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      rw [heq] at hlog
      have hhalf : (1 / 2 : ℝ) * (2 / ((2 * k + 1 : ℕ) : ℝ)) = ((2 * k + 1 : ℕ) : ℝ)⁻¹ := by ring
      linarith
    have hsum := Finset.sum_le_sum (s := Finset.range (K + 1)) fun k _ => htele k
    rw [← Finset.mul_sum] at hsum
    have htel : ∑ k ∈ Finset.range (K + 1),
        (Real.log ((2 * (k + 1) + 1 : ℕ) : ℝ) - Real.log ((2 * k + 1 : ℕ) : ℝ)) =
        Real.log ((2 * K + 3 : ℕ) : ℝ) := by
      have h := Finset.sum_range_sub (fun k => Real.log ((2 * k + 1 : ℕ) : ℝ)) (K + 1)
      simp only [Nat.mul_zero, zero_add, Nat.cast_one, Real.log_one, sub_zero] at h
      have heq : 2 * (K + 1) + 1 = 2 * K + 3 := by omega
      rwa [heq] at h
    rwa [htel] at hsum
  have hzle : (z : ℝ) ≤ ((2 * K + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : z ≤ 2 * K + 3)
  have hlogle : Real.log (z : ℝ) ≤ Real.log ((2 * K + 3 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < z)) hzle
  linarith

private lemma A3_mul_B1_ge (z : ℕ) (hz : 1 ≤ z) :
    (1 / 2 : ℝ) * Real.log (z : ℝ) ≤ A3 z * B1 z := by
  refine (sum_odd_inv_ge_half_log z hz).trans ?_
  unfold A3 B1
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  let S := ((Finset.Icc 1 z).filter IsMod3) ×ˢ ((Finset.Icc 1 z).filter IsMod1)
  have hterm : ∀ p ∈ S, (p.1 : ℝ)⁻¹ * (p.2 : ℝ)⁻¹ = ((p.1 * p.2 : ℕ) : ℝ)⁻¹ := by
    intro p _; rw [Nat.cast_mul, mul_inv]
  rw [Finset.sum_congr rfl hterm]
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (S : Set (ℕ × ℕ)) := by
    intro p hp q hq h
    simp only [S, Finset.mem_coe, Finset.mem_product, Finset.mem_filter] at hp hq
    have ⟨h2, h1⟩ := odd_factor_unique hp.2.2 hp.1.2 hq.2.2 hq.1.2 (by linarith)
    exact Prod.ext h1 h2
  rw [← Finset.sum_image (f := fun m : ℕ => (m : ℝ)⁻¹) (fun p hp q hq h => hinj hp hq h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn
  obtain ⟨a, b, ha, hb, rfl⟩ := odd_factor_mod1_mod3 (by omega) hn.2
  refine Finset.mem_image.mpr ⟨(b, a), ?_, mul_comm b a⟩
  simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
  have ha_le : a ≤ z := (Nat.le_mul_of_pos_right a hb.1).trans hn.1.2
  have hb_le : b ≤ z := (Nat.le_mul_of_pos_left b ha.1).trans hn.1.2
  exact ⟨⟨⟨hb.1, hb_le⟩, hb⟩, ⟨⟨ha.1, ha_le⟩, ha⟩⟩

/-- For any squarefree `d ≥ 1`, `1 / φ(d)` bounds the sum of `1 / a` over all `1 ≤ a ≤ z`
having the exact same prime factors as `d`. -/
private lemma sum_inv_same_primeFactors_le_totient_inv (z d : ℕ) (hd0 : 0 < d) (hsq : Squarefree d) :
    ∑ a ∈ (Finset.Icc 1 z).filter (fun a => a.primeFactors = d.primeFactors), (a : ℝ)⁻¹ ≤
      (Nat.totient d : ℝ)⁻¹ := by
  -- Induction on the cardinality of d.primeFactors (or strong induction on d)
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    by_cases hd1 : d = 1
    · subst hd1
      have hsub : (Finset.Icc 1 z).filter (fun a => a.primeFactors = (1 : ℕ).primeFactors) ⊆ {1} := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.primeFactors_one,
          Finset.mem_singleton] at ha ⊢
        by_contra ha1
        obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd ha1
        have : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, by omega⟩
        rw [ha.2] at this
        exact absurd this (Finset.notMem_empty p)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (by simp)
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      obtain ⟨d', rfl⟩ := hpd
      have hd'0 : 0 < d' := by
        rcases Nat.eq_zero_or_pos d' with rfl | h
        · simp at hd0
        · exact h
      have hd'lt : d' < p * d' := lt_mul_of_one_lt_left hd'0 hp.one_lt
      have hsq' : Squarefree d' := hsq.squarefree_of_dvd (dvd_mul_left d' p)
      have hnd : ¬ p ∣ d' := by
        intro h
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq p (Nat.mul_dvd_mul_left p h)))
      have hcop : Nat.Coprime p d' := hp.coprime_iff_not_dvd.mpr hnd
      have htot : Nat.totient (p * d') = (p - 1) * Nat.totient d' := by
        rw [Nat.totient_mul hcop, Nat.totient_prime hp]
      -- Every a ∈ Icc 1 z with a.primeFactors = (p * d').primeFactors writes uniquely as p^k * b
      -- with 1 ≤ k ≤ z, 1 ≤ b ≤ z, b.primeFactors = d'.primeFactors.
      let F := (Finset.Icc 1 z).filter (fun a => a.primeFactors = (p * d').primeFactors)
      let B := (Finset.Icc 1 z).filter (fun b => b.primeFactors = d'.primeFactors)
      have hsub : F ⊆ ((Finset.Icc 1 z) ×ˢ B).image (fun q => p ^ q.1 * q.2) := by
        intro a ha
        simp only [F, Finset.mem_filter, Finset.mem_Icc] at ha
        let k := a.factorization p
        let b := a / p ^ k
        have hpa : p ∣ a := by
          have hp_mem : p ∈ (p * d').primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p d', hd0.ne'⟩
          rw [← ha.2] at hp_mem
          exact (Nat.mem_primeFactors.mp hp_mem).2.1
        have hkpos : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpa
        have hpk_dvd : p ^ k ∣ a := Nat.ordProj_dvd a p
        have hmul : p ^ k * b = a := Nat.mul_div_cancel' hpk_dvd
        have hk_le : k ≤ z := by
          have : k < p ^ k := Nat.lt_pow_self hp.one_lt
          have : p ^ k ≤ a := Nat.le_of_dvd (by omega) hpk_dvd
          omega
        have hbpos : 1 ≤ b := by
          rcases Nat.eq_zero_or_pos b with hb0 | hbpos
          · rw [hb0, mul_zero] at hmul; omega
          · exact hbpos
        have hb_le : b ≤ z := (Nat.div_le_self a _).trans ha.1.2
        have hpnb : ¬ p ∣ b := Nat.not_dvd_ordCompl hp (by omega)
        have hb_pf : b.primeFactors = d'.primeFactors := by
          ext q
          simp only [Nat.mem_primeFactors]
          constructor
          · rintro ⟨hq, hqb, _⟩
            have hqa : q ∣ a := hqb.trans (by rw [← hmul]; exact dvd_mul_left b _)
            have hq_mem : q ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqa, by omega⟩
            rw [ha.2, Nat.mem_primeFactors] at hq_mem
            have hqne : q ≠ p := fun h => hpnb (h ▸ hqb)
            rcases hq.dvd_mul.mp hq_mem.2.1 with hqp | hqd'
            · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp) hqne
            · exact ⟨hq, hqd', hd'0.ne'⟩
          · rintro ⟨hq, hqd', _⟩
            have hqne : q ≠ p := fun h => hnd (h ▸ hqd')
            have hq_mem : q ∈ (p * d').primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hq, hqd'.trans (dvd_mul_left d' p), hd0.ne'⟩
            rw [← ha.2, Nat.mem_primeFactors] at hq_mem
            have hq_mul : q ∣ p ^ k * b := hmul.symm ▸ hq_mem.2.1
            rcases hq.dvd_mul.mp hq_mul with hqpk | hqb
            · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqpk)) hqne
            · exact ⟨hq, hqb, by omega⟩
        exact Finset.mem_image.mpr ⟨(k, b), Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hkpos, hk_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hbpos, hb_le⟩, hb_pf⟩⟩, hmul⟩
      have h1 : ∑ a ∈ F, (a : ℝ)⁻¹ ≤
          (∑ k ∈ Finset.Icc 1 z, ((p : ℝ) ^ k)⁻¹) * (∑ b ∈ B, (b : ℝ)⁻¹) := by
        calc ∑ a ∈ F, (a : ℝ)⁻¹
            ≤ ∑ a ∈ ((Finset.Icc 1 z) ×ˢ B).image (fun q : ℕ × ℕ => p ^ q.1 * q.2), (a : ℝ)⁻¹ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ ≤ ∑ q ∈ (Finset.Icc 1 z) ×ˢ B, ((p ^ q.1 * q.2 : ℕ) : ℝ)⁻¹ :=
              Finset.sum_image_le_of_nonneg (f := fun a : ℕ => (a : ℝ)⁻¹) (fun _ _ => by positivity)
          _ = ∑ q ∈ (Finset.Icc 1 z) ×ˢ B, ((p : ℝ) ^ q.1)⁻¹ * (q.2 : ℝ)⁻¹ := by
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [Nat.cast_mul, Nat.cast_pow, mul_inv]
          _ = (∑ k ∈ Finset.Icc 1 z, ((p : ℝ) ^ k)⁻¹) * (∑ b ∈ B, (b : ℝ)⁻¹) := by
              rw [Finset.sum_mul_sum, Finset.sum_product]
      have hgeom : ∑ k ∈ Finset.Icc 1 z, ((p : ℝ) ^ k)⁻¹ ≤ ((p - 1 : ℕ) : ℝ)⁻¹ := by
        have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have hsub1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub (by have := hp.two_le; omega)]; simp
        rw [hsub1]
        have hshift : ∑ k ∈ Finset.Icc 1 z, ((p : ℝ) ^ k)⁻¹ =
            (p : ℝ)⁻¹ * ∑ j ∈ Finset.range z, ((p : ℝ)⁻¹) ^ j := by
          rw [Finset.mul_sum]
          symm
          refine Finset.sum_nbij (fun j => j + 1) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
          · intro a _ b _ h; dsimp at h; omega
          · intro k hk
            have hk' := Finset.mem_Icc.mp (Finset.mem_coe.mp hk)
            exact ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
          · intro j _; rw [pow_succ', inv_pow, mul_inv]
        rw [hshift, geom_sum_eq (ne_of_lt (inv_lt_one_of_one_lt₀ hp_gt))]
        have hdenom : (p : ℝ)⁻¹ - 1 = -(((p : ℝ) - 1) / (p : ℝ)) := by field_simp; ring
        have hnum : ((p : ℝ)⁻¹) ^ z - 1 ≤ 0 := by
          have : ((p : ℝ)⁻¹) ^ z ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hp_gt.le)
          linarith
        have hgt0 : 0 < (p : ℝ) - 1 := by linarith
        have hle : (((p : ℝ)⁻¹) ^ z - 1) / ((p : ℝ)⁻¹ - 1) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
          rw [hdenom, div_neg]
          have hnn : (0 : ℝ) ≤ ((p : ℝ)⁻¹) ^ z := by positivity
          have : (1 - ((p : ℝ)⁻¹) ^ z) / (((p : ℝ) - 1) / (p : ℝ)) ≤ 1 / (((p : ℝ) - 1) / (p : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          have heq1 : -((((p : ℝ)⁻¹) ^ z - 1) / (((p : ℝ) - 1) / (p : ℝ))) =
              (1 - ((p : ℝ)⁻¹) ^ z) / (((p : ℝ) - 1) / (p : ℝ)) := by ring
          have heq2 : 1 / (((p : ℝ) - 1) / (p : ℝ)) = (p : ℝ) / ((p : ℝ) - 1) := by
            field_simp
          linarith
        calc (p : ℝ)⁻¹ * ((((p : ℝ)⁻¹) ^ z - 1) / ((p : ℝ)⁻¹ - 1))
            ≤ (p : ℝ)⁻¹ * ((p : ℝ) / ((p : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left hle (by positivity)
          _ = ((p : ℝ) - 1)⁻¹ := by field_simp
      have hrec := ih d' hd'lt hd'0 hsq'
      rw [htot, Nat.cast_mul, mul_inv]
      exact h1.trans (mul_le_mul hgeom hrec (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))

private lemma A3_le_G3 (z : ℕ) : A3 z ≤ G3 z := by
  unfold A3 G3
  -- Group a ∈ (Icc 1 z).filter IsMod3 by radical d = ∏ p ∈ a.primeFactors, p ∈ D3 z
  let rad : ℕ → ℕ := fun a => ∏ p ∈ a.primeFactors, p
  have hmaps : ∀ a ∈ (Finset.Icc 1 z).filter IsMod3, rad a ∈ D3 z := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha
    simp only [D3, Finset.mem_filter, Finset.mem_Icc]
    have hrad_dvd : rad a ∣ a := Nat.prod_primeFactors_dvd a
    have hrad_pos : 0 < rad a := Nat.pos_of_dvd_of_pos hrad_dvd ha.2.1
    have hrad_sq : Squarefree (rad a) := by
      refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hp2 => ?_
      -- p^2 ∣ ∏ q ∈ a.primeFactors, q is impossible since factors are distinct primes
      have hnd : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime) → ¬ p * p ∣ ∏ q ∈ s, q := by
        intro s hs
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.prod_empty]
          intro h; exact hp.ne_one (Nat.isUnit_iff.mp (isUnit_of_dvd_one ((dvd_mul_right p p).trans h)))
        | insert q s hqs ihs =>
          rw [Finset.prod_insert hqs]
          have hq : q.Prime := hs q (Finset.mem_insert_self q s)
          have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (Finset.mem_insert_of_mem hr)
          intro hdiv
          by_cases hqp : p = q
          · subst hqp
            have hps : p ∣ ∏ r ∈ s, r := (Nat.mul_dvd_mul_iff_left hp.pos).mp hdiv
            have hnd_single : ∀ t : Finset ℕ, (∀ r ∈ t, r.Prime) → p ∉ t → ¬ p ∣ ∏ r ∈ t, r := by
              intro t ht hpt
              induction t using Finset.induction_on with
              | empty =>
                simp only [Finset.prod_empty]
                intro h; exact hp.ne_one (Nat.dvd_one.mp h)
              | insert r t' hrt ih =>
                rw [Finset.prod_insert hrt]
                intro hdiv'
                have hr : r.Prime := ht r (Finset.mem_insert_self r t')
                rcases hp.dvd_mul.mp hdiv' with hpr | hpt'
                · exact hpt ((Nat.prime_dvd_prime_iff_eq hp hr).mp hpr ▸ Finset.mem_insert_self r t')
                · exact ih (fun x hx => ht x (Finset.mem_insert_of_mem hx))
                    (fun h => hpt (Finset.mem_insert_of_mem h)) hpt'
            exact hnd_single s hs' hqs hps
          · have hcop : Nat.Coprime (p * p) q :=
              ((Nat.coprime_primes hp hq).mpr hqp).mul_left ((Nat.coprime_primes hp hq).mpr hqp)
            exact ihs hs' (hcop.dvd_of_dvd_mul_left hdiv)
      exact hnd a.primeFactors (fun q hq => (Nat.mem_primeFactors.mp hq).1) hp2
    exact ⟨⟨hrad_pos, (Nat.le_of_dvd ha.2.1 hrad_dvd).trans ha.1.2⟩,
      isMod3_of_dvd ha.2 hrad_pos hrad_dvd, hrad_sq⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun d hd => ?_
  simp only [D3, Finset.mem_filter, Finset.mem_Icc] at hd
  have hsub : ((Finset.Icc 1 z).filter IsMod3).filter (fun a => rad a = d) ⊆
      (Finset.Icc 1 z).filter (fun a => a.primeFactors = d.primeFactors) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha ⊢
    refine ⟨ha.1.1, ?_⟩
    rw [← ha.2]
    ext p
    simp only [rad, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hpa, _⟩
      have hmem : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, by omega⟩
      exact ⟨hp, Finset.dvd_prod_of_mem _ hmem, (Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd a) ha.1.2.1).ne'⟩
    · rintro ⟨hp, hprad, _⟩
      exact ⟨hp, hprad.trans (Nat.prod_primeFactors_dvd a), by omega⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    (sum_inv_same_primeFactors_le_totient_inv z d hd.1.1 hd.2.2)

private lemma G3_ge_sqrt_log {z : ℕ} (hz : 3 ≤ z) :
    (1 / (4 * Real.exp 1)) * Real.sqrt (Real.log (z : ℝ)) ≤ G3 z := by
  have hlog_ge : 1 ≤ Real.log (z : ℝ) := by
    have he : Real.exp 1 ≤ (z : ℝ) := by
      have := Real.exp_one_lt_d9
      have hz3 : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (z : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  have hB1 := B1_le hz
  have hB1_pos : 0 < B1 z := by
    unfold B1
    have h1 : (1 : ℕ) ∈ (Finset.Icc 1 z).filter IsMod1 := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_refl 1, by omega⟩, isMod1_one⟩
    have hle : ((1 : ℕ) : ℝ)⁻¹ ≤ ∑ b ∈ (Finset.Icc 1 z).filter IsMod1, (b : ℝ)⁻¹ :=
      Finset.single_le_sum (f := fun b : ℕ => (b : ℝ)⁻¹) (fun _ _ => by positivity) h1
    linarith [show ((1 : ℕ) : ℝ)⁻¹ = 1 by simp]
  have hprod := A3_mul_B1_ge z (by omega)
  have hA3_ge : (1 / 2) * Real.log (z : ℝ) / (Real.exp 1 * Real.sqrt (1 + Real.log (z : ℝ))) ≤ A3 z := by
    rw [div_le_iff₀ (by positivity)]
    calc (1 / 2) * Real.log (z : ℝ) ≤ A3 z * B1 z := hprod
      _ ≤ A3 z * (Real.exp 1 * Real.sqrt (1 + Real.log (z : ℝ))) :=
          mul_le_mul_of_nonneg_left hB1 (Finset.sum_nonneg fun _ _ => by positivity)
  have hsqrt : Real.sqrt (1 + Real.log (z : ℝ)) ≤ 2 * Real.sqrt (Real.log (z : ℝ)) := by
    have : 1 + Real.log (z : ℝ) ≤ 4 * Real.log (z : ℝ) := by linarith
    calc Real.sqrt (1 + Real.log (z : ℝ))
        ≤ Real.sqrt (4 * Real.log (z : ℝ)) := Real.sqrt_le_sqrt this
      _ = Real.sqrt 4 * Real.sqrt (Real.log (z : ℝ)) := Real.sqrt_mul (by norm_num) _
      _ = 2 * Real.sqrt (Real.log (z : ℝ)) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : (1 / (4 * Real.exp 1)) * Real.sqrt (Real.log (z : ℝ)) ≤
      (1 / 2) * Real.log (z : ℝ) / (Real.exp 1 * Real.sqrt (1 + Real.log (z : ℝ))) := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : Real.sqrt (Real.log (z : ℝ)) * Real.sqrt (Real.log (z : ℝ)) = Real.log (z : ℝ) :=
      Real.mul_self_sqrt (by linarith)
    have hmul : Real.sqrt (Real.log (z : ℝ)) * Real.sqrt (1 + Real.log (z : ℝ)) ≤
        2 * Real.log (z : ℝ) := by
      calc Real.sqrt (Real.log (z : ℝ)) * Real.sqrt (1 + Real.log (z : ℝ))
          ≤ Real.sqrt (Real.log (z : ℝ)) * (2 * Real.sqrt (Real.log (z : ℝ))) :=
            mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
        _ = 2 * (Real.sqrt (Real.log (z : ℝ)) * Real.sqrt (Real.log (z : ℝ))) := by ring
        _ = 2 * Real.log (z : ℝ) := by rw [hsq]
    have hexp : 0 < Real.exp 1 := Real.exp_pos 1
    calc (1 / (4 * Real.exp 1)) * Real.sqrt (Real.log (z : ℝ)) *
          (Real.exp 1 * Real.sqrt (1 + Real.log (z : ℝ)))
        = (1 / 4) * (Real.sqrt (Real.log (z : ℝ)) * Real.sqrt (1 + Real.log (z : ℝ))) := by
          field_simp
      _ ≤ (1 / 4) * (2 * Real.log (z : ℝ)) := by linarith
      _ = (1 / 2) * Real.log (z : ℝ) := by ring
  exact h1.trans (hA3_ge.trans (A3_le_G3 z))

/-! ### Part 5: Selberg upper bound sieve -/

private lemma sum_divisors_totient_inv_of_squarefree {d : ℕ} (hd : 0 < d) (hsq : Squarefree d) :
    ∑ u ∈ d.divisors, (Nat.totient u : ℝ)⁻¹ = (d : ℝ) / (Nat.totient d : ℝ) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    by_cases hd1 : d = 1
    · subst hd1; simp
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      obtain ⟨d', rfl⟩ := hpd
      have hd'0 : 0 < d' := by
        rcases Nat.eq_zero_or_pos d' with rfl | h
        · simp at hd
        · exact h
      have hsq' : Squarefree d' := hsq.squarefree_of_dvd (dvd_mul_left d' p)
      have hnd : ¬ p ∣ d' := fun h => hp.ne_one (Nat.isUnit_iff.mp (hsq p (Nat.mul_dvd_mul_left p h)))
      have hcop : Nat.Coprime p d' := hp.coprime_iff_not_dvd.mpr hnd
      have hdiv : (p * d').divisors = d'.divisors ∪ d'.divisors.image (p * ·) := by
        ext u
        simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hu, _⟩
          by_cases hpu : p ∣ u
          · obtain ⟨v, rfl⟩ := hpu
            right
            exact ⟨v, ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp hu, hd'0.ne'⟩, rfl⟩
          · left
            exact ⟨(hp.coprime_iff_not_dvd.mpr hpu).symm.dvd_of_dvd_mul_left hu, hd'0.ne'⟩
        · rintro (⟨hu, _⟩ | ⟨v, ⟨hv, _⟩, rfl⟩)
          · exact ⟨hu.trans (dvd_mul_left d' p), hd.ne'⟩
          · exact ⟨Nat.mul_dvd_mul_left p hv, hd.ne'⟩
      have hdisj : Disjoint d'.divisors (d'.divisors.image (p * ·)) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu2
        exact hnd ((dvd_mul_right p v).trans (Nat.mem_divisors.mp hu1).1)
      rw [hdiv, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
      have hterm : ∀ v ∈ d'.divisors, (Nat.totient (p * v) : ℝ)⁻¹ =
          ((p - 1 : ℕ) : ℝ)⁻¹ * (Nat.totient v : ℝ)⁻¹ := by
        intro v hv
        have hvd' : v ∣ d' := (Nat.mem_divisors.mp hv).1
        have hcv : Nat.Coprime p v := hcop.coprime_dvd_right hvd'
        rw [Nat.totient_mul hcv, Nat.totient_prime hp, Nat.cast_mul, mul_inv]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hih := ih d' (lt_mul_of_one_lt_left hd'0 hp.one_lt) hd'0 hsq'
      rw [hih, Nat.totient_mul hcop, Nat.totient_prime hp]
      have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by have := hp.two_le; omega)]; simp
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        linarith
      have htot_pos : (0 : ℝ) < (Nat.totient d' : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hd'0
      rw [Nat.cast_mul, Nat.cast_mul, hp1]
      field_simp
      ring

private lemma G3_pos {z : ℕ} (hz : 1 ≤ z) : 0 < G3 z := by
  unfold G3
  have h1 : (1 : ℕ) ∈ D3 z := by
    simp only [D3, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_refl 1, hz⟩, isMod3_one, squarefree_one⟩
  have hle : (Nat.totient 1 : ℝ)⁻¹ ≤ ∑ d ∈ D3 z, (Nat.totient d : ℝ)⁻¹ :=
    Finset.single_le_sum (f := fun d : ℕ => (Nat.totient d : ℝ)⁻¹) (fun _ _ => by positivity) h1
  simp only [Nat.totient_one, Nat.cast_one, inv_one] at hle
  linarith

private noncomputable def selbergLam (z d : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (d : ℝ) / G3 z *
    ∑ r ∈ (D3 z).filter (d ∣ ·), (Nat.totient r : ℝ)⁻¹

private lemma selbergLam_one {z : ℕ} (hz : 1 ≤ z) : selbergLam z 1 = 1 := by
  unfold selbergLam
  have hfilt : (D3 z).filter (1 ∣ ·) = D3 z := by
    ext r; simp
  rw [hfilt, show (∑ r ∈ D3 z, (Nat.totient r : ℝ)⁻¹) = G3 z from rfl]
  simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.cast_one, mul_one]
  exact div_mul_cancel₀ 1 (G3_pos hz).ne'

private lemma abs_selbergLam_le_one {z d : ℕ} (hz : 1 ≤ z) (hd : d ∈ D3 z) :
    |selbergLam z d| ≤ 1 := by
  unfold selbergLam
  have hGpos : 0 < G3 z := G3_pos hz
  simp only [D3, Finset.mem_filter, Finset.mem_Icc] at hd
  have hmu : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by
    have hsq := hd.2.2
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, abs_pow, abs_neg, abs_one, one_pow, le_refl]
  have hsum_nn : 0 ≤ ∑ r ∈ (D3 z).filter (d ∣ ·), (Nat.totient r : ℝ)⁻¹ :=
    Finset.sum_nonneg fun _ _ => by positivity
  rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d), abs_of_pos hGpos,
    abs_of_nonneg hsum_nn]
  -- Show d * ∑_{r ∈ D3 z, d ∣ r} 1/φ(r) ≤ G3 z
  have hbound : (d : ℝ) * ∑ r ∈ (D3 z).filter (d ∣ ·), (Nat.totient r : ℝ)⁻¹ ≤ G3 z := by
    -- Biject r = d * t with t ∈ D3 (z / d), Coprime t d
    let T := (D3 (z / d)).filter (fun t => Nat.Coprime t d)
    have hbij : ∑ r ∈ (D3 z).filter (d ∣ ·), (Nat.totient r : ℝ)⁻¹ =
        (Nat.totient d : ℝ)⁻¹ * ∑ t ∈ T, (Nat.totient t : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_nbij (fun t => d * t) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [T, D3, Finset.mem_filter, Finset.mem_Icc] at ht ⊢
        refine ⟨⟨⟨Nat.mul_pos hd.1.1 ht.1.1.1, ?_⟩, isMod3_mul hd.2.1 ht.1.2.1, ?_⟩, dvd_mul_right d t⟩
        · exact (Nat.mul_le_mul_left d ht.1.1.2).trans (Nat.mul_div_le z d)
        · exact (Nat.squarefree_mul ht.2.symm).mpr ⟨hd.2.2, ht.1.2.2⟩
      · intro t₁ _ t₂ _ h; exact Nat.eq_of_mul_eq_mul_left hd.1.1 h
      · intro r hr
        have hr' := Finset.mem_coe.mp hr
        simp only [D3, Finset.mem_filter, Finset.mem_Icc] at hr'
        obtain ⟨t, rfl⟩ := hr'.2
        refine ⟨t, Finset.mem_coe.mpr ?_, rfl⟩
        simp only [T, D3, Finset.mem_filter, Finset.mem_Icc]
        have ht0 : 0 < t := by
          rcases Nat.eq_zero_or_pos t with rfl | h
          · simp at hr'
          · exact h
        have ht_le : t ≤ z / d := (Nat.le_div_iff_mul_le hd.1.1).mpr (by rw [mul_comm]; exact hr'.1.1.2)
        have hcop : Nat.Coprime t d := by
          refine Nat.coprime_of_dvd' fun p hp hpt hpd => ?_
          exact absurd (Nat.isUnit_iff.mp (hr'.1.2.2 p (Nat.mul_dvd_mul hpd hpt))) hp.ne_one
        exact ⟨⟨⟨ht0, ht_le⟩, isMod3_of_dvd hr'.1.2.1 ht0 (dvd_mul_left t d),
          hr'.1.2.2.squarefree_of_dvd (dvd_mul_left t d)⟩, hcop⟩
      · intro t ht
        simp only [T, Finset.mem_filter] at ht
        rw [Nat.totient_mul ht.2.symm, Nat.cast_mul, mul_inv]
    rw [hbij, ← mul_assoc, ← div_eq_mul_inv, ← sum_divisors_totient_inv_of_squarefree hd.1.1 hd.2.2,
      Finset.sum_mul_sum, ← Finset.sum_product']
    have hterm : ∀ p ∈ d.divisors ×ˢ T,
        (Nat.totient p.1 : ℝ)⁻¹ * (Nat.totient p.2 : ℝ)⁻¹ =
        (Nat.totient (p.1 * p.2) : ℝ)⁻¹ := by
      intro p hp
      simp only [T, Finset.mem_product, Nat.mem_divisors, Finset.mem_filter] at hp
      have hcop : Nat.Coprime p.1 p.2 := (hp.2.2.coprime_dvd_right hp.1.1).symm
      rw [Nat.totient_mul hcop, Nat.cast_mul, mul_inv]
    rw [Finset.sum_congr rfl hterm]
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ((d.divisors ×ˢ T : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro p hp q hq heq
      simp only [T, Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Finset.mem_filter] at hp hq
      have hcp : Nat.Coprime p.2 d := hp.2.2
      have hcq : Nat.Coprime q.2 d := hq.2.2
      have h1 : p.1 ∣ q.1 := (hcq.coprime_dvd_right hp.1.1).symm.dvd_of_dvd_mul_right ⟨p.2, heq.symm⟩
      have h2 : q.1 ∣ p.1 := (hcp.coprime_dvd_right hq.1.1).symm.dvd_of_dvd_mul_right ⟨q.2, heq⟩
      have hu : p.1 = q.1 := Nat.dvd_antisymm h1 h2
      have hp1_pos : 0 < p.1 := Nat.pos_of_dvd_of_pos hp.1.1 hd.1.1
      dsimp at heq
      exact Prod.ext hu (Nat.eq_of_mul_eq_mul_left hp1_pos (by rwa [← hu] at heq))
    rw [← Finset.sum_image (f := fun m : ℕ => (Nat.totient m : ℝ)⁻¹) (fun p hp q hq h => hinj hp hq h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro m hm
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    simp only [T, D3, Finset.mem_product, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    have hu0 : 0 < p.1 := Nat.pos_of_dvd_of_pos hp.1.1 hd.1.1
    have hu_le : p.1 ≤ d := Nat.le_of_dvd hd.1.1 hp.1.1
    have hcop : Nat.Coprime p.1 p.2 := (hp.2.2.coprime_dvd_right hp.1.1).symm
    exact ⟨⟨Nat.mul_pos hu0 hp.2.1.1.1,
      (Nat.mul_le_mul hu_le hp.2.1.1.2).trans (Nat.mul_div_le z d)⟩,
      isMod3_mul (isMod3_of_dvd hd.2.1 hu0 hp.1.1) hp.2.1.2.1,
      (Nat.squarefree_mul hcop).mpr ⟨hd.2.2.squarefree_of_dvd hp.1.1, hp.2.1.2.2⟩⟩
  calc |((ArithmeticFunction.moebius d : ℤ) : ℝ)| * (d : ℝ) / G3 z *
        ∑ r ∈ (D3 z).filter (d ∣ ·), (Nat.totient r : ℝ)⁻¹
      ≤ 1 * (d : ℝ) / G3 z * ∑ r ∈ (D3 z).filter (d ∣ ·), (Nat.totient r : ℝ)⁻¹ := by
        gcongr
    _ = ((d : ℝ) * ∑ r ∈ (D3 z).filter (d ∣ ·), (Nat.totient r : ℝ)⁻¹) / G3 z := by ring
    _ ≤ G3 z / G3 z := div_le_div_of_nonneg_right hbound hGpos.le
    _ = 1 := div_self hGpos.ne'

private lemma sum_moebius_divisors_between {k r : ℕ} (hkr : k ∣ r) (hr : 0 < r) (hsq : Squarefree r) :
    ∑ d ∈ r.divisors.filter (k ∣ ·), ((ArithmeticFunction.moebius d : ℤ) : ℝ) =
      if r = k then ((ArithmeticFunction.moebius k : ℤ) : ℝ) else 0 := by
  obtain ⟨q, rfl⟩ := hkr
  have hk0 : 0 < k := Nat.pos_of_dvd_of_pos (dvd_mul_right k q) hr
  have hq0 : 0 < q := Nat.pos_of_dvd_of_pos (dvd_mul_left q k) hr
  have hcop : Nat.Coprime k q := by
    refine Nat.coprime_of_dvd' fun p hp hpk hpq => ?_
    exact absurd (Nat.isUnit_iff.mp (hsq p (Nat.mul_dvd_mul hpk hpq))) hp.ne_one
  have hbij : ∑ d ∈ (k * q).divisors.filter (k ∣ ·), ((ArithmeticFunction.moebius d : ℤ) : ℝ) =
      ((ArithmeticFunction.moebius k : ℤ) : ℝ) *
        ∑ e ∈ q.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℝ) := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_nbij (fun e => k * e) ?_ ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Nat.mem_divisors] at he ⊢
      exact ⟨⟨Nat.mul_dvd_mul_left k he.1, hr.ne'⟩, dvd_mul_right k e⟩
    · intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hk0 h
    · intro d hd
      have hd' := Finset.mem_coe.mp hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd'
      obtain ⟨e, rfl⟩ := hd'.2
      exact ⟨e, Finset.mem_coe.mpr (Nat.mem_divisors.mpr
        ⟨(Nat.mul_dvd_mul_iff_left hk0).mp hd'.1.1, hq0.ne'⟩), rfl⟩
    · intro e he
      have heq : e ∣ q := (Nat.mem_divisors.mp he).1
      have hce : Nat.Coprime k e := hcop.coprime_dvd_right heq
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hce, Int.cast_mul]
  rw [hbij]
  have hsum_mu : ∑ e ∈ q.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℝ) =
      if q = 1 then 1 else 0 := by
    have h1 : (∑ e ∈ q.divisors, ArithmeticFunction.moebius e : ℤ) = if q = 1 then 1 else 0 := by
      have h2 : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) q =
          (1 : ArithmeticFunction ℤ) q := by
        rw [ArithmeticFunction.moebius_mul_coe_zeta]
      rw [ArithmeticFunction.mul_apply] at h2
      simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
        Nat.cast_ite, Nat.cast_zero, Nat.cast_one, ArithmeticFunction.one_apply] at h2
      have h3 : ∑ x ∈ q.divisorsAntidiagonal,
          ArithmeticFunction.moebius x.1 * (if x.2 = 0 then (0 : ℤ) else 1) =
          ∑ e ∈ q.divisors, ArithmeticFunction.moebius e := by
        rw [Nat.sum_divisorsAntidiagonal (fun a b => ArithmeticFunction.moebius a * (if b = 0 then (0 : ℤ) else 1))]
        refine Finset.sum_congr rfl fun e he => ?_
        have hqe : q / e ≠ 0 := by
          have := (Nat.mem_divisors.mp he).1
          have hle : e ≤ q := Nat.le_of_dvd hq0 this
          have he0 : 0 < e := Nat.pos_of_dvd_of_pos this hq0
          exact (Nat.div_pos hle he0).ne'
        simp [hqe]
      linarith
    have hcast : ∑ e ∈ q.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℝ) =
        ((∑ e ∈ q.divisors, ArithmeticFunction.moebius e : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hcast, h1]
    split_ifs <;> simp
  rw [hsum_mu]
  by_cases hq1 : q = 1
  · subst hq1; simp
  · have hne : k * q ≠ k := by
      intro h
      have : k * q = k * 1 := by simpa using h
      exact hq1 (Nat.eq_of_mul_eq_mul_left hk0 this)
    simp [hq1, hne]

private lemma selberg_quadratic_eq {z : ℕ} (hz : 1 ≤ z) :
    ∑ d₁ ∈ D3 z, ∑ d₂ ∈ D3 z, selbergLam z d₁ * selbergLam z d₂ / (Nat.lcm d₁ d₂ : ℝ) =
      (G3 z)⁻¹ := by
  -- Step 1: 1 / lcm(d₁, d₂) = (1 / (d₁ * d₂)) * ∑_{k ∈ D3 z, k ∣ d₁ ∧ k ∣ d₂} φ(k)
  have hlcm : ∀ d₁ ∈ D3 z, ∀ d₂ ∈ D3 z,
      selbergLam z d₁ * selbergLam z d₂ / (Nat.lcm d₁ d₂ : ℝ) =
      ∑ k ∈ (D3 z).filter (fun k => k ∣ d₁ ∧ k ∣ d₂),
        (Nat.totient k : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ)) := by
    intro d₁ hd₁ d₂ hd₂
    simp only [D3, Finset.mem_filter, Finset.mem_Icc] at hd₁ hd₂
    have hfilt : (D3 z).filter (fun k => k ∣ d₁ ∧ k ∣ d₂) = (Nat.gcd d₁ d₂).divisors := by
      ext k
      simp only [D3, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      have hgcd_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ hd₁.1.1
      constructor
      · rintro ⟨_, hk1, hk2⟩
        exact ⟨Nat.dvd_gcd hk1 hk2, hgcd_pos.ne'⟩
      · rintro ⟨hk, _⟩
        have hk1 : k ∣ d₁ := hk.trans (Nat.gcd_dvd_left d₁ d₂)
        have hk2 : k ∣ d₂ := hk.trans (Nat.gcd_dvd_right d₁ d₂)
        have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hk1 hd₁.1.1
        exact ⟨⟨⟨hk0, (Nat.le_of_dvd hd₁.1.1 hk1).trans hd₁.1.2⟩,
          isMod3_of_dvd hd₁.2.1 hk0 hk1, hd₁.2.2.squarefree_of_dvd hk1⟩, hk1, hk2⟩
    rw [hfilt, ← Finset.sum_mul, ← Finset.sum_mul]
    have htot : (∑ k ∈ (Nat.gcd d₁ d₂).divisors, (Nat.totient k : ℝ)) = (Nat.gcd d₁ d₂ : ℝ) := by
      exact_mod_cast Nat.sum_totient (Nat.gcd d₁ d₂)
    rw [htot]
    have hgl : (Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
    have hd1p : (d₁ : ℝ) ≠ 0 := by exact_mod_cast (by omega : d₁ ≠ 0)
    have hd2p : (d₂ : ℝ) ≠ 0 := by exact_mod_cast (by omega : d₂ ≠ 0)
    have hlcmp : (Nat.lcm d₁ d₂ : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.lcm_pos hd₁.1.1 hd₂.1.1).ne'
    field_simp
    linear_combination (selbergLam z d₁ * selbergLam z d₂) * hgl.symm
  have h1 : ∑ d₁ ∈ D3 z, ∑ d₂ ∈ D3 z, selbergLam z d₁ * selbergLam z d₂ / (Nat.lcm d₁ d₂ : ℝ) =
      ∑ k ∈ D3 z, (Nat.totient k : ℝ) *
        (∑ d ∈ (D3 z).filter (k ∣ ·), selbergLam z d / (d : ℝ)) ^ 2 := by
    calc ∑ d₁ ∈ D3 z, ∑ d₂ ∈ D3 z, selbergLam z d₁ * selbergLam z d₂ / (Nat.lcm d₁ d₂ : ℝ)
        = ∑ d₁ ∈ D3 z, ∑ d₂ ∈ D3 z, ∑ k ∈ D3 z,
            if k ∣ d₁ ∧ k ∣ d₂ then
              (Nat.totient k : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ))
            else 0 := by
          refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
          rw [hlcm d₁ hd₁ d₂ hd₂, Finset.sum_filter]
      _ = ∑ d₁ ∈ D3 z, ∑ k ∈ D3 z, ∑ d₂ ∈ D3 z,
            if k ∣ d₁ ∧ k ∣ d₂ then
              (Nat.totient k : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ))
            else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k ∈ D3 z, ∑ d₁ ∈ D3 z, ∑ d₂ ∈ D3 z,
            if k ∣ d₁ ∧ k ∣ d₂ then
              (Nat.totient k : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ))
            else 0 := Finset.sum_comm
      _ = ∑ k ∈ D3 z, (Nat.totient k : ℝ) *
            (∑ d ∈ (D3 z).filter (k ∣ ·), selbergLam z d / (d : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          have hsub : ∀ d₁ ∈ D3 z, ∑ d₂ ∈ D3 z,
              (if k ∣ d₁ ∧ k ∣ d₂ then
                (Nat.totient k : ℝ) * (selbergLam z d₁ / (d₁ : ℝ)) * (selbergLam z d₂ / (d₂ : ℝ))
              else 0) =
              if k ∣ d₁ then
                (Nat.totient k : ℝ) * ((selbergLam z d₁ / (d₁ : ℝ)) *
                  ∑ d₂ ∈ (D3 z).filter (k ∣ ·), selbergLam z d₂ / (d₂ : ℝ))
              else 0 := by
            intro d₁ _
            by_cases hk1 : k ∣ d₁
            · simp only [hk1, true_and, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun d₂ _ => ?_
              split_ifs <;> ring
            · simp [hk1]
          rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
  rw [h1]
  -- Step 2: Evaluate inner sum ∑_{d ∈ D3 z, k ∣ d} selbergLam z d / d = μ(k) / (G3 z * φ(k))
  have hinner : ∀ k ∈ D3 z,
      ∑ d ∈ (D3 z).filter (k ∣ ·), selbergLam z d / (d : ℝ) =
      ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (G3 z * (Nat.totient k : ℝ)) := by
    intro k hk
    have hterm : ∀ d ∈ (D3 z).filter (k ∣ ·),
        selbergLam z d / (d : ℝ) =
        (G3 z)⁻¹ * ∑ r ∈ D3 z,
          if d ∣ r then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (Nat.totient r : ℝ)⁻¹ else 0 := by
      intro d hd
      simp only [D3, Finset.mem_filter, Finset.mem_Icc] at hd
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      unfold selbergLam
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
    have hr_inner : ∀ r ∈ D3 z,
        (∑ d ∈ (D3 z).filter (k ∣ ·),
          if d ∣ r then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (Nat.totient r : ℝ)⁻¹ else 0) =
        if r = k then ((ArithmeticFunction.moebius k : ℤ) : ℝ) * (Nat.totient k : ℝ)⁻¹ else 0 := by
      intro r hr
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      by_cases hkr : k ∣ r
      · simp only [D3, Finset.mem_filter, Finset.mem_Icc] at hr
        have hfilt : ((D3 z).filter (k ∣ ·)).filter (· ∣ r) = r.divisors.filter (k ∣ ·) := by
          ext d
          simp only [D3, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨_, hkd⟩, hdr⟩; exact ⟨⟨hdr, by omega⟩, hkd⟩
          · rintro ⟨⟨hdr, _⟩, hkd⟩
            have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdr hr.1.1
            exact ⟨⟨⟨⟨hd0, (Nat.le_of_dvd hr.1.1 hdr).trans hr.1.2⟩,
              isMod3_of_dvd hr.2.1 hd0 hdr, hr.2.2.squarefree_of_dvd hdr⟩, hkd⟩, hdr⟩
        rw [hfilt, sum_moebius_divisors_between hkr hr.1.1 hr.2.2]
        split_ifs with hrk
        · subst hrk; rfl
        · simp
      · have hempty : ((D3 z).filter (k ∣ ·)).filter (· ∣ r) = ∅ := by
          ext d; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨⟨_, hkd⟩, hdr⟩; exact hkr (hkd.trans hdr)
        have hne : r ≠ k := fun h => hkr (h ▸ dvd_refl k)
        rw [hempty, Finset.sum_empty, zero_mul, ite_eq_right_iff.mpr fun h => absurd h hne]
    rw [Finset.sum_congr rfl hr_inner, Finset.sum_ite_eq' (D3 z) k]
    simp only [hk, ↓reduceIte]
    ring
  have hterm2 : ∀ k ∈ D3 z,
      (Nat.totient k : ℝ) * (∑ d ∈ (D3 z).filter (k ∣ ·), selbergLam z d / (d : ℝ)) ^ 2 =
      (G3 z)⁻¹ ^ 2 * (Nat.totient k : ℝ)⁻¹ := by
    intro k hk
    rw [hinner k hk]
    simp only [D3, Finset.mem_filter, Finset.mem_Icc] at hk
    have hmu2 : ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hk.2.2]
      simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have htotp : (Nat.totient k : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hk.1.1).ne'
    have hGp : G3 z ≠ 0 := (G3_pos hz).ne'
    rw [div_pow, hmu2, mul_pow]
    field_simp
  rw [Finset.sum_congr rfl hterm2, ← Finset.mul_sum]
  change (G3 z)⁻¹ ^ 2 * G3 z = (G3 z)⁻¹
  have hGp : G3 z ≠ 0 := (G3_pos hz).ne'
  field_simp

private lemma card_noMod3_le_selberg (Y z : ℕ) (hz : 1 ≤ z) :
    (((Finset.Icc 1 Y).filter NoMod3).card : ℝ) ≤ (Y : ℝ) / G3 z + (z : ℝ) ^ 2 := by
  -- 1. Every m ∈ (Icc 1 Y).filter NoMod3 has only d = 1 dividing m among d ∈ D3 z
  have h1 : (((Finset.Icc 1 Y).filter NoMod3).card : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 Y, (∑ d ∈ (D3 z).filter (· ∣ m), selbergLam z d) ^ 2 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    calc ∑ m ∈ (Finset.Icc 1 Y).filter NoMod3, ((1 : ℕ) : ℝ)
        = ∑ m ∈ (Finset.Icc 1 Y).filter NoMod3,
            (∑ d ∈ (D3 z).filter (· ∣ m), selbergLam z d) ^ 2 := by
          refine Finset.sum_congr rfl fun m hm => ?_
          simp only [Finset.mem_filter, Finset.mem_Icc] at hm
          have hfilt : (D3 z).filter (· ∣ m) = {1} := by
            ext d
            simp only [D3, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨⟨hd0, _⟩, hd3, _⟩, hdm⟩
              by_contra hd1
              obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
              exact hm.2.2 p hp (hpd.trans hdm) (hd3.2 p hp hpd)
            · rintro rfl
              exact ⟨⟨⟨le_refl 1, hz⟩, isMod3_one, squarefree_one⟩, one_dvd m⟩
          rw [hfilt, Finset.sum_singleton, selbergLam_one hz, one_pow, Nat.cast_one]
      _ ≤ ∑ m ∈ Finset.Icc 1 Y, (∑ d ∈ (D3 z).filter (· ∣ m), selbergLam z d) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => sq_nonneg _)
  -- 2. Expand the square and swap sums
  have hexp : ∑ m ∈ Finset.Icc 1 Y, (∑ d ∈ (D3 z).filter (· ∣ m), selbergLam z d) ^ 2 =
      ∑ d₁ ∈ D3 z, ∑ d₂ ∈ D3 z,
        selbergLam z d₁ * selbergLam z d₂ * ((Y / Nat.lcm d₁ d₂ : ℕ) : ℝ) := by
    have h2 : ∀ m ∈ Finset.Icc 1 Y,
        (∑ d ∈ (D3 z).filter (· ∣ m), selbergLam z d) ^ 2 =
        ∑ d₁ ∈ D3 z, ∑ d₂ ∈ D3 z,
          if Nat.lcm d₁ d₂ ∣ m then selbergLam z d₁ * selbergLam z d₂ else 0 := by
      intro m _
      rw [sq, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      by_cases h1 : d₁ ∣ m
      · simp only [h1, ↓reduceIte]
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        by_cases h2 : d₂ ∣ m
        · simp [h2, Nat.lcm_dvd h1 h2]
        · have hnl : ¬ Nat.lcm d₁ d₂ ∣ m := fun h => h2 ((Nat.dvd_lcm_right d₁ d₂).trans h)
          simp [h2, hnl]
      · simp only [h1, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun d₂ _ => ?_
        have hnl : ¬ Nat.lcm d₁ d₂ ∣ m := fun h => h1 ((Nat.dvd_lcm_left d₁ d₂).trans h)
        simp [hnl]
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    simp only [D3, Finset.mem_filter, Finset.mem_Icc] at hd₁ hd₂
    have hLpos : 0 < Nat.lcm d₁ d₂ := Nat.lcm_pos hd₁.1.1 hd₂.1.1
    -- # {m ∈ Icc 1 Y | L ∣ m} = Y / L
    have hbij : ((Finset.Icc 1 Y).filter (Nat.lcm d₁ d₂ ∣ ·)).card = (Finset.Icc 1 (Y / Nat.lcm d₁ d₂)).card := by
      refine Finset.card_bij (fun m _ => m / Nat.lcm d₁ d₂) ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
        have hpos : 0 < m / Nat.lcm d₁ d₂ := Nat.div_pos (Nat.le_of_dvd hm.1.1 hm.2) hLpos
        exact ⟨hpos, Nat.div_le_div_right hm.1.2⟩
      · intro m₁ hm₁ m₂ hm₂ h
        simp only [Finset.mem_filter] at hm₁ hm₂
        rw [← Nat.mul_div_cancel' hm₁.2, ← Nat.mul_div_cancel' hm₂.2, h]
      · intro k hk
        rw [Finset.mem_Icc] at hk
        refine ⟨Nat.lcm d₁ d₂ * k, ?_, Nat.mul_div_cancel_left k hLpos⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨Nat.mul_pos hLpos hk.1, (Nat.mul_le_mul_left _ hk.2).trans (Nat.mul_div_le Y _)⟩,
          dvd_mul_right _ _⟩
    rw [hbij, Nat.card_Icc]
    simp
  -- 3. Split floor(Y/L) = Y/L - frac(Y/L), bound error by |D3 z|^2 ≤ z^2
  have h3 : ∑ d₁ ∈ D3 z, ∑ d₂ ∈ D3 z,
      selbergLam z d₁ * selbergLam z d₂ * ((Y / Nat.lcm d₁ d₂ : ℕ) : ℝ) ≤
      (Y : ℝ) / G3 z + (z : ℝ) ^ 2 := by
    have hdiff : ∑ d₁ ∈ D3 z, ∑ d₂ ∈ D3 z,
        selbergLam z d₁ * selbergLam z d₂ * ((Y / Nat.lcm d₁ d₂ : ℕ) : ℝ) -
        (Y : ℝ) * (∑ d₁ ∈ D3 z, ∑ d₂ ∈ D3 z,
          selbergLam z d₁ * selbergLam z d₂ / (Nat.lcm d₁ d₂ : ℝ)) ≤
        (z : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      have hsub2 : ∀ d₁ ∈ D3 z,
          (∑ d₂ ∈ D3 z, selbergLam z d₁ * selbergLam z d₂ * ((Y / Nat.lcm d₁ d₂ : ℕ) : ℝ)) -
          (∑ d₂ ∈ D3 z, (Y : ℝ) * (selbergLam z d₁ * selbergLam z d₂ / (Nat.lcm d₁ d₂ : ℝ))) =
          ∑ d₂ ∈ D3 z, selbergLam z d₁ * selbergLam z d₂ *
            (((Y / Nat.lcm d₁ d₂ : ℕ) : ℝ) - (Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) := by
        intro d₁ _
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d₂ _ => by ring
      rw [Finset.sum_congr rfl hsub2]
      calc ∑ d₁ ∈ D3 z, ∑ d₂ ∈ D3 z, selbergLam z d₁ * selbergLam z d₂ *
              (((Y / Nat.lcm d₁ d₂ : ℕ) : ℝ) - (Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ))
          ≤ ∑ d₁ ∈ D3 z, ∑ d₂ ∈ D3 z, (1 : ℝ) := by
            refine Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => ?_
            have hL1 := abs_selbergLam_le_one hz hd₁
            have hL2 := abs_selbergLam_le_one hz hd₂
            have hd1p : 0 < d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
            have hd2p : 0 < d₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
            have hLp : (0 : ℝ) < (Nat.lcm d₁ d₂ : ℝ) := by exact_mod_cast Nat.lcm_pos hd1p hd2p
            have hfrac_le : ((Y / Nat.lcm d₁ d₂ : ℕ) : ℝ) ≤ (Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ) := by
              rw [le_div_iff₀ hLp]
              exact_mod_cast Nat.div_mul_le_self Y (Nat.lcm d₁ d₂)
            have hfrac_ge : (Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ) - 1 ≤ ((Y / Nat.lcm d₁ d₂ : ℕ) : ℝ) := by
              have hlt : Y < (Y / Nat.lcm d₁ d₂ + 1) * Nat.lcm d₁ d₂ := by
                have := Nat.lt_div_mul_add (a := Y) (Nat.lcm_pos hd1p hd2p)
                linarith
              have hltR : (Y : ℝ) < (((Y / Nat.lcm d₁ d₂ : ℕ) : ℝ) + 1) * (Nat.lcm d₁ d₂ : ℝ) := by
                exact_mod_cast hlt
              rw [sub_le_iff_le_add, div_le_iff₀ hLp]
              linarith
            have habs_f : |((Y / Nat.lcm d₁ d₂ : ℕ) : ℝ) - (Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ)| ≤ 1 := by
              rw [abs_le]; constructor <;> linarith
            calc selbergLam z d₁ * selbergLam z d₂ *
                  (((Y / Nat.lcm d₁ d₂ : ℕ) : ℝ) - (Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ))
                ≤ |selbergLam z d₁ * selbergLam z d₂ *
                  (((Y / Nat.lcm d₁ d₂ : ℕ) : ℝ) - (Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ))| := le_abs_self _
              _ = |selbergLam z d₁| * |selbergLam z d₂| *
                  |((Y / Nat.lcm d₁ d₂ : ℕ) : ℝ) - (Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ)| := by
                  rw [abs_mul, abs_mul]
              _ ≤ 1 * 1 * 1 := by gcongr
              _ = 1 := by norm_num
        _ = ((D3 z).card : ℝ) * ((D3 z).card : ℝ) := by simp
        _ ≤ (z : ℝ) * (z : ℝ) := by
            have hcard : (D3 z).card ≤ z := by
              have hsub : D3 z ⊆ Finset.Icc 1 z := Finset.filter_subset _ _
              exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
            have hcardR : ((D3 z).card : ℝ) ≤ (z : ℝ) := by exact_mod_cast hcard
            exact mul_le_mul hcardR hcardR (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = (z : ℝ) ^ 2 := (sq _).symm
    rw [selberg_quadratic_eq hz, ← div_eq_mul_inv] at hdiff
    linarith
  linarith

private lemma card_noMod3_le_const {Y : ℕ} (hY : 81 ≤ Y) :
    (((Finset.Icc 1 Y).filter NoMod3).card : ℝ) ≤
      (16 * Real.exp 1 + 1) * (Y : ℝ) / Real.sqrt (Real.log (Y : ℝ)) := by
  let z : ℕ := Nat.sqrt (Nat.sqrt Y)
  have hz3 : 3 ≤ z := by
    have h1 : 9 ≤ Nat.sqrt Y := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  have hz_pow4 : z ^ 4 ≤ Y := by
    have h1 : z * z ≤ Nat.sqrt Y := Nat.sqrt_le _
    have h2 : Nat.sqrt Y * Nat.sqrt Y ≤ Y := Nat.sqrt_le _
    calc z ^ 4 = (z * z) * (z * z) := by ring
      _ ≤ Nat.sqrt Y * Nat.sqrt Y := Nat.mul_le_mul h1 h1
      _ ≤ Y := h2
  have hz_ge_fourth : (Y : ℝ) ^ (1 / 16 : ℝ) ≤ (z : ℝ) := by
    -- Simpler: (z + 1)^4 > Y (since (z+1)^2 > sqrt Y => ((z+1)^2)^2 > Y), and z + 1 ≤ 2 * z, so (2z)^4 > Y => z^4 > Y / 16
    -- Even better: z^2 ≤ sqrt Y ≤ Y^(1/2), and (z+1) ≥ 1 so ((z+1)^2)^2 > Y.
    -- In fact, z ≥ 3 => z + 1 ≤ (4/3) * z => (z+1)^4 ≤ (256/81) * z^4 ≤ 4 * z^4, and (z+1)^2 > sqrt Y => ((z+1)^2)^2 > Y => 16 * z^4 ≥ Y?
    -- Wait: (Nat.sqrt Y + 1)^2 > Y and (z + 1)^2 > Nat.sqrt Y, so ((z + 1)^2)^2 ≥ (Nat.sqrt Y + 1)^2 > Y!
    -- Since z ≥ 3, z + 1 ≤ 2 * z, so (2*z)^4 = 16 * z^4 > Y!
    -- For Y ≥ 81, log(z) ≥ (1/4) * log(Y / 16) ≥ (1/16) * log(Y) (since Y ≥ 81 => 16 ≤ Y^(3/4), wait: 16^4 = 65536 > 81! Better: 4 * z^4 ≥ Y!)
    -- Check: z ≥ 3 => z + 1 ≤ (4/3)*z => (z+1)^4 ≤ (256/81)*z^4 < 4 * z^4!
    -- Wait: (z + 1)^2 ≥ Nat.sqrt Y + 1, so ((z+1)^2)^2 ≥ (Nat.sqrt Y + 1)^2 > Y!
    -- So (256/81) * z^4 > Y => z^4 > (81/256) * Y. Since Y ≥ 81, (81/256)*Y ≥ Y^(1/2) (since 81/256 * sqrt(81) = 729/256 > 1)!
    -- So z^4 ≥ Y^(1/2), hence z ≥ Y^(1/8) ≥ Y^(1/16)!
    have hlt1 : Nat.sqrt Y < (z + 1) * (z + 1) := Nat.lt_succ_sqrt _
    have hlt2 : Y < (Nat.sqrt Y + 1) * (Nat.sqrt Y + 1) := Nat.lt_succ_sqrt _
    have hlt3 : Y < (z + 1) ^ 4 := by
      have h1 : Nat.sqrt Y + 1 ≤ (z + 1) * (z + 1) := hlt1
      have h2 : (Nat.sqrt Y + 1) * (Nat.sqrt Y + 1) ≤ ((z + 1) * (z + 1)) * ((z + 1) * (z + 1)) :=
        Nat.mul_le_mul h1 h1
      calc Y < (Nat.sqrt Y + 1) * (Nat.sqrt Y + 1) := hlt2
        _ ≤ ((z + 1) * (z + 1)) * ((z + 1) * (z + 1)) := h2
        _ = (z + 1) ^ 4 := by ring
    have hzR : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
    have hY_le : (Y : ℝ) ≤ 4 * (z : ℝ) ^ 4 := by
      have h1 : (Y : ℝ) < ((z : ℝ) + 1) ^ 4 := by exact_mod_cast hlt3
      have h2 : ((z : ℝ) + 1) ^ 4 ≤ ((4 / 3 : ℝ) * (z : ℝ)) ^ 4 := by
        gcongr; linarith
      have h3 : ((4 / 3 : ℝ) * (z : ℝ)) ^ 4 = (256 / 81 : ℝ) * (z : ℝ) ^ 4 := by ring
      nlinarith
    have hY16 : (Y : ℝ) ^ (1 / 4 : ℝ) ≤ (z : ℝ) ^ 4 := by
      -- Since Y ≥ 81, 4 ≤ Y^(3/4) because 4^4 = 256 ≤ 81^3 = 531441 ≤ Y^3!
      have h4_le : (4 : ℝ) ≤ (Y : ℝ) ^ (3 / 4 : ℝ) := by
        have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
        have h1 : (4 : ℝ) ^ (4 : ℝ) ≤ ((Y : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℝ) := by
          rw [← Real.rpow_mul hYpos.le]
          norm_num
          have hY81 : (81 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
          nlinarith [sq_nonneg ((Y : ℝ) - 81)]
        exact (Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 4)).mp h1
      have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
      have hsplit : (Y : ℝ) = (Y : ℝ) ^ (3 / 4 : ℝ) * (Y : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hYpos]; norm_num
      nlinarith
    have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    have hzpos : (0 : ℝ) < (z : ℝ) := by linarith
    have hpow : ((Y : ℝ) ^ (1 / 16 : ℝ)) ^ (4 : ℝ) ≤ ((z : ℝ)) ^ (4 : ℝ) := by
      rw [← Real.rpow_mul hYpos.le]
      norm_num
      exact_mod_cast hY16
    exact (Real.rpow_le_rpow_iff (by positivity) hzpos.le (by norm_num : (0 : ℝ) < 4)).mp hpow
  have hlogz : (1 / 16 : ℝ) * Real.log (Y : ℝ) ≤ Real.log (z : ℝ) := by
    have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hYpos _) hz_ge_fourth
    rwa [Real.log_rpow hYpos] at h1
  have hsqrt_z : (1 / 4 : ℝ) * Real.sqrt (Real.log (Y : ℝ)) ≤ Real.sqrt (Real.log (z : ℝ)) := by
    calc (1 / 4 : ℝ) * Real.sqrt (Real.log (Y : ℝ))
        = Real.sqrt (1 / 16 : ℝ) * Real.sqrt (Real.log (Y : ℝ)) := by
          rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ = Real.sqrt ((1 / 16 : ℝ) * Real.log (Y : ℝ)) := (Real.sqrt_mul (by norm_num) _).symm
      _ ≤ Real.sqrt (Real.log (z : ℝ)) := Real.sqrt_le_sqrt hlogz
  have hG := G3_ge_sqrt_log hz3
  have hG_ge : (1 / (16 * Real.exp 1)) * Real.sqrt (Real.log (Y : ℝ)) ≤ G3 z := by
    calc (1 / (16 * Real.exp 1)) * Real.sqrt (Real.log (Y : ℝ))
        = (1 / (4 * Real.exp 1)) * ((1 / 4 : ℝ) * Real.sqrt (Real.log (Y : ℝ))) := by ring
      _ ≤ (1 / (4 * Real.exp 1)) * Real.sqrt (Real.log (z : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_z (by positivity)
      _ ≤ G3 z := hG
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  have hsqrtY_pos : 0 < Real.sqrt (Real.log (Y : ℝ)) := Real.sqrt_pos.mpr hlogY_pos
  have hmain : (Y : ℝ) / G3 z ≤ 16 * Real.exp 1 * (Y : ℝ) / Real.sqrt (Real.log (Y : ℝ)) := by
    rw [div_le_iff₀ (G3_pos (by omega))]
    rw [div_mul_eq_mul_div, le_div_iff₀ hsqrtY_pos]
    have hmul := mul_le_mul_of_nonneg_left hG_ge (by positivity : (0 : ℝ) ≤ (Y : ℝ))
    have hexp : 0 < Real.exp 1 := Real.exp_pos 1
    calc (Y : ℝ) * Real.sqrt (Real.log (Y : ℝ))
        = 16 * Real.exp 1 * (Y : ℝ) * ((1 / (16 * Real.exp 1)) * Real.sqrt (Real.log (Y : ℝ))) := by
          field_simp
      _ ≤ 16 * Real.exp 1 * (Y : ℝ) * G3 z := by
          exact mul_le_mul_of_nonneg_left hG_ge (by positivity)
  -- Error term: z^2 ≤ sqrt(Y) ≤ Y / sqrt(log Y) (since log Y ≤ Y)
  have herr : (z : ℝ) ^ 2 ≤ (Y : ℝ) / Real.sqrt (Real.log (Y : ℝ)) := by
    rw [le_div_iff₀ hsqrtY_pos]
    have hz2 : (z : ℝ) ^ 2 ≤ Real.sqrt (Y : ℝ) := by
      have h1 : (z : ℝ) ^ 4 ≤ (Y : ℝ) := by exact_mod_cast hz_pow4
      have h2 : ((z : ℝ) ^ 2) ^ 2 ≤ (Y : ℝ) := by linarith
      calc (z : ℝ) ^ 2 = Real.sqrt (((z : ℝ) ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (Y : ℝ) := Real.sqrt_le_sqrt h2
    have hlog_le : Real.log (Y : ℝ) ≤ (Y : ℝ) := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hsq_le : Real.sqrt (Real.log (Y : ℝ)) ≤ Real.sqrt (Y : ℝ) := Real.sqrt_le_sqrt hlog_le
    calc (z : ℝ) ^ 2 * Real.sqrt (Real.log (Y : ℝ))
        ≤ Real.sqrt (Y : ℝ) * Real.sqrt (Y : ℝ) :=
          mul_le_mul hz2 hsq_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = (Y : ℝ) := Real.mul_self_sqrt (by positivity)
  have hsel := card_noMod3_le_selberg Y z (by omega)
  calc (((Finset.Icc 1 Y).filter NoMod3).card : ℝ)
      ≤ (Y : ℝ) / G3 z + (z : ℝ) ^ 2 := hsel
    _ ≤ 16 * Real.exp 1 * (Y : ℝ) / Real.sqrt (Real.log (Y : ℝ)) +
        (Y : ℝ) / Real.sqrt (Real.log (Y : ℝ)) := by linarith
    _ = (16 * Real.exp 1 + 1) * (Y : ℝ) / Real.sqrt (Real.log (Y : ℝ)) := by ring

/-! ### Part 6: Counting sums of two squares up to `X` -/

private def IsSumTwoSq (n : ℕ) : Prop :=
  ∃ a b : ℕ, n = a ^ 2 + b ^ 2

private noncomputable instance : DecidablePred IsSumTwoSq := Classical.decPred _

private lemma prime_mod3_dvd_sq_add_sq {p a b : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    (h : p ∣ a ^ 2 + b ^ 2) : p ∣ a ∧ p ∣ b := by
  have : Fact p.Prime := ⟨hp⟩
  have hcast : ((a : ZMod p) ^ 2 + (b : ZMod p) ^ 2) = 0 := by
    have h0 : ((a ^ 2 + b ^ 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    simpa using h0
  by_cases ha : (a : ZMod p) = 0
  · rw [ha, zero_pow two_ne_zero, zero_add] at hcast
    have hb : (b : ZMod p) = 0 := sq_eq_zero_iff.mp hcast
    exact ⟨(ZMod.natCast_eq_zero_iff a p).mp ha, (ZMod.natCast_eq_zero_iff b p).mp hb⟩
  · exfalso
    have hsq : ((b : ZMod p) * (a : ZMod p)⁻¹) ^ 2 = -1 := by
      rw [mul_pow, inv_pow]
      have h1 : (b : ZMod p) ^ 2 = -((a : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_right hcast
      rw [h1, neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 ha)]
    have hex : IsSquare (-1 : ZMod p) := ⟨(b : ZMod p) * (a : ZMod p)⁻¹, by rw [← sq, hsq]⟩
    rw [ZMod.exists_sq_eq_neg_one_iff] at hex
    exact hex hp3

private lemma sumTwoSq_factor {n : ℕ} (hn : 0 < n) (hs : IsSumTwoSq n) :
    ∃ d m : ℕ, 1 ≤ d ∧ NoMod3 m ∧ n = d ^ 2 * m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hnm : NoMod3 n
    · exact ⟨1, n, le_refl 1, hnm, by ring⟩
    · unfold NoMod3 at hnm
      push Not at hnm
      obtain ⟨p, hp, hpn, hp3⟩ := hnm hn
      obtain ⟨a, b, rfl⟩ := hs
      obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := prime_mod3_dvd_sq_add_sq hp hp3 hpn
      have hfact : (p * a') ^ 2 + (p * b') ^ 2 = p ^ 2 * (a' ^ 2 + b' ^ 2) := by ring
      have hpos' : 0 < a' ^ 2 + b' ^ 2 := by
        rcases Nat.eq_zero_or_pos (a' ^ 2 + b' ^ 2) with h0 | hpos
        · rw [hfact, h0, mul_zero] at hn; omega
        · exact hpos
      have hlt : a' ^ 2 + b' ^ 2 < (p * a') ^ 2 + (p * b') ^ 2 := by
        rw [hfact]
        have hp2 : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt two_ne_zero
        exact lt_mul_of_one_lt_left hpos' hp2
      obtain ⟨d, m, hd, hm, heq⟩ := ih (a' ^ 2 + b' ^ 2) hlt hpos' ⟨a', b', rfl⟩
      refine ⟨p * d, m, Nat.mul_pos hp.pos hd, hm, ?_⟩
      rw [hfact, heq]; ring

private lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, ((d : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have h := sum_rpow_neg_le (s := 2) (by norm_num : (1 : ℝ) < 2) N
  have heq : ∑ d ∈ Finset.Icc 1 N, ((d : ℝ) ^ 2)⁻¹ =
      ∑ d ∈ Finset.Icc 1 N, ((d : ℝ) ^ (2 : ℝ))⁻¹ := by
    refine Finset.sum_congr rfl fun d _ => by norm_cast
  rw [heq]
  linarith

private lemma sum_inv_sq_tail_le (M N : ℕ) (hM : 1 ≤ M) :
    ∑ d ∈ Finset.Icc (M + 1) N, ((d : ℝ) ^ 2)⁻¹ ≤ (M : ℝ)⁻¹ := by
  have h := sum_rpow_neg_tail (s := 2) (by norm_num : (1 : ℝ) < 2) M N hM
  have heq : ∑ d ∈ Finset.Icc (M + 1) N, ((d : ℝ) ^ 2)⁻¹ =
      ∑ d ∈ Finset.Icc (M + 1) N, ((d : ℝ) ^ (2 : ℝ))⁻¹ := by
    refine Finset.sum_congr rfl fun d _ => by norm_cast
  rw [heq]
  have h1 : (M : ℝ) ^ (1 - (2 : ℝ)) / (2 - 1) = (M : ℝ)⁻¹ := by
    norm_num [Real.rpow_neg_one]
  linarith

private lemma card_sumTwoSq_le {X : ℕ} (hX : 10000 ≤ X) :
    (((Finset.Icc 0 X).filter IsSumTwoSq).card : ℝ) ≤
      (4 * (16 * Real.exp 1 + 1) + 4) * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) := by
  let C0 : ℝ := 16 * Real.exp 1 + 1
  -- Split 0 and positive n = d^2 * m
  have hsplit : ((Finset.Icc 0 X).filter IsSumTwoSq).card ≤
      1 + ∑ d ∈ Finset.Icc 1 (Nat.sqrt X), ((Finset.Icc 1 (X / d ^ 2)).filter NoMod3).card := by
    have hsub : (Finset.Icc 0 X).filter IsSumTwoSq ⊆
        insert 0 ((Finset.Icc 1 (Nat.sqrt X)).biUnion fun d =>
          ((Finset.Icc 1 (X / d ^ 2)).filter NoMod3).image (fun m => d ^ 2 * m)) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      rcases eq_or_ne n 0 with rfl | hn0
      · exact Finset.mem_insert_self 0 _
      · apply Finset.mem_insert_of_mem
        obtain ⟨d, m, hd, hm, rfl⟩ := sumTwoSq_factor (by omega) hn.2
        refine Finset.mem_biUnion.mpr ⟨d, ?_, ?_⟩
        · rw [Finset.mem_Icc]
          have hd2 : d * d ≤ X := by
            have : d ^ 2 ≤ d ^ 2 * m := Nat.le_mul_of_pos_right _ hm.1
            have : d * d = d ^ 2 := (sq d).symm
            omega
          exact ⟨hd, Nat.le_sqrt.mpr hd2⟩
        · refine Finset.mem_image.mpr ⟨m, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_Icc]
          have hm_le : m ≤ X / d ^ 2 :=
            (Nat.le_div_iff_mul_le (pow_pos hd 2)).mpr (by rw [mul_comm]; exact hn.1.2)
          exact ⟨⟨hm.1, hm_le⟩, hm⟩
    calc ((Finset.Icc 0 X).filter IsSumTwoSq).card
        ≤ (insert 0 ((Finset.Icc 1 (Nat.sqrt X)).biUnion fun d =>
            ((Finset.Icc 1 (X / d ^ 2)).filter NoMod3).image (fun m => d ^ 2 * m))).card :=
          Finset.card_le_card hsub
      _ ≤ 1 + ((Finset.Icc 1 (Nat.sqrt X)).biUnion fun d =>
            ((Finset.Icc 1 (X / d ^ 2)).filter NoMod3).image (fun m => d ^ 2 * m)).card := by
          have := Finset.card_insert_le 0 ((Finset.Icc 1 (Nat.sqrt X)).biUnion fun d =>
            ((Finset.Icc 1 (X / d ^ 2)).filter NoMod3).image (fun m => d ^ 2 * m))
          omega
      _ ≤ 1 + ∑ d ∈ Finset.Icc 1 (Nat.sqrt X),
            (((Finset.Icc 1 (X / d ^ 2)).filter NoMod3).image (fun m => d ^ 2 * m)).card := by
          gcongr; exact Finset.card_biUnion_le
      _ ≤ 1 + ∑ d ∈ Finset.Icc 1 (Nat.sqrt X), ((Finset.Icc 1 (X / d ^ 2)).filter NoMod3).card :=
          Nat.add_le_add_left (Finset.sum_le_sum fun _ _ => Finset.card_image_le) 1
  -- Split d ∈ [1, M] and d ∈ [M+1, sqrt X] where M = Nat.sqrt (Nat.sqrt X)
  let M : ℕ := Nat.sqrt (Nat.sqrt X)
  have hM10 : 10 ≤ M := by
    have h1 : 100 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  have hM_le_sq : M ≤ Nat.sqrt X := Nat.sqrt_le_self _
  have hsplit_sum : ∑ d ∈ Finset.Icc 1 (Nat.sqrt X),
        (((Finset.Icc 1 (X / d ^ 2)).filter NoMod3).card : ℝ) =
      (∑ d ∈ Finset.Icc 1 M, (((Finset.Icc 1 (X / d ^ 2)).filter NoMod3).card : ℝ)) +
      (∑ d ∈ Finset.Icc (M + 1) (Nat.sqrt X), (((Finset.Icc 1 (X / d ^ 2)).filter NoMod3).card : ℝ)) := by
    have hu : Finset.Icc 1 (Nat.sqrt X) = Finset.Icc 1 M ∪ Finset.Icc (M + 1) (Nat.sqrt X) := by
      ext d; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hd : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) (Nat.sqrt X)) := by
      rw [Finset.disjoint_left]; intro d h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    conv_lhs => rw [hu]
    exact Finset.sum_union hd
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hsqrtX_pos : 0 < Real.sqrt (Real.log (X : ℝ)) := Real.sqrt_pos.mpr hlogX_pos
  -- Part A: d ≤ M => d^2 ≤ sqrt X => X / d^2 ≥ sqrt X ≥ 100 ≥ 81, and log(X/d^2) ≥ (1/4) log X
  have hpartA : ∑ d ∈ Finset.Icc 1 M, (((Finset.Icc 1 (X / d ^ 2)).filter NoMod3).card : ℝ) ≤
      4 * C0 * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) := by
    have hterm : ∀ d ∈ Finset.Icc 1 M,
        (((Finset.Icc 1 (X / d ^ 2)).filter NoMod3).card : ℝ) ≤
        2 * C0 * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) * ((d : ℝ) ^ 2)⁻¹ := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      have hd2_le : d ^ 2 ≤ Nat.sqrt X := by
        have : d ^ 2 ≤ M * M := by rw [sq]; exact Nat.mul_le_mul hd.2 hd.2
        exact this.trans (Nat.sqrt_le _)
      have hsqX : 100 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega)
      have hY81 : 81 ≤ X / d ^ 2 := by
        have : Nat.sqrt X * d ^ 2 ≤ X :=
          (Nat.mul_le_mul_left _ hd2_le).trans (Nat.sqrt_le X)
        have hge : Nat.sqrt X ≤ X / d ^ 2 :=
          (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < d) 2)).mpr this
        omega
      have hY_ge_half : (X : ℝ) ^ (1 / 4 : ℝ) ≤ ((X / d ^ 2 : ℕ) : ℝ) := by
        have h1 : Nat.sqrt X ≤ X / d ^ 2 :=
          (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < d) 2)).mpr
            ((Nat.mul_le_mul_left _ hd2_le).trans (Nat.sqrt_le X))
        have h2 : (X : ℝ) ^ (1 / 4 : ℝ) ≤ (Nat.sqrt X : ℝ) := by
          -- (Nat.sqrt X)^4 ≥ (sqrt X)^2 * 100 ≥ X (since (sqrt X + 1)^2 > X and sqrt X ≥ 100 => 2 * (sqrt X)^2 > X => (sqrt X)^4 > X)
          have hlt : X < (Nat.sqrt X + 1) * (Nat.sqrt X + 1) := Nat.lt_succ_sqrt X
          have hsq4 : X ≤ (Nat.sqrt X) ^ 4 := by
            set s := Nat.sqrt X
            have h100 : 100 ≤ s := hsqX
            have h4 : s ^ 4 = (s * s) * (s * s) := by ring
            have hs1 : s + 1 ≤ s * s := by nlinarith
            have h2s : (s + 1) * (s + 1) ≤ (s * s) * (s * s) := Nat.mul_le_mul hs1 hs1
            omega
          have hpow : ((X : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) ≤ (Nat.sqrt X : ℝ) ^ (4 : ℝ) := by
            rw [← Real.rpow_mul (by positivity)]
            norm_num
            exact_mod_cast hsq4
          exact (Real.rpow_le_rpow_iff (by positivity) (Nat.cast_nonneg _)
            (by norm_num : (0 : ℝ) < 4)).mp hpow
        exact h2.trans (by exact_mod_cast h1)
      have hlogY : (1 / 4 : ℝ) * Real.log (X : ℝ) ≤ Real.log ((X / d ^ 2 : ℕ) : ℝ) := by
        have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
        have h := Real.log_le_log (Real.rpow_pos_of_pos hXpos _) hY_ge_half
        rwa [Real.log_rpow hXpos] at h
      have hsqrtY : (1 / 2 : ℝ) * Real.sqrt (Real.log (X : ℝ)) ≤
          Real.sqrt (Real.log ((X / d ^ 2 : ℕ) : ℝ)) := by
        calc (1 / 2 : ℝ) * Real.sqrt (Real.log (X : ℝ))
            = Real.sqrt (1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ)) := by
              rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          _ = Real.sqrt ((1 / 4 : ℝ) * Real.log (X : ℝ)) := (Real.sqrt_mul (by norm_num) _).symm
          _ ≤ Real.sqrt (Real.log ((X / d ^ 2 : ℕ) : ℝ)) := Real.sqrt_le_sqrt hlogY
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hY_le : ((X / d ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self X (d ^ 2)
      have hno3 := card_noMod3_le_const hY81
      calc (((Finset.Icc 1 (X / d ^ 2)).filter NoMod3).card : ℝ)
          ≤ C0 * ((X / d ^ 2 : ℕ) : ℝ) / Real.sqrt (Real.log ((X / d ^ 2 : ℕ) : ℝ)) := hno3
        _ ≤ C0 * ((X : ℝ) / (d : ℝ) ^ 2) / ((1 / 2 : ℝ) * Real.sqrt (Real.log (X : ℝ))) := by
            have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
            exact div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hY_le hC0) (by positivity) hsqrtY
        _ = 2 * C0 * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) * ((d : ℝ) ^ 2)⁻¹ := by
            field_simp
    calc ∑ d ∈ Finset.Icc 1 M, (((Finset.Icc 1 (X / d ^ 2)).filter NoMod3).card : ℝ)
        ≤ ∑ d ∈ Finset.Icc 1 M, (2 * C0 * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) * ((d : ℝ) ^ 2)⁻¹) :=
          Finset.sum_le_sum hterm
      _ = (2 * C0 * (X : ℝ) / Real.sqrt (Real.log (X : ℝ))) * ∑ d ∈ Finset.Icc 1 M, ((d : ℝ) ^ 2)⁻¹ := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * C0 * (X : ℝ) / Real.sqrt (Real.log (X : ℝ))) * 2 := by
          have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
          exact mul_le_mul_of_nonneg_left (sum_inv_sq_le_two M) (by positivity)
      _ = 4 * C0 * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) := by ring
  -- Part B: d > M => card ≤ X / d^2, sum ≤ X / M ≤ 3 * X / sqrt(log X)
  have hpartB : ∑ d ∈ Finset.Icc (M + 1) (Nat.sqrt X),
        (((Finset.Icc 1 (X / d ^ 2)).filter NoMod3).card : ℝ) ≤
      3 * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) := by
    have h1 : ∑ d ∈ Finset.Icc (M + 1) (Nat.sqrt X),
          (((Finset.Icc 1 (X / d ^ 2)).filter NoMod3).card : ℝ) ≤
        (X : ℝ) * (M : ℝ)⁻¹ := by
      calc ∑ d ∈ Finset.Icc (M + 1) (Nat.sqrt X),
              (((Finset.Icc 1 (X / d ^ 2)).filter NoMod3).card : ℝ)
          ≤ ∑ d ∈ Finset.Icc (M + 1) (Nat.sqrt X), (X : ℝ) * ((d : ℝ) ^ 2)⁻¹ := by
            refine Finset.sum_le_sum fun d hd => ?_
            rw [Finset.mem_Icc] at hd
            have hcard : ((Finset.Icc 1 (X / d ^ 2)).filter NoMod3).card ≤ X / d ^ 2 :=
              (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp [Nat.card_Icc])
            have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
            have hle : ((X / d ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) * ((d : ℝ) ^ 2)⁻¹ := by
              rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
              exact_mod_cast Nat.div_mul_le_self X (d ^ 2)
            exact (by exact_mod_cast hcard : (((Finset.Icc 1 (X / d ^ 2)).filter NoMod3).card : ℝ) ≤
              ((X / d ^ 2 : ℕ) : ℝ)).trans hle
        _ = (X : ℝ) * ∑ d ∈ Finset.Icc (M + 1) (Nat.sqrt X), ((d : ℝ) ^ 2)⁻¹ := by
            rw [← Finset.mul_sum]
        _ ≤ (X : ℝ) * (M : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le M (Nat.sqrt X) (by omega)) (Nat.cast_nonneg X)
    -- Show sqrt(log X) ≤ 3 * M: since log X ≤ 4 * (X^(1/4)) ≤ 4 * (2 * M) = 8 * M, and M ≥ 10 => sqrt(log X) ≤ sqrt(8M) ≤ 3M!
    have hsqrt_le : Real.sqrt (Real.log (X : ℝ)) ≤ 3 * (M : ℝ) := by
      have hlt1 : Nat.sqrt X < (M + 1) * (M + 1) := Nat.lt_succ_sqrt _
      have hlt2 : X < (Nat.sqrt X + 1) * (Nat.sqrt X + 1) := Nat.lt_succ_sqrt _
      have hlt3 : X < (M + 1) ^ 4 := by
        have h1' : Nat.sqrt X + 1 ≤ (M + 1) * (M + 1) := hlt1
        have h2' := Nat.mul_le_mul h1' h1'
        calc X < (Nat.sqrt X + 1) * (Nat.sqrt X + 1) := hlt2
          _ ≤ ((M + 1) * (M + 1)) * ((M + 1) * (M + 1)) := h2'
          _ = (M + 1) ^ 4 := by ring
      have hlogX : Real.log (X : ℝ) ≤ 4 * Real.log ((M : ℝ) + 1) := by
        have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < X))
          (by exact_mod_cast hlt3.le : (X : ℝ) ≤ ((M : ℝ) + 1) ^ 4)
        rwa [Real.log_pow] at h
      have hlogM : Real.log ((M : ℝ) + 1) ≤ (M : ℝ) := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (M : ℝ) + 1)
        linarith
      have hsq : Real.log (X : ℝ) ≤ (3 * (M : ℝ)) ^ 2 := by
        have hM10R : (10 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM10
        nlinarith
      calc Real.sqrt (Real.log (X : ℝ))
          ≤ Real.sqrt ((3 * (M : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 3 * (M : ℝ) := Real.sqrt_sq (by positivity)
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have h2 : (X : ℝ) * (M : ℝ)⁻¹ ≤ 3 * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hMpos hsqrtX_pos]
      have := mul_le_mul_of_nonneg_left hsqrt_le (Nat.cast_nonneg X)
      linarith
    exact h1.trans h2
  -- Also 1 ≤ X / sqrt(log X)
  have hone : (1 : ℝ) ≤ (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) := by
    rw [one_le_div hsqrtX_pos]
    have hlog_le : Real.log (X : ℝ) ≤ (X : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
    calc Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt hlog_le
      _ ≤ (X : ℝ) := by
        calc Real.sqrt (X : ℝ) ≤ Real.sqrt ((X : ℝ) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = (X : ℝ) := Real.sqrt_sq (by positivity)
  have hcast : (((Finset.Icc 0 X).filter IsSumTwoSq).card : ℝ) ≤
      1 + ∑ d ∈ Finset.Icc 1 (Nat.sqrt X),
        (((Finset.Icc 1 (X / d ^ 2)).filter NoMod3).card : ℝ) := by
    exact_mod_cast hsplit
  rw [hsplit_sum] at hcast
  have hsum_all : (1 : ℝ) + 4 * C0 * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) +
      3 * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) ≤
      (4 * C0 + 4) * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) := by
    have : (4 * C0 + 4) * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) =
        (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) +
        4 * C0 * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) +
        3 * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) := by ring
    linarith
  linarith

/-! ### Part 7: Square grid construction in `ℝ²` and main theorem -/

private noncomputable def gridPt (i j : ℕ) : ℝ² :=
  !₂[(i : ℝ), (j : ℝ)]

private lemma gridPt_injective : Function.Injective (fun p : ℕ × ℕ => gridPt p.1 p.2) := by
  intro p q h
  have h0 : (gridPt p.1 p.2) 0 = (gridPt q.1 q.2) 0 := congrArg (fun v => v 0) h
  have h1 : (gridPt p.1 p.2) 1 = (gridPt q.1 q.2) 1 := congrArg (fun v => v 1) h
  simp only [gridPt, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext (Nat.cast_injective h0) (Nat.cast_injective h1)

private lemma dist_gridPt (i₁ j₁ i₂ j₂ : ℕ) :
    dist (gridPt i₁ j₁) (gridPt i₂ j₂) =
      Real.sqrt (((Int.natAbs ((i₁ : ℤ) - (i₂ : ℤ)) ^ 2 +
        Int.natAbs ((j₁ : ℤ) - (j₂ : ℤ)) ^ 2 : ℕ) : ℝ)) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  congr 1
  simp only [gridPt, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]
  have h1 : ((Int.natAbs ((i₁ : ℤ) - (i₂ : ℤ)) : ℝ)) ^ 2 = ((i₁ : ℝ) - (i₂ : ℝ)) ^ 2 := by
    rw [← Int.cast_natCast (R := ℝ), ← Int.cast_pow, Int.natAbs_sq]
    push_cast; rfl
  have h2 : ((Int.natAbs ((j₁ : ℤ) - (j₂ : ℤ)) : ℝ)) ^ 2 = ((j₁ : ℝ) - (j₂ : ℝ)) ^ 2 := by
    rw [← Int.cast_natCast (R := ℝ), ← Int.cast_pow, Int.natAbs_sq]
    push_cast; rfl
  push_cast
  linarith

private lemma minimalCrossDistances_le_card_sumTwoSq (n : ℕ) :
    minimalCrossDistances ℝ² n ≤
      ((Finset.Icc 0 (2 * (Nat.sqrt (2 * n) + 1) ^ 2)).filter IsSumTwoSq).card := by
  let m : ℕ := Nat.sqrt (2 * n) + 1
  let Q : Finset ℝ² := ((Finset.range m) ×ˢ (Finset.range m)).image (fun p => gridPt p.1 p.2)
  have hQcard : #Q = m * m := by
    rw [Finset.card_image_of_injective _ gridPt_injective, Finset.card_product, Finset.card_range]
  have h2n_le : 2 * n ≤ #Q := by
    rw [hQcard]
    have : 2 * n < m * m := Nat.lt_succ_sqrt (2 * n)
    omega
  obtain ⟨S, hSQ, hScard⟩ := Finset.exists_subset_card_eq h2n_le
  obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq (show n ≤ #S by omega)
  let B := S \ A
  have hBcard : #B = n := by
    rw [Finset.card_sdiff_of_subset hAS]; omega
  have hdisj : Disjoint A B := Finset.disjoint_sdiff
  have hle1 : minimalCrossDistances ℝ² n ≤ #(crossDistanceSet A B) :=
    Nat.sInf_le ⟨A, B, hAcard, hBcard, hdisj, rfl⟩
  have hsub : crossDistanceSet A B ⊆
      ((Finset.Icc 0 (2 * m ^ 2)).filter IsSumTwoSq).image (fun k : ℕ => Real.sqrt (k : ℝ)) := by
    intro d hd
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hd
    rw [Finset.mem_product] at hxy
    have hxQ : x ∈ Q := hSQ (hAS hxy.1)
    have hyQ : y ∈ Q := hSQ (Finset.mem_sdiff.mp hxy.2).1
    obtain ⟨⟨i₁, j₁⟩, hp1, rfl⟩ := Finset.mem_image.mp hxQ
    obtain ⟨⟨i₂, j₂⟩, hp2, rfl⟩ := Finset.mem_image.mp hyQ
    simp only [Finset.mem_product, Finset.mem_range] at hp1 hp2
    let dx := Int.natAbs ((i₁ : ℤ) - (i₂ : ℤ))
    let dy := Int.natAbs ((j₁ : ℤ) - (j₂ : ℤ))
    refine Finset.mem_image.mpr ⟨dx ^ 2 + dy ^ 2, ?_, (dist_gridPt i₁ j₁ i₂ j₂).symm⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hdx : dx ≤ m := by dsimp [dx]; omega
    have hdy : dy ≤ m := by dsimp [dy]; omega
    have hle : dx ^ 2 + dy ^ 2 ≤ 2 * m ^ 2 := by
      have h1 : dx ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hdx 2
      have h2 : dy ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hdy 2
      omega
    exact ⟨⟨Nat.zero_le _, hle⟩, ⟨dx, dy, rfl⟩⟩
  exact hle1.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)

end ProofHelpers

/--
Take $2n$ points of the smallest square grid with at least $2n$ points; by [Er46] they determine
$O(n / \sqrt{\log n})$ distinct distances. Splitting them into two halves of $n$ points shows
that $F(n) = O(n / \sqrt{\log n})$.
-/
theorem erdos_661.variants.grid_upper_bound :
    (fun n => (minimalCrossDistances ℝ² n : ℝ)) =O[atTop]
      (fun (n : ℕ) => (n : ℝ) / (n : ℝ).log.sqrt) := by
  let C : ℝ := 5 * (4 * (16 * Real.exp 1 + 1) + 4)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨3000, fun n hn => ?_⟩⟩
  let X : ℕ := 2 * (Nat.sqrt (2 * n) + 1) ^ 2
  have hX_ge : 10000 ≤ X := by
    have hsq : 2 * n < (Nat.sqrt (2 * n) + 1) * (Nat.sqrt (2 * n) + 1) := Nat.lt_succ_sqrt (2 * n)
    have : 4 * n < X := by
      dsimp [X]; rw [sq]; omega
    omega
  have hX_le : (X : ℝ) ≤ 5 * (n : ℝ) := by
    have h1 : (Nat.sqrt (2 * n) : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
      have hsq : (Nat.sqrt (2 * n) : ℝ) ^ 2 ≤ 2 * (n : ℝ) := by
        exact_mod_cast (by rw [sq]; exact Nat.sqrt_le (2 * n) : (Nat.sqrt (2 * n)) ^ 2 ≤ 2 * n)
      calc (Nat.sqrt (2 * n) : ℝ)
          = Real.sqrt ((Nat.sqrt (2 * n) : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
        _ ≤ Real.sqrt (2 * (n : ℝ)) := Real.sqrt_le_sqrt hsq
    have h2 : (Nat.sqrt (2 * n) : ℝ) + 1 ≤ Real.sqrt (2 * (n : ℝ)) + 1 := by linarith
    have hXcast : (X : ℝ) = 2 * ((Nat.sqrt (2 * n) : ℝ) + 1) ^ 2 := by
      dsimp [X]; push_cast; ring
    rw [hXcast]
    have hsq2 : (Real.sqrt (2 * (n : ℝ))) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
    have hn3 : (3000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hroot : Real.sqrt (2 * (n : ℝ)) ≤ (n : ℝ) / 5 := by
      have h50 : 2 * (n : ℝ) ≤ ((n : ℝ) / 5) ^ 2 := by
        have h1 : 0 ≤ (n : ℝ) * ((n : ℝ) - 50) := mul_nonneg (by linarith) (by linarith)
        linarith
      calc Real.sqrt (2 * (n : ℝ))
          ≤ Real.sqrt (((n : ℝ) / 5) ^ 2) := Real.sqrt_le_sqrt h50
        _ = (n : ℝ) / 5 := Real.sqrt_sq (by positivity)
    set r := Real.sqrt (2 * (n : ℝ))
    have hsq_le : ((Nat.sqrt (2 * n) : ℝ) + 1) ^ 2 ≤ (r + 1) ^ 2 := by gcongr
    calc 2 * ((Nat.sqrt (2 * n) : ℝ) + 1) ^ 2
        ≤ 2 * (r + 1) ^ 2 := by linarith
      _ = 2 * r ^ 2 + 4 * r + 2 := by ring
      _ = 4 * (n : ℝ) + 4 * r + 2 := by rw [hsq2]; ring
      _ ≤ 5 * (n : ℝ) := by linarith
  have hX_ge_n : (n : ℝ) ≤ (X : ℝ) := by
    have hsq : 2 * n < (Nat.sqrt (2 * n) + 1) * (Nat.sqrt (2 * n) + 1) := Nat.lt_succ_sqrt (2 * n)
    have : n ≤ X := by dsimp [X]; rw [sq]; omega
    exact_mod_cast this
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have hlog_le : Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt (Real.log (X : ℝ)) :=
    Real.sqrt_le_sqrt (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hX_ge_n)
  have hgrid : (minimalCrossDistances ℝ² n : ℝ) ≤
      (((Finset.Icc 0 X).filter IsSumTwoSq).card : ℝ) := by
    exact_mod_cast minimalCrossDistances_le_card_sumTwoSq n
  have hbound := card_sumTwoSq_le hX_ge
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  calc (minimalCrossDistances ℝ² n : ℝ)
      ≤ (4 * (16 * Real.exp 1 + 1) + 4) * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) := hgrid.trans hbound
    _ ≤ (4 * (16 * Real.exp 1 + 1) + 4) * (5 * (n : ℝ)) / Real.sqrt (Real.log (n : ℝ)) := by
        exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hX_le (by positivity)) hsqrt_pos hlog_le
    _ = C * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))) := by dsimp [C]; ring

end Erdos661
