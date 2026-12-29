/-!
# AMDR-001 Deep Clean-Room General-(i, j, p, k, r) Theorem for Erdos Problem #699

Zero LLM, zero Qwen, zero Mathlib, complete kernel-checked proofs, standard axioms only.
Prior-art attribution (mandatory):
  - [ErSz78] P. Erdos and G. Szekeres (1978), Austral. Math. Soc. Gaz. 5, 97-99.
  - [Le26] P. Lee (2026), PALOMAR-2026-10-27-000020.
  - [Sh26] A. Shaik (2026), arshad3e/erdos-699-index-3 (commit 4aeea26a).
  - [Du26] J. Dunn / staccDOTsol (2026), erdos-699-pow2-lean (commit 1515bae).
-/

namespace UNAAMDR001Erdos699Deep

/-- Primality predicate (p >= 2 with Euclid's lemma). -/
def IsPrime (p : Nat) : Prop :=
  2 <= p ∧ ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b

/-- Canonical binomial coefficient C(n, k) via Pascal's recurrence (zero Mathlib). -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Core helper: binom n 1 = n. -/
theorem binom_one_right (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [binom, ih]
    omega

/-- Binomial absorption identity: (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k. -/
theorem binom_absorption (n k : Nat) :
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ m =>
      simp only [binom]
      omega
  | succ m ih =>
    cases k with
    | zero =>
      change 1 * binom (m + 2) 1 = (m + 2) * binom (m + 1) 0
      rw [binom_one_right]
      simp only [binom]
      omega
    | succ j =>
      change (j + 2) * (binom (m + 1) (j + 1) + binom (m + 1) (j + 2)) =
        (m + 2) * (binom m j + binom m (j + 1))
      rw [Nat.mul_add]
      have h1 := ih j
      have h2 := ih (j + 1)
      have h3 : (j + 2) * binom (m + 1) (j + 1) =
          binom (m + 1) (j + 1) + (j + 1) * binom (m + 1) (j + 1) := by
        rw [Nat.succ_mul]
        omega
      rw [h3, h1, h2]
      change (binom m j + binom m (j + 1)) + (m + 1) * binom m j + (m + 1) * binom m (j + 1) =
        (m + 2) * (binom m j + binom m (j + 1))
      have hR1 : (m + 2) * binom m j = (m + 1) * binom m j + binom m j :=
        Nat.succ_mul (m + 1) (binom m j)
      have hR2 : (m + 2) * binom m (j + 1) = (m + 1) * binom m (j + 1) + binom m (j + 1) :=
        Nat.succ_mul (m + 1) (binom m (j + 1))
      rw [Nat.mul_add, hR1, hR2]
      omega

/-- No prime p divides a positive integer strictly smaller than p. -/
theorem prime_not_dvd_of_pos_lt (p k : Nat) (hk1 : 1 <= k) (hkp : k < p) : ¬ (p ∣ k) := by
  intro ⟨q, hq⟩
  cases q with
  | zero => omega
  | succ m =>
    have : p * (m + 1) >= p := by
      rw [Nat.mul_succ]
      omega
    omega

/-- Shifted-residue prime divisibility of binomial coefficients:
    if p is prime, r < k < p, k <= n, and p | (n - r), then p | binom n k. -/
theorem prime_dvd_binom_of_shifted_dvd (p : Nat) (hp : IsPrime p) :
    ∀ r n k : Nat, r < k → k < p → k <= n → p ∣ (n - r) → p ∣ binom n k := by
  intro r
  induction r with
  | zero =>
    intro n k hk1 hkp hkn hpn
    cases n with
    | zero => omega
    | succ n' =>
      cases k with
      | zero => omega
      | succ k' =>
        have habs := binom_absorption n' k'
        have hdvd_rhs : p ∣ (n' + 1) * binom n' k' :=
          Nat.dvd_trans hpn (Nat.dvd_mul_right (n' + 1) (binom n' k'))
        rw [← habs] at hdvd_rhs
        cases hp.2 (k' + 1) (binom (n' + 1) (k' + 1)) hdvd_rhs with
        | inl hk_dvd =>
          exfalso
          exact prime_not_dvd_of_pos_lt p (k' + 1) (by omega) hkp hk_dvd
        | inr hc_dvd => exact hc_dvd
  | succ r' ih =>
    intro n k hrk hkp hkn hpn
    cases n with
    | zero => omega
    | succ n' =>
      cases k with
      | zero => omega
      | succ k' =>
        have hsub : n' + 1 - (r' + 1) = n' - r' := by omega
        rw [hsub] at hpn
        have ih_c : p ∣ binom n' k' := ih n' k' (by omega) (by omega) (by omega) hpn
        have habs := binom_absorption n' k'
        have hdvd_rhs : p ∣ (n' + 1) * binom n' k' :=
          Nat.dvd_trans ih_c (Nat.dvd_mul_left (binom n' k') (n' + 1))
        rw [← habs] at hdvd_rhs
        cases hp.2 (k' + 1) (binom (n' + 1) (k' + 1)) hdvd_rhs with
        | inl hk_dvd =>
          exfalso
          exact prime_not_dvd_of_pos_lt p (k' + 1) (by omega) hkp hk_dvd
        | inr hc_dvd => exact hc_dvd

/-- Main General-(i, j, p, r) Theorem for Erdos Problem #699 (and Erdos-Szekeres strengthening):
    For any 1 <= i < j <= n / 2, any prime p > j, and any shift r < i such that p | (n - r),
    p divides gcd(binom n i, binom n j) and satisfies the strict bound i < p. -/
theorem erdos699_general_shifted_residue_family
    (n i j p r : Nat)
    (_hi : 1 <= i) (hij : i < j) (hjn : 2 * j <= n)
    (hp : IsPrime p) (hjp : j < p) (hri : r < i) (hdvd : p ∣ (n - r)) :
    i < p ∧ p ∣ Nat.gcd (binom n i) (binom n j) := by
  have hi_dvd : p ∣ binom n i :=
    prime_dvd_binom_of_shifted_dvd p hp r n i hri (by omega) (by omega) hdvd
  have hj_dvd : p ∣ binom n j :=
    prime_dvd_binom_of_shifted_dvd p hp r n j (by omega) hjp (by omega) hdvd
  exact ⟨by omega, Nat.dvd_gcd hi_dvd hj_dvd⟩

/-- Corollary General-(i, j, p, k, r) Prime-Power Family for Erdos Problem #699:
    For any 1 <= i < j <= n / 2, any prime p > j, any exponent k >= 1, and any shift r < i
    such that p^k | (n - r), p divides gcd(binom n i, binom n j) with i < p. -/
theorem erdos699_general_prime_power_shifted_family
    (n i j p k r : Nat)
    (hi : 1 <= i) (hij : i < j) (hjn : 2 * j <= n)
    (hp : IsPrime p) (hjp : j < p) (hk : 1 <= k) (hri : r < i) (hdvd : p ^ k ∣ (n - r)) :
    i < p ∧ p ∣ Nat.gcd (binom n i) (binom n j) := by
  have hp_dvd_pk : p ∣ p ^ k := by
    cases k with
    | zero => omega
    | succ m =>
      rw [Nat.pow_succ]
      exact Nat.dvd_mul_left p (p ^ m)
  exact erdos699_general_shifted_residue_family n i j p r hi hij hjn hp hjp hri
    (Nat.dvd_trans hp_dvd_pk hdvd)

#print axioms binom_absorption
#print axioms prime_dvd_binom_of_shifted_dvd
#print axioms erdos699_general_shifted_residue_family
#print axioms erdos699_general_prime_power_shifted_family

end UNAAMDR001Erdos699Deep
