import OMAStatements.S_mse_4930059
import Mathlib

-- Problem: Infinite chains of primes with p(n+1) = 2p(n) - 1 or p(n+1) = 2p(n) + 1
-- Credit: @xor2k
-- The sequence is strictly increasing, so q = p 2 is at least 5. From index 2 on no term is
-- divisible by 3, which forces the same residue mod 3, hence the same sign, at every step.
-- So p (2+j) = 2^j (q - 1) + 1 or p (2+j) + 1 = 2^j (q + 1). Fermat's little theorem at
-- j = q - 1 gives q ∣ p (q + 1), a prime larger than q: contradiction.

open OMA.S_mse_4930059

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_4930059.main) := by
  rintro ⟨p, hp, hrec⟩
  have hlt : ∀ n, p n < p (n + 1) := fun n => by
    have := (hp n).two_le; rcases hrec n with h | h <;> omega
  have hmono : StrictMono p := strictMono_nat_of_lt_succ hlt
  have hbig : ∀ n, n + 2 ≤ p n := by
    intro n; induction n with
    | zero => exact (hp 0).two_le
    | succ k ih => have := hlt k; omega
  have h3 : ∀ j, p (2 + j) % 3 ≠ 0 := by
    intro j hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp (2 + j))).1 (Nat.dvd_of_mod_eq_zero hd)
    have := hbig (2 + j); omega
  obtain ⟨q, hq⟩ : ∃ q, p 2 = q := ⟨_, rfl⟩
  have hq5 : 5 ≤ q := by
    have := hbig 2
    have h32 := h3 0
    by_contra h
    have h4 := hp 2
    rw [hq, show q = 4 by omega] at h4
    norm_num at h4
  have hmod : ∀ j, p (2 + j) % 3 = q % 3 := by
    intro j; induction j with
    | zero => simp [hq]
    | succ k ih =>
      have a := h3 k; have b := h3 (k + 1); have c := hrec (2 + k)
      rw [show 2 + (k + 1) = 2 + k + 1 by omega] at b ⊢
      rw [← ih]
      rcases (show p (2 + k) % 3 = 1 ∨ p (2 + k) % 3 = 2 by omega) with h | h <;>
        rcases c with c | c <;> omega
  obtain ⟨e, he, key⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      ∀ j, (p (2 + j) : ℤ) = 2 ^ j * (q - e) + e := by
    have h30 := h3 0
    simp only [Nat.add_zero] at h30
    have step : ∀ e : ℤ, (e = 1 ∨ e = -1) → (∀ k, (p (2 + k + 1) : ℤ) = 2 * p (2 + k) - e) →
        ∀ j, (p (2 + j) : ℤ) = 2 ^ j * (q - e) + e := by
      intro e _ hs j; induction j with
      | zero => simp [hq]
      | succ k ih => rw [← add_assoc, hs, ih, pow_succ]; ring
    rcases (show q % 3 = 1 ∨ q % 3 = 2 by omega) with h | h
    · refine ⟨1, by simp, step 1 (by simp) fun k => ?_⟩
      have := hmod k; have := hmod (k + 1); rw [← add_assoc] at this; have := hrec (2 + k); omega
    · refine ⟨-1, by simp, step (-1) (by simp) fun k => ?_⟩
      have := hmod k; have := hmod (k + 1); rw [← add_assoc] at this; have := hrec (2 + k); omega
  have : Fact q.Prime := ⟨hq ▸ hp 2⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this; omega
  have := congrArg (Int.cast : ℤ → ZMod q) (key (q - 1))
  push_cast at this
  rw [ZMod.natCast_self, ZMod.pow_card_sub_one_eq_one h2ne] at this
  have hdiv : q ∣ p (2 + (q - 1)) := by
    rw [← ZMod.natCast_eq_zero_iff, this]; ring
  have hgt : q < p (2 + (q - 1)) := by
    have := hmono (show 2 < 2 + (q - 1) by omega); rwa [hq] at this
  rcases (Nat.dvd_prime (hp (2 + (q - 1)))).1 hdiv with h | h <;> omega
