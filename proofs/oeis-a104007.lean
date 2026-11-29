import OMAStatements.S_oeis_a104007
import Mathlib

/-!
# A104007: denominators of the coefficients of x^2 (1 - exp(-2x))^(-2)

With `B(t) = t / (exp t - 1)` the Bernoulli generating series, `u⁻¹ = (1/2) B(-2x)`, and the
identity `B^2 = B - t B - t B'` gives the odd coefficients `2^(2n-1) B_(2n) / (2n)!`, which equal
`zeta(2n) / pi^(2n)` up to sign.
-/

open PowerSeries OMA.S_oeis_a104007

namespace A104007Proof

theorem bsq : (bernoulliPowerSeries ℚ) ^ 2 = bernoulliPowerSeries ℚ - X * bernoulliPowerSeries ℚ
    - X * d⁄dX ℚ (bernoulliPowerSeries ℚ) := by
  set B := bernoulliPowerSeries ℚ with hBdef
  have hB : B * (exp ℚ - 1) = X := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have h1 : B * exp ℚ = B + X := by linear_combination hB
  have h2 := congrArg (d⁄dX ℚ) hB
  rw [Derivation.leibniz, derivative_X, map_sub, derivative_exp, derivative_one] at h2
  simp only [smul_eq_mul, sub_zero] at h2
  have h3 : d⁄dX ℚ B * (exp ℚ - 1) + B * exp ℚ = 1 := by linear_combination h2
  have h4 : B ^ 2 + X * B = B - X * d⁄dX ℚ B := by
    linear_combination B * h3 - (d⁄dX ℚ B) * hB - B * h1
  linear_combination h4

theorem Xu : (X : PowerSeries ℚ) * u = 1 - rescale (-2 : ℚ) (exp ℚ) := by
  ext n
  rcases n with _ | n
  · have h : constantCoeff (rescale (-2 : ℚ) (exp ℚ)) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply]; simp [coeff_rescale, coeff_exp]
    simp [u, h]
  · simp [u, coeff_exp, coeff_succ_X_mul, coeff_rescale]
    ring

theorem uB : u * rescale (-2 : ℚ) (bernoulliPowerSeries ℚ) = 2 := by
  have hB := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have h1 := congrArg (rescale (-2 : ℚ)) hB
  rw [map_mul, map_sub, map_one, rescale_X] at h1
  have hc : (C (2 : ℚ) : PowerSeries ℚ) = 2 := map_ofNat C 2
  have hc2 : (C (-2 : ℚ) : PowerSeries ℚ) = -2 := by rw [map_neg, hc]
  have h2 : (X : PowerSeries ℚ) * (u * rescale (-2 : ℚ) (bernoulliPowerSeries ℚ)) = X * 2 := by
    have : rescale (-2 : ℚ) (exp ℚ) - 1 = -(X * u) := by rw [Xu]; ring
    rw [this] at h1
    linear_combination -h1 - X * hc2
  exact mul_left_cancel₀ X_ne_zero h2

theorem uinv : u⁻¹ = rescale (-2 : ℚ) (bernoulliPowerSeries ℚ) * C (1 / 2 : ℚ) := by
  have h0 : constantCoeff u ≠ 0 := by simp [u]
  rw [PowerSeries.inv_eq_iff_mul_eq_one h0]
  have hc : (C (2 : ℚ) : PowerSeries ℚ) = 2 := map_ofNat C 2
  have : (C (1 / 2 : ℚ)) * 2 = 1 := by
    rw [← hc, ← map_mul]; norm_num
  calc rescale (-2 : ℚ) (bernoulliPowerSeries ℚ) * C (1 / 2 : ℚ) * u
      = (u * rescale (-2 : ℚ) (bernoulliPowerSeries ℚ)) * C (1 / 2 : ℚ) := by ring
    _ = 1 := by rw [uB]; linear_combination this

theorem coeffSq (m : ℕ) : coeff m (u⁻¹ ^ 2) =
    (-2 : ℚ) ^ m / 4 * coeff m ((bernoulliPowerSeries ℚ) ^ 2) := by
  rw [uinv, mul_pow, ← map_pow, ← map_pow, coeff_mul_C, coeff_rescale]
  ring

theorem coeffB2 (k : ℕ) : coeff (k + 1) ((bernoulliPowerSeries ℚ) ^ 2) =
    coeff (k + 1) (bernoulliPowerSeries ℚ) - coeff k (bernoulliPowerSeries ℚ)
      - (k + 1) * coeff (k + 1) (bernoulliPowerSeries ℚ) := by
  rw [bsq]
  simp only [map_sub, coeff_succ_X_mul, coeff_derivative]
  ring

theorem main_aux (n : ℕ) : (coeff (2 * n + 1) (u⁻¹ ^ 2)).den = (zetaRatio n).den := by
  rw [coeffSq, coeffB2]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : coeff 0 (bernoulliPowerSeries ℚ) = 1 := by simp [bernoulliPowerSeries]
    have h1 : coeff 1 (bernoulliPowerSeries ℚ) = -1 / 2 := by
      simp [bernoulliPowerSeries, bernoulli_one]
    simp only [mul_zero, zero_add, h0, h1, zetaRatio, if_true]
    norm_num
  · have hodd : coeff (2 * n + 1) (bernoulliPowerSeries ℚ) = 0 := by
      simp only [bernoulliPowerSeries, coeff_mk]
      rw [bernoulli_eq_zero_of_odd (by exact odd_two_mul_add_one n) (by omega)]
      simp
    have heven : coeff (2 * n) (bernoulliPowerSeries ℚ) = bernoulli (2 * n) / (2 * n).factorial := by
      simp [bernoulliPowerSeries]
    rw [hodd, heven]
    have hz : zetaRatio n = (-1) ^ (n - 1) * bernoulli (2 * n) * 2 ^ (2 * n - 1) / (2 * n).factorial := by
      simp [zetaRatio, Nat.pos_iff_ne_zero.mp hn]
    rw [hz]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have e1 : (-2 : ℚ) ^ (2 * (k + 1) + 1) = -2 ^ (2 * (k + 1) + 1) := by
      rw [Odd.neg_pow (by exact odd_two_mul_add_one _)]
    have e2 : (2 : ℚ) ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * (k + 1) - 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * (k + 1) - 1) + 2 by omega, pow_add]; ring
    have hX : (-2 : ℚ) ^ (2 * (k + 1) + 1) / 4 * (0 - bernoulli (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℚ)
          - ((2 * (k + 1) : ℕ) + 1 : ℚ) * 0) = bernoulli (2 * (k + 1)) * 2 ^ (2 * (k + 1) - 1) /
          ((2 * (k + 1)).factorial : ℚ) := by
      rw [e1, e2]; push_cast; ring
    rw [hX]
    rcases neg_one_pow_eq_or ℚ (k + 1 - 1) with h | h
    · rw [h]; congr 1; ring
    · rw [h]
      have : (-1 : ℚ) * bernoulli (2 * (k + 1)) * 2 ^ (2 * (k + 1) - 1) / ((2 * (k + 1)).factorial : ℚ)
          = -(bernoulli (2 * (k + 1)) * 2 ^ (2 * (k + 1) - 1) / ((2 * (k + 1)).factorial : ℚ)) := by ring
      rw [this, Rat.neg_den]

end A104007Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a104007.main := fun n =>
  A104007Proof.main_aux n
