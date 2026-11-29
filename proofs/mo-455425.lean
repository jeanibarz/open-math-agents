import OMAStatements.S_mo_455425
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_455425.main := by
  refine ⟨(Equiv.addRight (1:ℝ)).bijective, ?_⟩
  have hm : StrictMono (fun x : ℝ => x ^ 101 + x ^ 3 + 17) := by
    intro a b hab
    have h1 : a ^ 101 < b ^ 101 := Odd.strictMono_pow (by decide) hab
    have h3 : a ^ 3 < b ^ 3 := Odd.strictMono_pow (by decide) hab
    show a ^ 101 + a ^ 3 + 17 < b ^ 101 + b ^ 3 + 17
    linarith
  refine ⟨hm.injective, fun y => ?_⟩
  have hc : Continuous (fun x : ℝ => x ^ 101 + x ^ 3 + 17) := by fun_prop
  set a : ℝ := min (-1) (y - 17) with ha
  set b : ℝ := max 1 (y - 17) with hb
  have hab : a ≤ b := by
    have := min_le_left (-1:ℝ) (y-17); have := le_max_left (1:ℝ) (y-17); linarith
  have hfa : a ^ 101 + a ^ 3 + 17 ≤ y := by
    have h1 : a ≤ -1 := min_le_left _ _
    have h2 : a ≤ y - 17 := min_le_right _ _
    have h3 : (-a) ^ 101 ≥ -a := le_self_pow₀ (by linarith) (by norm_num)
    have h4 : (-a) ^ 3 ≥ 0 := by
      have : (0:ℝ) ≤ -a := by linarith
      positivity
    have e1 : (-a) ^ 101 = -a ^ 101 := by ring
    have e2 : (-a) ^ 3 = -a ^ 3 := by ring
    linarith
  have hfb : y ≤ b ^ 101 + b ^ 3 + 17 := by
    have h1 : 1 ≤ b := le_max_left _ _
    have h2 : y - 17 ≤ b := le_max_right _ _
    have h3 : b ^ 101 ≥ b := le_self_pow₀ h1 (by norm_num)
    have h4 : b ^ 3 ≥ 0 := by positivity
    linarith
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hab hc.continuousOn ⟨hfa, hfb⟩
  exact ⟨x, hx⟩
