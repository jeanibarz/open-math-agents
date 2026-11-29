import OMAStatements.S_mo_475423
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_475423.main := by
  intro h
  let S : CoxeterMatrix (Fin 2) :=
    { M := !![1, 3; 3, 1]
      isSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      diagonal := by intro i; fin_cases i <;> rfl
      off_diagonal := by intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ }
  have := congrFun (h (Fin 2) S (by intro i j; fin_cases i <;> fin_cases j <;> simp [S])
    0 (fun j => if j = 0 then 1 else 0)) 0
  have h3 : (Real.cos (Real.pi / 3) : ℂ) = 1 / 2 := by
    rw [Real.cos_pi_div_three]; push_cast; ring
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, OMA.S_mo_475423.adjacency,
    OMA.S_mo_475423.reflect, S] at this
  have h4 : Complex.cos (↑Real.pi / 3) = 1 / 2 := by
    have := Complex.ofReal_cos (Real.pi / 3)
    rw [Real.cos_pi_div_three] at this
    push_cast at this
    rw [← this]
  rw [h4] at this
  norm_num at this
