import OMAStatements.S_mo_75149
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_75149.main := by
  intro G V _ _ _ _ ρ c hc h
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨w, hw⟩ := h 2
  have hinj : Function.Injective (LinearMap.toSpanSingleton ℚ (Padic 2) (1 : Padic 2)) := by
    intro a b hab
    simpa using hab
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.toSpanSingleton ℚ (Padic 2) (1 : Padic 2)) (LinearMap.ker_eq_bot.mpr hinj)
  have h1 : φ 1 = 1 := by
    have := LinearMap.congr_fun hφ (1 : ℚ)
    simpa using this
  let L : TensorProduct ℚ V (Padic 2) →ₗ[ℚ] V :=
    (TensorProduct.rid ℚ V).toLinearMap ∘ₗ LinearMap.lTensor V φ
  refine ⟨L w, fun g => ?_⟩
  have e := congrArg L (hw g)
  have hL : ∀ x, L (TensorProduct.map (ρ g) LinearMap.id x) = ρ g (L x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [L]
    | add x y hx hy => simp [hx, hy]
  rw [map_sub, hL] at e
  simpa [L, h1] using e
