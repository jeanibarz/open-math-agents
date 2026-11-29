import OMAStatements.S_mo_158015

/-!
Disproof of MathOverflow 158015: the tensor product of the graphic arrangements of two
triangles `K₃` is not graphic. Its nine hyperplanes are the kernels of `d u ⊗ d v`; they form a
3 × 3 grid in which every row and every column is a dependent triple (the matroid is the dual
of `M(K₃,₃)`). In a graphic arrangement a dependent triple of distinct hyperplanes is a
triangle of the graph, and no 9 distinct edges carry such a grid of triangles.
-/

namespace OMA.D_mo_158015

open scoped TensorProduct
open OMA.S_mo_158015

def p3 : Fin 3 → Fin 3 := ![0, 1, 0]
def q3 : Fin 3 → Fin 3 := ![1, 2, 2]

/-- The functional `x ↦ x (p3 u) - x (q3 u)` of the `u`-th edge of the triangle. -/
def d (u : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x (p3 u) - x (q3 u)
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

noncomputable def φ (u v : Fin 3) : (Fin 3 → ℝ) ⊗[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  TensorProduct.lift ((LinearMap.mul ℝ ℝ).compl₁₂ (d u) (d v))

lemma φ_tmul (u v : Fin 3) (x y : Fin 3 → ℝ) : φ u v (x ⊗ₜ y) = d u x * d v y := by
  simp [φ]

lemma φ_row (u : Fin 3) : φ u 2 = φ u 0 + φ u 1 := by
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.add_apply, φ_tmul, d, LinearMap.coe_mk, AddHom.coe_mk, p3, q3]
  simp; ring

lemma φ_col (v : Fin 3) : φ 2 v = φ 0 v + φ 1 v := by
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.add_apply, φ_tmul, d, LinearMap.coe_mk, AddHom.coe_mk, p3, q3]
  simp; ring

lemma T_le (u v : Fin 3) :
    tensorHyperplane (graphicHyperplane (p3 u) (q3 u)) (graphicHyperplane (p3 v) (q3 v)) ≤
      LinearMap.ker (φ u v) := by
  apply sup_le
  · rintro _ ⟨w, rfl⟩
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have ha : a.1 (p3 u) = a.1 (q3 u) := a.2
      simp [φ_tmul, d, ha]
    | add x y hx hy => simp only [map_add]; exact Submodule.add_mem _ hx hy
  · rintro _ ⟨w, rfl⟩
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have hb : b.1 (p3 v) = b.1 (q3 v) := b.2
      simp [φ_tmul, d, hb]
    | add x y hx hy => simp only [map_add]; exact Submodule.add_mem _ hx hy

/-- `xs u` lies on the `u`-th hyperplane of the triangle and on no other. -/
def xs : Fin 3 → Fin 3 → ℝ := ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]
def c3 : Fin 3 → ℝ := fun i => if i = 0 then 1 else if i = 1 then 0 else -1

lemma d_xs (u : Fin 3) : d u (xs u) = 0 := by
  fin_cases u <;> simp [d, xs, p3, q3]

lemma d_xs_ne (u u' : Fin 3) (h : u ≠ u') : d u' (xs u) ≠ 0 := by
  fin_cases u <;> fin_cases u' <;> simp_all [d, xs, p3, q3]

lemma d_c3 (u : Fin 3) : d u c3 ≠ 0 := by
  fin_cases u <;> simp [d, c3, p3, q3]

lemma sep (u v u' v' : Fin 3) (h : (u, v) ≠ (u', v')) :
    ∃ z, φ u v z = 0 ∧ φ u' v' z ≠ 0 := by
  by_cases hu : u = u'
  · subst hu
    have hv : v ≠ v' := fun hv => h (by rw [hv])
    exact ⟨c3 ⊗ₜ xs v, by simp [φ_tmul, d_xs],
      by simp [φ_tmul, d_c3, d_xs_ne v v' hv]⟩
  · exact ⟨xs u ⊗ₜ c3, by simp [φ_tmul, d_xs],
      by simp [φ_tmul, d_c3, d_xs_ne u u' hu]⟩

lemma ker_ne_top (u v : Fin 3) : LinearMap.ker (φ u v) ≠ ⊤ := by
  intro h
  obtain ⟨z, -, hz⟩ := sep (u + 1) v u v (by simp)
  exact hz (LinearMap.mem_ker.mp (h ▸ Submodule.mem_top))

lemma gH_ker {m : ℕ} (a b : Fin m) :
    graphicHyperplane a b = LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) a -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) b) := by
  ext x
  simp [graphicHyperplane, sub_eq_zero]

lemma gH_coatom {m : ℕ} {a b : Fin m} (h : a ≠ b) : IsCoatom (graphicHyperplane a b) := by
  rw [gH_ker]
  apply LinearMap.isCoatom_ker_of_surjective
  intro r
  exact ⟨Pi.single a r, by simp [h.symm]⟩

lemma gH_symm {m : ℕ} (a b : Fin m) : graphicHyperplane a b = graphicHyperplane b a := by
  ext x
  simp [graphicHyperplane, eq_comm]

lemma ind_eq {p q : Prop} [Decidable p] [Decidable q] :
    ((if p then (1:ℝ) else 0) = if q then 1 else 0) ↔ (p ↔ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

lemma tri {α : Type*} [DecidableEq α] {a b c d e f : α} (hab : a ≠ b) (hcd : c ≠ d)
    (hef : e ≠ f)
    (h : ∀ x : α → ℝ, x a = x b → x c = x d → x e = x f)
    (h12 : ¬(a = c ∧ b = d) ∧ ¬(a = d ∧ b = c))
    (h13 : ¬(a = e ∧ b = f) ∧ ¬(a = f ∧ b = e))
    (h23 : ¬(c = e ∧ d = f) ∧ ¬(c = f ∧ d = e)) :
    (a = c ∧ ((e = b ∧ f = d) ∨ (e = d ∧ f = b))) ∨
    (a = d ∧ ((e = b ∧ f = c) ∨ (e = c ∧ f = b))) ∨
    (b = c ∧ ((e = a ∧ f = d) ∨ (e = d ∧ f = a))) ∨
    (b = d ∧ ((e = a ∧ f = c) ∨ (e = c ∧ f = a))) := by
  have h1 := h (fun i => if i = e then 1 else 0)
  have h2 := h (fun i => if i = f then 1 else 0)
  have h3 := h (fun i => if i = a ∨ i = b then 1 else 0)
  have h4 := h (fun i => if i = c ∨ i = d then 1 else 0)
  simp only [ind_eq] at h1 h2 h3 h4
  clear h
  have F1 : e = a ∨ e = b ∨ e = c ∨ e = d := by
    by_contra hn; push Not at hn; exact hef ((h1 (by grind) (by grind)).mp trivial).symm
  have F2 : f = a ∨ f = b ∨ f = c ∨ f = d := by
    by_contra hn; push Not at hn; exact hef ((h2 (by grind) (by grind)).mpr trivial)
  have F3 : c ≠ a → c ≠ b → d ≠ a → d ≠ b → ((e = a ∨ e = b) ↔ (f = a ∨ f = b)) := by
    intro h5 h6 h7 h8; exact h3 (by simp) (by grind)
  have F4 : a ≠ c → a ≠ d → b ≠ c → b ≠ d → ((e = c ∨ e = d) ↔ (f = c ∨ f = d)) := by
    intro h5 h6 h7 h8; exact h4 (by grind) (by simp)
  clear h1 h2 h3 h4
  rcases F1 with rfl | rfl | rfl | rfl <;> rcases F2 with rfl | rfl | rfl | rfl <;> grind

lemma triF {α : Type*} {a b c d e f : α} (hab : a ≠ b) (hcd : c ≠ d) (hef : e ≠ f)
    (h : (a = c ∧ ((e = b ∧ f = d) ∨ (e = d ∧ f = b))) ∨
      (a = d ∧ ((e = b ∧ f = c) ∨ (e = c ∧ f = b))) ∨
      (b = c ∧ ((e = a ∧ f = d) ∨ (e = d ∧ f = a))) ∨
      (b = d ∧ ((e = a ∧ f = c) ∨ (e = c ∧ f = a)))) :
    (∀ w, ¬((w = a ∨ w = b) ∧ (w = c ∨ w = d) ∧ (w = e ∨ w = f))) ∧
    (∀ p q, p ≠ q → (p = a ∨ p = b ∨ p = c ∨ p = d ∨ p = e ∨ p = f) →
      (q = a ∨ q = b ∨ q = c ∨ q = d ∨ q = e ∨ q = f) →
      ((p = a ∧ q = b ∨ p = b ∧ q = a) ∨ (p = c ∧ q = d ∨ p = d ∧ q = c) ∨
        (p = e ∧ q = f ∨ p = f ∧ q = e))) := by
  rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
  refine ⟨fun w => ?_, fun p q hpq => ?_⟩ <;> grind

lemma mem6 {α : Type*} (A B : Fin 3 → Fin 3 → α) (u v : Fin 3) (w : α)
    (h : w = A u v ∨ w = B u v) :
    w = A u 0 ∨ w = B u 0 ∨ w = A u 1 ∨ w = B u 1 ∨ w = A u 2 ∨ w = B u 2 := by
  fin_cases v <;> rcases h with h | h <;> simp [h]

lemma grid {α : Type*} [DecidableEq α] (A B : Fin 3 → Fin 3 → α)
    (hAB : ∀ u v, A u v ≠ B u v)
    (hd : ∀ u v u' v', (u, v) ≠ (u', v') →
      ¬(A u v = A u' v' ∧ B u v = B u' v') ∧ ¬(A u v = B u' v' ∧ B u v = A u' v'))
    (hr : ∀ u (x : α → ℝ), x (A u 0) = x (B u 0) → x (A u 1) = x (B u 1) →
      x (A u 2) = x (B u 2))
    (hc : ∀ v (x : α → ℝ), x (A 0 v) = x (B 0 v) → x (A 1 v) = x (B 1 v) →
      x (A 2 v) = x (B 2 v)) : False := by
  have t : ∀ u v u' v' u'' v'', (u, v) ≠ (u', v') → (u, v) ≠ (u'', v'') →
      (u', v') ≠ (u'', v'') →
      (∀ x : α → ℝ, x (A u v) = x (B u v) → x (A u' v') = x (B u' v') →
        x (A u'' v'') = x (B u'' v'')) → _ :=
    fun u v u' v' u'' v'' h1 h2 h3 h =>
      tri (hAB u v) (hAB u' v') (hAB u'' v'') h (hd _ _ _ _ h1) (hd _ _ _ _ h2) (hd _ _ _ _ h3)
  obtain ⟨n0, e0⟩ := triF (hAB 0 0) (hAB 0 1) (hAB 0 2)
    (t 0 0 0 1 0 2 (by decide) (by decide) (by decide) (hr 0))
  obtain ⟨-, e1⟩ := triF (hAB 1 0) (hAB 1 1) (hAB 1 2)
    (t 1 0 1 1 1 2 (by decide) (by decide) (by decide) (hr 1))
  have s : ∀ v, ∃ w, (w = A 0 v ∨ w = B 0 v) ∧ (w = A 1 v ∨ w = B 1 v) := by
    intro v
    rcases t 0 v 1 v 2 v (by simp) (by simp) (by simp) (hc v) with
      ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨_, Or.inl rfl, Or.inl h⟩
    · exact ⟨_, Or.inl rfl, Or.inr h⟩
    · exact ⟨_, Or.inr rfl, Or.inl h⟩
    · exact ⟨_, Or.inr rfl, Or.inr h⟩
  have same : ∀ v v', ∀ w w', (w = A 0 v ∨ w = B 0 v) → (w = A 1 v ∨ w = B 1 v) →
      (w' = A 0 v' ∨ w' = B 0 v') → (w' = A 1 v' ∨ w' = B 1 v') → w = w' := by
    intro v v' w w' h1 h2 h3 h4
    by_contra hne
    have k0 := e0 w w' hne (mem6 A B _ v w h1) (mem6 A B _ v' w' h3)
    have k1 := e1 w w' hne (mem6 A B _ v w h2) (mem6 A B _ v' w' h4)
    clear e0 e1 n0 t hr hc s
    rcases k0 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    rcases k1 with (⟨h5, h6⟩ | ⟨h5, h6⟩) | (⟨h5, h6⟩ | ⟨h5, h6⟩) | (⟨h5, h6⟩ | ⟨h5, h6⟩) <;>
    first
    | exact (hd 0 _ 1 _ (by decide)).1 ⟨h5, h6⟩
    | exact (hd 0 _ 1 _ (by decide)).1 ⟨h6, h5⟩
    | exact (hd 0 _ 1 _ (by decide)).2 ⟨h5, h6⟩
    | exact (hd 0 _ 1 _ (by decide)).2 ⟨h6, h5⟩
  obtain ⟨w0, h0, h0'⟩ := s 0
  obtain ⟨w1, h1, h1'⟩ := s 1
  obtain ⟨w2, h2, h2'⟩ := s 2
  have q1 := same 0 1 w0 w1 h0 h0' h1 h1'
  have q2 := same 0 2 w0 w2 h0 h0' h2 h2'
  subst q1 q2
  exact n0 w0 ⟨h0, h1, h2⟩

end OMA.D_mo_158015

open OMA.D_mo_158015 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158015.main) := by
  intro h
  obtain ⟨m, G, e, he⟩ := h 3 3 ⊤ ⊤
  have key : ∀ u v, ∃ a b : Fin m, a ≠ b ∧
      Submodule.map e.toLinearMap (LinearMap.ker (φ u v)) =
        OMA.S_mo_158015.graphicHyperplane a b := by
    intro u v
    set T := OMA.S_mo_158015.tensorHyperplane
      (OMA.S_mo_158015.graphicHyperplane (p3 u) (q3 u))
      (OMA.S_mo_158015.graphicHyperplane (p3 v) (q3 v))
    have hmem : Submodule.map e.toLinearMap T ∈ OMA.S_mo_158015.graphicArrangement G := by
      rw [← he]
      refine ⟨T, ⟨_, ⟨p3 u, q3 u, ?_, rfl⟩, _, ⟨p3 v, q3 v, ?_, rfl⟩, rfl⟩, rfl⟩ <;>
      · fin_cases u <;> fin_cases v <;> decide
    obtain ⟨a, b, hab, heq⟩ := hmem
    have hne := G.ne_of_adj hab
    refine ⟨a, b, hne, ?_⟩
    have hc := gH_coatom hne
    rw [← heq] at hc
    have hT : IsCoatom T :=
      (OrderIso.isCoatom_iff (Submodule.orderIsoMapComap e) T).mp hc
    rw [(hT.le_iff_eq (ker_ne_top u v)).mp (T_le u v), heq]
  choose A B hAB hmap using key
  have mem : ∀ u v (x : Fin m → ℝ), x (A u v) = x (B u v) ↔ φ u v (e.symm x) = 0 := by
    intro u v x
    have := congrArg (x ∈ ·) (hmap u v)
    simp only [eq_iff_iff] at this
    rw [← LinearMap.mem_ker, ← Submodule.mem_map_equiv]
    exact this.symm.trans Iff.rfl
  refine grid A B hAB ?_ ?_ ?_
  · intro u v u' v' huv
    have hK : LinearMap.ker (φ u v) ≠ LinearMap.ker (φ u' v') := by
      intro hK
      obtain ⟨z, hz, hz'⟩ := sep u v u' v' huv
      exact hz' (LinearMap.mem_ker.mp (hK ▸ LinearMap.mem_ker.mpr hz))
    have hinj := Submodule.map_injective_of_injective e.injective
    constructor
    · rintro ⟨h1, h2⟩
      exact hK (hinj (by rw [hmap, hmap, h1, h2]))
    · rintro ⟨h1, h2⟩
      exact hK (hinj (by rw [hmap, hmap, h1, h2, gH_symm]))
  · intro u x h0 h1
    rw [mem] at h0 h1 ⊢
    rw [φ_row, LinearMap.add_apply, h0, h1, add_zero]
  · intro v x h0 h1
    rw [mem] at h0 h1 ⊢
    rw [φ_col, LinearMap.add_apply, h0, h1, add_zero]
