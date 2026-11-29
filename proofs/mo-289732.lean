import OMAStatements.S_mo_289732
import Mathlib

open Polynomial Matrix


def spiderEdges : List (Fin 7 × Fin 7) := [(0,1),(2,3),(4,5),(1,6),(3,6),(5,6)]

def spider : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun a b => (a, b) ∈ spiderEdges

instance : DecidableRel spider.Adj := fun a b => by unfold spider; infer_instance

theorem spider_card : spider.edgeFinset.card = 6 := by decide

theorem spider_tree : spider.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · have a01 : spider.Adj 0 1 := by decide
    have a23 : spider.Adj 2 3 := by decide
    have a45 : spider.Adj 4 5 := by decide
    have a16 : spider.Adj 1 6 := by decide
    have a36 : spider.Adj 3 6 := by decide
    have a56 : spider.Adj 5 6 := by decide
    have h6 : ∀ v, spider.Reachable v 6 := by
      intro v
      fin_cases v
      · exact a01.reachable.trans a16.reachable
      · exact a16.reachable
      · exact a23.reachable.trans a36.reachable
      · exact a36.reachable
      · exact a45.reachable.trans a56.reachable
      · exact a56.reachable
      · exact SimpleGraph.Reachable.refl _
    haveI : Nonempty (Fin 7) := ⟨6⟩
    exact ⟨fun u v => (h6 u).trans (h6 v).symm⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, spider_card]
    simp

theorem not_star : ¬ ∃ c : Fin 7, ∀ u v : Fin 7, spider.Adj u v ↔ ((u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c)) := by
  decide

theorem hdeg_spider : ∀ i : Fin 7, spider.degree i = ![1,2,1,2,1,2,3] i := by decide


noncomputable def Lmat : Matrix (Fin 7) (Fin 7) ℝ :=
  !![1,-1,0,0,0,0,0;
     -1,2,0,0,0,0,-1;
     0,0,1,-1,0,0,0;
     0,0,-1,2,0,0,-1;
     0,0,0,0,1,-1,0;
     0,0,0,0,-1,2,-1;
     0,-1,0,-1,0,-1,3]

noncomputable def Pm : Matrix (Fin 7) (Fin 7) ℝ :=
  !![0,1,0,0,0,1,0;
     1,0,0,0,1,0,0;
     0,-1,0,1,0,1,0;
     -1,0,1,0,1,0,0;
     0,0,0,-1,0,1,0;
     0,0,-1,0,1,0,0;
     0,0,0,0,0,0,1]

noncomputable def Pinv : Matrix (Fin 7) (Fin 7) ℝ :=
  !![0,2/3,0,-1/3,0,-1/3,0;
     2/3,0,-1/3,0,-1/3,0,0;
     0,1/3,0,1/3,0,-2/3,0;
     1/3,0,1/3,0,-2/3,0,0;
     0,1/3,0,1/3,0,1/3,0;
     1/3,0,1/3,0,1/3,0,0;
     0,0,0,0,0,0,1]

theorem PPinv : Pm * Pinv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, Pm, Pinv] <;> norm_num

theorem PinvP : Pinv * Pm = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, Pm, Pinv] <;> norm_num

def Qm : Matrix (Fin 2) (Fin 2) ℝ := !![2,-1;-1,1]
def Sm : Matrix (Fin 3) (Fin 3) ℝ := !![2,-1,-1;-1,1,0;-3,0,3]

def eqv : Fin 2 ⊕ (Fin 2 ⊕ Fin 3) ≃ Fin 7 :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

noncomputable def Bm : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.reindex eqv eqv (Matrix.fromBlocks Qm 0 0 (Matrix.fromBlocks Qm 0 0 Sm))

noncomputable def Blit : Matrix (Fin 7) (Fin 7) ℝ :=
  !![2,-1,0,0,0,0,0;
     -1,1,0,0,0,0,0;
     0,0,2,-1,0,0,0;
     0,0,-1,1,0,0,0;
     0,0,0,0,2,-1,-1;
     0,0,0,0,-1,1,0;
     0,0,0,0,-3,0,3]

theorem Bm_eq : Bm = Blit := by
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | simp [Bm, Blit, eqv, Qm, Sm, Matrix.fromBlocks]

theorem Lmat_eq : Lmat = Pm * Blit * Pinv := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, Pm, Pinv, Blit, Lmat] <;> norm_num

theorem Qcp : Qm.charpoly = X ^ 2 - 3 * X + 1 := by
  rw [Matrix.charpoly_fin_two]
  simp [Qm, Matrix.trace_fin_two, Matrix.det_fin_two]
  have c2 : (C (2:ℝ) : ℝ[X]) = 2 := map_ofNat C 2
  rw [c2]; ring

theorem Scp : Sm.charpoly = X * (X ^ 2 - 6 * X + 7) := by
  simp [Matrix.charpoly, Matrix.det_fin_three, Sm]
  have c2 : (C (2:ℝ) : ℝ[X]) = 2 := map_ofNat C 2
  have c3 : (C (3:ℝ) : ℝ[X]) = 3 := map_ofNat C 3
  rw [c2, c3]; ring

theorem cp : Lmat.charpoly = X * (X ^ 2 - 6 * X + 7) * (X ^ 2 - 3 * X + 1) ^ 2 := by
  have hu : Pm⁻¹ = Pinv := Matrix.inv_eq_right_inv PPinv
  let M : (Matrix (Fin 7) (Fin 7) ℝ)ˣ := ⟨Pm, Pinv, PPinv, PinvP⟩
  have h1 : (M.val * Blit * M.val⁻¹).charpoly = Blit.charpoly := Matrix.charpoly_units_conj M Blit
  have hM : M.val = Pm := rfl
  rw [hM, hu, ← Lmat_eq] at h1
  rw [h1, ← Bm_eq, Bm, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_fromBlocks_zero₁₂, Qcp, Scp]
  ring


noncomputable def r1 : ℝ := (3 - Real.sqrt 5) / 2
noncomputable def r2 : ℝ := (3 + Real.sqrt 5) / 2

noncomputable def sset : Multiset ℝ := {0, 3 - Real.sqrt 2, 3 + Real.sqrt 2, r1, r1, r2, r2}

theorem sq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem sq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem key (a b : ℝ) : ((X - C a) * (X - C b) : ℝ[X]) = X ^ 2 - C (a + b) * X + C (a * b) := by
  simp only [C_add, C_mul]; ring

theorem q3 : ((X - C r1) * (X - C r2) : ℝ[X]) = X ^ 2 - 3 * X + 1 := by
  rw [key]
  have h1 : r1 + r2 = 3 := by unfold r1 r2; ring
  have h2 : r1 * r2 = 1 := by unfold r1 r2; nlinarith [sq5]
  rw [h1, h2, map_ofNat C 3, C_1]

theorem q6 : ((X - C (3 - Real.sqrt 2)) * (X - C (3 + Real.sqrt 2)) : ℝ[X]) = X ^ 2 - 6 * X + 7 := by
  rw [key]
  have h1 : (3 - Real.sqrt 2) + (3 + Real.sqrt 2) = 6 := by ring
  have h2 : (3 - Real.sqrt 2) * (3 + Real.sqrt 2) = 7 := by nlinarith [sq2]
  rw [h1, h2]
  rw [map_ofNat C 6, map_ofNat C 7]

theorem prodeq : (X * (X ^ 2 - 6 * X + 7) * (X ^ 2 - 3 * X + 1) ^ 2 : ℝ[X]) = (sset.map fun a => X - C a).prod := by
  simp only [sset, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton, Multiset.prod_singleton]
  rw [← q3, ← q6]
  simp only [C_0, sub_zero]
  ring

theorem roots_eq : (X * (X ^ 2 - 6 * X + 7) * (X ^ 2 - 3 * X + 1) ^ 2 : ℝ[X]).roots = sset := by
  rw [prodeq]; exact Polynomial.roots_multiset_prod_X_sub_C sset

theorem r1pos : 0 < r1 := by
  unfold r1
  have : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

theorem mu2_eq : sInf {x : ℝ | x ∈ sset ∧ 0 < x} = r1 := by
  have h2a : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2b : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h5a : 2 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h5b : Real.sqrt 5 < 5 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨?_, r1pos⟩
    simp [sset]
  · rintro x ⟨hx, hpos⟩
    simp only [sset, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    unfold r1 r2 at *
    rcases hx with h | h | h | h | h | h | h <;> subst h <;> linarith

theorem count_eq : sset.count r1 = 2 := by
  have h5a : 2 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h5b : Real.sqrt 5 < 5 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2a : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2b : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  simp only [sset, Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  have e0 : r1 ≠ 0 := r1pos.ne'
  have e1 : (0:ℝ) ≠ r1 := r1pos.ne
  have e2 : r1 ≠ 3 - Real.sqrt 2 := by unfold r1; intro h; linarith
  have e3 : r1 ≠ 3 + Real.sqrt 2 := by unfold r1; intro h; linarith
  have e4 : r1 ≠ r2 := by unfold r1 r2; intro h; linarith
  simp [e0, e1, e2, e3, e4, eq_comm]

theorem adj_iff : ∀ i j : Fin 7, spider.Adj i j ↔ ((i, j) ∈ spiderEdges ∨ (j, i) ∈ spiderEdges) := by
  decide

theorem lap_eq : spider.lapMatrix ℝ = Lmat := by
  ext i j
  simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply, hdeg_spider]
  fin_cases i <;> fin_cases j <;> simp [Lmat, spiderEdges, adj_iff]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289732.main) := by
  intro h
  have hmu : OMA.S_mo_289732.mu2 spider = r1 := by
    unfold OMA.S_mo_289732.mu2
    rw [lap_eq, cp, roots_eq]
    exact mu2_eq
  have hcnt : 7 < 4 * ((spider.lapMatrix ℝ).charpoly.roots.count (OMA.S_mo_289732.mu2 spider)) := by
    rw [hmu, lap_eq, cp, roots_eq, count_eq]
    norm_num
  exact not_star (h 7 (by norm_num) spider spider_tree hcnt)
