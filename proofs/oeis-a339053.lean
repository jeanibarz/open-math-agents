import OMAStatements.S_oeis_a339053

-- Problem: A339053: a(n) = least k such that the first n-block in A339051 occurs in A339052 beginning at the k-th term.
-- Credit: @jeanibarz

open OMA.S_oeis_a339053

open Real in
lemma fm_aux (m : ℕ) : ⌊(((m + 1 : ℕ) : ℝ)) * goldenRatio⌋ - ⌊(m : ℝ) * goldenRatio⌋ - 1 =
    if 2 - goldenRatio ≤ Int.fract ((m : ℝ) * goldenRatio) then 1 else 0 := by
  have h1 := one_lt_goldenRatio
  have h2 := goldenRatio_lt_two
  have hx0 := Int.fract_nonneg ((m : ℝ) * goldenRatio)
  have hx1 := Int.fract_lt_one ((m : ℝ) * goldenRatio)
  have e : (((m + 1 : ℕ) : ℝ)) * goldenRatio = (⌊(m : ℝ) * goldenRatio⌋ : ℤ) +
      (Int.fract ((m : ℝ) * goldenRatio) + goldenRatio) := by
    have := Int.floor_add_fract ((m : ℝ) * goldenRatio)
    push_cast; linarith
  rw [e, Int.floor_intCast_add]
  split_ifs with h
  · have : ⌊Int.fract ((m : ℝ) * goldenRatio) + goldenRatio⌋ = 2 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [this]; ring
  · have : ⌊Int.fract ((m : ℝ) * goldenRatio) + goldenRatio⌋ = 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [this]; ring

open Real in
lemma u_eq (i : ℕ) : u i = if 2 - goldenRatio ≤ Int.fract (((2 * i : ℕ) : ℝ) * goldenRatio) then 1 else 0 :=
  fm_aux (2 * i)

open Real in
lemma v_eq (j : ℕ) : v j = if 2 - goldenRatio ≤ Int.fract (((2 * j + 1 : ℕ) : ℝ) * goldenRatio) then 1 else 0 :=
  fm_aux (2 * j + 1)

open Real in
lemma fract_shift (m c : ℕ) (h : Int.fract ((m : ℝ) * goldenRatio) + Int.fract ((c : ℝ) * goldenRatio) < 1) :
    Int.fract (((m + c : ℕ) : ℝ) * goldenRatio) =
      Int.fract ((m : ℝ) * goldenRatio) + Int.fract ((c : ℝ) * goldenRatio) := by
  have h0 := Int.fract_nonneg ((m : ℝ) * goldenRatio)
  have h0' := Int.fract_nonneg ((c : ℝ) * goldenRatio)
  rw [Int.fract_eq_iff]
  refine ⟨by linarith, h, ⌊(m : ℝ) * goldenRatio⌋ + ⌊(c : ℝ) * goldenRatio⌋, ?_⟩
  have := Int.floor_add_fract ((m : ℝ) * goldenRatio)
  have := Int.floor_add_fract ((c : ℝ) * goldenRatio)
  push_cast; linarith

open Real in
lemma fract_shift_wrap (m c : ℕ) (h : 1 ≤ Int.fract ((m : ℝ) * goldenRatio) + Int.fract ((c : ℝ) * goldenRatio)) :
    Int.fract (((m + c : ℕ) : ℝ) * goldenRatio) =
      Int.fract ((m : ℝ) * goldenRatio) + Int.fract ((c : ℝ) * goldenRatio) - 1 := by
  have h0 := Int.fract_lt_one ((m : ℝ) * goldenRatio)
  have h0' := Int.fract_lt_one ((c : ℝ) * goldenRatio)
  rw [Int.fract_eq_iff]
  refine ⟨by linarith, by linarith, ⌊(m : ℝ) * goldenRatio⌋ + ⌊(c : ℝ) * goldenRatio⌋ + 1, ?_⟩
  have := Int.floor_add_fract ((m : ℝ) * goldenRatio)
  have := Int.floor_add_fract ((c : ℝ) * goldenRatio)
  push_cast; linarith

open Real in
lemma lemD (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℕ, 0 < c ∧ Odd c ∧ 0 < Int.fract ((c : ℝ) * goldenRatio) ∧
      Int.fract ((c : ℝ) * goldenRatio) < ε := by
  have hirr : Irrational (2 * goldenRatio / 1) := by
    rw [div_one]
    have := goldenRatio_irrational.intCast_mul (m := 2) (by norm_num)
    simpa using this
  have hd := dense_addSubgroupClosure_pair_iff.2 hirr
  set e : ℝ := min (ε / 3) (1 / 6) with he
  have he0 : 0 < e := lt_min (by linarith) (by norm_num)
  have he1 : e ≤ ε / 3 := min_le_left _ _
  have he2 : e ≤ 1 / 6 := min_le_right _ _
  obtain ⟨z, hz, hz2⟩ := hd.exists_between (show -goldenRatio < -goldenRatio + e by linarith)
  rw [SetLike.mem_coe, AddSubgroup.mem_closure_pair] at hz
  obtain ⟨m, n, hmn⟩ := hz
  simp only [zsmul_eq_mul, mul_one] at hmn
  set d : ℝ := z + goldenRatio with hdd
  have hd0 : 0 < d := by linarith [hz2.1]
  have hde : d < e := by linarith [hz2.2]
  have hc0 : ((2 * m + 1 : ℤ) : ℝ) * goldenRatio + n = d := by
    rw [hdd, ← hmn]; push_cast; ring
  rcases le_or_gt 0 (2 * m + 1) with hpos | hneg
  · -- positive case
    refine ⟨(2 * m + 1).toNat, by omega, ?_, ?_, ?_⟩
    · exact ⟨m.toNat, by omega⟩
    all_goals
      have hcast : (((2 * m + 1).toNat : ℕ) : ℝ) = ((2 * m + 1 : ℤ) : ℝ) := by
        have : (((2 * m + 1).toNat : ℕ) : ℤ) = 2 * m + 1 := Int.toNat_of_nonneg hpos
        exact_mod_cast this
      have hf : Int.fract ((((2 * m + 1).toNat : ℕ) : ℝ) * goldenRatio) = d := by
        rw [Int.fract_eq_iff, hcast]
        exact ⟨hd0.le, by linarith, -n, by push_cast; linarith⟩
      rw [hf]
    · exact hd0
    · linarith
  · -- negative case: c1 = -(2m+1) > 0
    set c1 : ℕ := (-(2 * m + 1)).toNat with hc1
    have hc1z : (c1 : ℤ) = -(2 * m + 1) := Int.toNat_of_nonneg (by omega)
    have hc1R : (c1 : ℝ) = -((2 * m + 1 : ℤ) : ℝ) := by
      have : ((c1 : ℤ) : ℝ) = ((-(2 * m + 1) : ℤ) : ℝ) := by rw [hc1z]
      push_cast at this ⊢; linarith
    have hc1pos : 0 < c1 := by omega
    have hc1odd : Odd c1 := ⟨(-m - 1).toNat, by omega⟩
    -- c1 θ = n - d
    have hc1θ : (c1 : ℝ) * goldenRatio = (n : ℝ) - d := by
      rw [hc1R]; linarith
    -- choose odd N with N d < 1, 1 - N d < 3 d
    set M : ℕ := ⌊1 / (2 * d) - 1⌋₊ with hM
    have hr0 : 0 ≤ 1 / (2 * d) - 1 := by
      rw [sub_nonneg, le_div_iff₀ (by linarith)]; linarith
    have hM1 : (M : ℝ) ≤ 1 / (2 * d) - 1 := Nat.floor_le hr0
    have hM2 : 1 / (2 * d) - 1 < M + 1 := Nat.lt_floor_add_one _
    have hN1 : ((2 * M + 1 : ℕ) : ℝ) * d ≤ 1 - d := by
      have : ((2 * M + 1 : ℕ) : ℝ) ≤ 1 / d - 1 := by
        push_cast
        have : 1 / (2 * d) = (1 / d) / 2 := by field_simp
        linarith
      calc ((2 * M + 1 : ℕ) : ℝ) * d ≤ (1 / d - 1) * d := by gcongr
        _ = 1 - d := by field_simp
    have hN2 : 1 - 3 * d < ((2 * M + 1 : ℕ) : ℝ) * d := by
      have : 1 / d - 3 < ((2 * M + 1 : ℕ) : ℝ) := by
        push_cast
        have : 1 / (2 * d) = (1 / d) / 2 := by field_simp
        linarith
      calc 1 - 3 * d = (1 / d - 3) * d := by field_simp
        _ < ((2 * M + 1 : ℕ) : ℝ) * d := by gcongr
    refine ⟨c1 * (2 * M + 1), by positivity, hc1odd.mul ⟨M, rfl⟩, ?_⟩
    have hf : Int.fract (((c1 * (2 * M + 1) : ℕ) : ℝ) * goldenRatio) =
        1 - ((2 * M + 1 : ℕ) : ℝ) * d := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by nlinarith, ((2 * M + 1 : ℕ) : ℤ) * n - 1, ?_⟩
      push_cast
      have : ((c1 : ℝ)) * goldenRatio = n - d := hc1θ
      calc ((c1 : ℝ) * ((2 * (M : ℝ) + 1)) * goldenRatio) - (1 - (2 * (M : ℝ) + 1) * d)
          = (2 * (M : ℝ) + 1) * ((c1 : ℝ) * goldenRatio) - 1 + (2 * (M : ℝ) + 1) * d := by ring
        _ = _ := by rw [this]; ring
    rw [hf]
    constructor <;> linarith

open Real in
lemma lemW (p q : ℝ) (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) :
    ∃ i : ℕ, p < Int.fract (((2 * i : ℕ) : ℝ) * goldenRatio) ∧
      Int.fract (((2 * i : ℕ) : ℝ) * goldenRatio) < q := by
  obtain ⟨c, hc0, -, hδ0, hδ⟩ := lemD ((q - p) / 2) (by linarith)
  set δ := Int.fract ((c : ℝ) * goldenRatio) with hδdef
  set j : ℕ := ⌊p / (2 * δ)⌋₊ + 1 with hj
  have hj1 : p / (2 * δ) < j := by
    rw [hj]; push_cast; exact Nat.lt_floor_add_one _
  have hj2 : (j : ℝ) ≤ p / (2 * δ) + 1 := by
    rw [hj]; push_cast
    have := Nat.floor_le (show 0 ≤ p / (2 * δ) by positivity)
    linarith
  have h1 : p < 2 * δ * j := by
    rw [div_lt_iff₀ (by positivity)] at hj1; linarith
  have h2 : 2 * δ * j ≤ p + 2 * δ := by
    have := mul_le_mul_of_nonneg_left hj2 (show 0 ≤ 2 * δ by positivity)
    have e : 2 * δ * (p / (2 * δ) + 1) = p + 2 * δ := by field_simp
    linarith
  refine ⟨c * j, ?_⟩
  have hf : Int.fract (((2 * (c * j) : ℕ) : ℝ) * goldenRatio) = 2 * δ * j := by
    rw [Int.fract_eq_iff]
    refine ⟨by positivity, by linarith, 2 * j * ⌊(c : ℝ) * goldenRatio⌋, ?_⟩
    have := Int.floor_add_fract ((c : ℝ) * goldenRatio)
    push_cast
    rw [← hδdef] at this
    have e : (2 * ((c : ℝ) * j)) * goldenRatio = 2 * j * ((c : ℝ) * goldenRatio) := by ring
    rw [e]
    nlinarith
  rw [hf]
  constructor <;> linarith

lemma exists_eps (x : ℕ → ℝ) (t : ℝ) (hx : ∀ i, x i < 1) (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i < n, (x i < t → x i + ε < t) ∧ (t ≤ x i → x i + ε < 1) := by
  induction n with
  | zero => exact ⟨1, one_pos, by simp⟩
  | succ n ih =>
    obtain ⟨ε, hε, h⟩ := ih
    have hn : 0 < (if x n < t then t - x n else 1 - x n) := by
      split_ifs with h
      · linarith
      · linarith [hx n]
    refine ⟨min ε (if x n < t then t - x n else 1 - x n) / 2, by positivity [lt_min hε hn], ?_⟩
    intro i hi
    have hm1 := min_le_left ε (if x n < t then t - x n else 1 - x n)
    have hm2 := min_le_right ε (if x n < t then t - x n else 1 - x n)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · obtain ⟨a, b⟩ := h i hi
      exact ⟨fun h => by linarith [a h, lt_min hε hn], fun h => by linarith [b h, lt_min hε hn]⟩
    · subst hi
      by_cases hc : x i < t
      · simp only [if_pos hc] at hm2 hn ⊢
        exact ⟨fun _ => by linarith [lt_min hε hn], fun h => by linarith⟩
      · simp only [if_neg hc] at hm2 hn ⊢
        exact ⟨fun h => absurd h hc, fun _ => by linarith [lt_min hε hn]⟩

open Real in
lemma partA (n : ℕ) : ∃ k : ℕ, 1 ≤ k ∧ ∀ i < n, u i = v (k - 1 + i) := by
  have h1 := one_lt_goldenRatio
  have h2 := goldenRatio_lt_two
  obtain ⟨ε, hε, h⟩ := exists_eps (fun i => Int.fract (((2 * i : ℕ) : ℝ) * goldenRatio))
    (2 - goldenRatio) (fun i => Int.fract_lt_one _) n
  obtain ⟨c, hc0, ⟨s, hs⟩, hδ0, hδ⟩ := lemD ε hε
  refine ⟨s + 1, by omega, fun i hi => ?_⟩
  obtain ⟨a, b⟩ := h i hi
  have hx0 := Int.fract_nonneg (((2 * i : ℕ) : ℝ) * goldenRatio)
  have hidx : 2 * (s + 1 - 1 + i) + 1 = 2 * i + c := by omega
  rw [u_eq, v_eq, hidx]
  by_cases hc : Int.fract (((2 * i : ℕ) : ℝ) * goldenRatio) < 2 - goldenRatio
  · have hlt := a hc
    have hsh := fract_shift (2 * i) c (by linarith)
    rw [hsh]
    rw [if_neg (not_le.2 hc), if_neg (not_le.2 (by linarith))]
  · have hge : 2 - goldenRatio ≤ Int.fract (((2 * i : ℕ) : ℝ) * goldenRatio) := not_lt.1 hc
    have hlt := b hge
    have hsh := fract_shift (2 * i) c (by linarith)
    rw [hsh, if_pos hge, if_pos (by linarith)]

open Real in
lemma partB (s : ℕ) : ∃ i : ℕ, u i ≠ v (s + i) := by
  have h1 := one_lt_goldenRatio
  have h2 := goldenRatio_lt_two
  set c : ℕ := 2 * s + 1 with hc
  set δ := Int.fract ((c : ℝ) * goldenRatio) with hδdef
  have hδ1 : δ < 1 := Int.fract_lt_one _
  have hδ0' : 0 ≤ δ := Int.fract_nonneg _
  have hδ0 : 0 < δ := by
    rcases hδ0'.lt_or_eq with h | h
    · exact h
    · exfalso
      have hirr : Irrational ((c : ℝ) * goldenRatio) :=
        goldenRatio_irrational.natCast_mul (by omega)
      have := Int.floor_add_fract ((c : ℝ) * goldenRatio)
      rw [← hδdef, ← h, add_zero] at this
      exact hirr.ne_int _ this.symm
  have hidx : 2 * (s + 0) + 1 = 2 * 0 + c := by omega
  have key : ∀ i : ℕ, 2 * (s + i) + 1 = 2 * i + c := fun i => by omega
  suffices H : ∃ i : ℕ, ¬ ((if 2 - goldenRatio ≤ Int.fract (((2 * i : ℕ) : ℝ) * goldenRatio) then (1 : ℤ) else 0) =
      if 2 - goldenRatio ≤ Int.fract (((2 * i + c : ℕ) : ℝ) * goldenRatio) then (1 : ℤ) else 0) by
    obtain ⟨i, hi⟩ := H
    refine ⟨i, ?_⟩
    rw [u_eq, v_eq, key]
    exact hi
  by_cases hcase : 2 - goldenRatio + δ < 1
  · obtain ⟨i, hi1, hi2⟩ := lemW (max (2 - goldenRatio - δ) 0) (2 - goldenRatio) (le_max_right _ _)
      (max_lt (by linarith) (by linarith)) (by linarith)
    refine ⟨i, ?_⟩
    have hx := lt_of_le_of_lt (le_max_left _ _) hi1
    have hsh := fract_shift (2 * i) c (by linarith)
    rw [hsh, if_neg (not_le.2 hi2), if_pos (by linarith)]
    norm_num
  · obtain ⟨i, hi1, hi2⟩ := lemW (2 - goldenRatio) (min 1 (2 - goldenRatio + 1 - δ)) (by linarith)
      (lt_min (by linarith) (by linarith)) (min_le_left _ _)
    refine ⟨i, ?_⟩
    have hx := lt_of_lt_of_le hi2 (min_le_right _ _)
    have hsh := fract_shift_wrap (2 * i) c (by linarith)
    rw [hsh, if_pos hi1.le, if_neg (by linarith)]
    norm_num

theorem mainAux : Set.Infinite (a '' Set.Ici 1) := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  -- witnesses killing all small k
  have hkill : ∀ N : ℕ, ∃ n : ℕ, ∀ s < N, ∃ i < n, u i ≠ v (s + i) := by
    intro N
    induction N with
    | zero => exact ⟨0, by simp⟩
    | succ N ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨i, hi⟩ := partB N
      refine ⟨max n (i + 1), fun s hs => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | hs
      · obtain ⟨j, hj, hj2⟩ := hn s hs
        exact ⟨j, lt_of_lt_of_le hj (le_max_left _ _), hj2⟩
      · subst hs
        exact ⟨i, lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _), hi⟩
  obtain ⟨n, hn⟩ := hkill N
  obtain ⟨k, hk1, hk2⟩ := partA (n + 1)
  have hmem : (k ∈ {k : ℕ | 1 ≤ k ∧ ∀ i < n + 1, u i = v (k - 1 + i)}) := ⟨hk1, hk2⟩
  have hne : ({k : ℕ | 1 ≤ k ∧ ∀ i < n + 1, u i = v (k - 1 + i)}).Nonempty := ⟨k, hmem⟩
  have hs := Nat.sInf_mem hne
  have hleN : a (n + 1) ≤ N := hN ⟨n + 1, by simp, rfl⟩
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨i, hi, hne2⟩ := hn (a (n + 1) - 1) (by
    have : 1 ≤ a (n + 1) := hs1
    omega)
  apply hne2
  have := hs2 i (by omega)
  have e : a (n + 1) - 1 + i = a (n + 1) - 1 + i := rfl
  exact this

theorem OMA.solution : type_of% @OMA.S_oeis_a339053.main := mainAux
