import OMAStatements.S_oeis_a347769

open OMA.S_oeis_a347769

theorem a347769_al0 : aliquot 0 = 0 := by simp [aliquot]

theorem a347769_al1 : aliquot 1 = 0 := by simp [aliquot]

theorem a347769_alp {p : ℕ} (hp : p.Prime) : aliquot p = 1 := by
  simp [aliquot, hp.properDivisors]

theorem a347769_inj (a : ℕ → ℕ) (h : IsA347769 a) : Function.Injective a := by
  have hlt : ∀ i n, i < n → a i ≠ a n := by
    intro i n hin
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have hi : i = 0 := by omega
      have hn1 : n = 1 := by omega
      subst hi; subst hn1
      rw [h.1, h.2.1]; omega
    · by_cases hex : ∃ j < n, a j = aliquot (a (n - 1))
      · exact ((h.2.2 n hn).2 hex).1 i hin
      · push_neg at hex
        rw [(h.2.2 n hn).1 hex]
        exact hex i hin
  intro i j hij
  rcases lt_trichotomy i j with hl | he | hg
  · exact absurd hij (hlt i j hl)
  · exact he
  · exact absurd hij.symm (hlt j i hg)

theorem a347769_surj (a : ℕ → ℕ) (h : IsA347769 a) (hcd : CatalanDickson) :
    Function.Surjective a := by
  have hinj := a347769_inj a h
  by_contra hns
  simp only [Function.Surjective, not_forall, not_exists] at hns
  obtain ⟨m0, hm⟩ := hns
  have hfin : {n : ℕ | 2 ≤ n ∧ ∃ j < n, a j = aliquot (a (n - 1))}.Finite := by
    refine Set.Finite.of_injOn (f := a) (t := Set.Iic m0) ?_ (fun x _ y _ hxy => hinj hxy)
      (Set.finite_Iic m0)
    intro n hn
    obtain ⟨hn2, hj⟩ := hn
    exact ((h.2.2 n hn2).2 hj).2 (fun j _ => hm j)
  obtain ⟨T, hT⟩ := hfin.bddAbove
  have hstep : ∀ n, T + 2 ≤ n → a n = aliquot (a (n - 1)) := by
    intro n hn
    apply (h.2.2 n (by omega)).1
    intro j hj heq
    have := hT (show n ∈ {n : ℕ | 2 ≤ n ∧ ∃ j < n, a j = aliquot (a (n - 1))} from
      ⟨by omega, j, hj, heq⟩)
    omega
  have hit : ∀ k, a (T + 2 + k) = aliquot^[k] (a (T + 2)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← ih]
      have := hstep (T + 2 + (k + 1)) (by omega)
      rwa [show T + 2 + (k + 1) - 1 = T + 2 + k by omega] at this
  obtain ⟨B, hB⟩ := hcd (a (T + 2))
  have hfu : (Set.univ : Set ℕ).Finite := by
    refine Set.Finite.of_injOn (f := fun k => a (T + 2 + k)) (t := Set.Iic B) ?_ ?_
      (Set.finite_Iic B)
    · intro k _
      show a (T + 2 + k) ≤ B
      rw [hit k]; exact hB k
    · intro x _ y _ hxy
      have := hinj hxy
      omega
  exact Set.infinite_univ hfu

theorem a347769_cd (a : ℕ → ℕ) (h : IsA347769 a) (hs : Function.Surjective a) :
    CatalanDickson := by
  have hinj := a347769_inj a h
  by_contra hcd
  simp only [CatalanDickson, not_forall, not_exists, not_le] at hcd
  obtain ⟨n, hn⟩ := hcd
  set o : ℕ → ℕ := fun k => aliquot^[k] n with ho
  have ho_succ : ∀ k, o (k + 1) = aliquot (o k) := fun k => Function.iterate_succ_apply' _ _ _
  have okey : ∀ i j, i < j → o i = o j → False := by
    intro i j hlt hij
    have hper : ∀ t, o (t + j) = o (t + i) := by
      intro t
      show aliquot^[t + j] n = aliquot^[t + i] n
      rw [Function.iterate_add_apply, Function.iterate_add_apply]
      exact congrArg _ hij.symm
    have hb : ∀ k, o k ≤ ∑ k ∈ Finset.range j, o k := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        by_cases hk : k < j
        · exact Finset.single_le_sum (f := o) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hk)
        · have e1 : k = (k - j) + j := by omega
          have e2 := hper (k - j)
          rw [← e1] at e2
          rw [e2]
          exact ih _ (by omega)
    obtain ⟨k, hk⟩ := hn (∑ k ∈ Finset.range j, o k)
    exact absurd (hb k) (not_le.2 hk)
  have oinj : Function.Injective o := by
    intro i j hij
    rcases lt_trichotomy i j with hl | he | hg
    · exact (okey i j hl hij).elim
    · exact he
    · exact (okey j i hg hij.symm).elim
  have h0 : ∀ k, o k ≠ 0 := by
    intro k hk
    have : o (k + 1) = o k := by rw [ho_succ, hk, a347769_al0]
    have := oinj this
    omega
  have h1 : ∀ k, o k ≠ 1 := by
    intro k hk
    apply h0 (k + 1)
    rw [ho_succ, hk, a347769_al1]
  have hp : ∀ k, ¬ (o k).Prime := by
    intro k hk
    apply h1 (k + 1)
    rw [ho_succ, a347769_alp hk]
  classical
  have hex : ∃ i, ∃ k, a i = o k := by
    obtain ⟨i, hi⟩ := hs (o 0)
    exact ⟨i, 0, hi⟩
  obtain ⟨k0, hk0⟩ := Nat.find_spec hex
  have hMmin : ∀ i k, a i = o k → Nat.find hex ≤ i := fun i k hik => Nat.find_min' hex ⟨k, hik⟩
  set M := Nat.find hex with hM
  have hM2 : 2 ≤ M := by
    by_contra hlt
    have : M = 0 ∨ M = 1 := by omega
    rcases this with h' | h'
    · rw [h', h.1] at hk0; exact h0 k0 hk0.symm
    · rw [h', h.2.1] at hk0; exact h1 k0 hk0.symm
  have hfollow : ∀ j, a (M + j) = o (k0 + j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j with
      | zero => simpa using hk0
      | succ j =>
        have hn2 : 2 ≤ M + (j + 1) := by omega
        have hprev : aliquot (a (M + (j + 1) - 1)) = o (k0 + (j + 1)) := by
          rw [show M + (j + 1) - 1 = M + j by omega, ih j (by omega)]
          exact (ho_succ (k0 + j)).symm
        rw [(h.2.2 (M + (j + 1)) hn2).1 ?_, hprev]
        intro i hi heq
        rw [hprev] at heq
        have hMi := hMmin i _ heq
        obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le hMi
        rw [ih i' (by omega)] at heq
        have := oinj heq
        omega
  have hsub : {p : ℕ | p.Prime} ⊆ a '' Set.Iio M := by
    intro p hpp
    obtain ⟨i, hi⟩ := hs p
    refine ⟨i, ?_, hi⟩
    by_contra hge
    have hge : M ≤ i := not_lt.1 hge
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
    rw [hfollow j] at hi
    exact hp (k0 + j) (hi ▸ hpp)
  exact Nat.infinite_setOfPred_prime (((Set.finite_Iio M).image a).subset hsub)

theorem OMA.solution : type_of% @OMA.S_oeis_a347769.main := by
  intro a h
  exact ⟨fun hb => a347769_cd a h hb.2, fun hcd => ⟨a347769_inj a h, a347769_surj a h hcd⟩⟩
