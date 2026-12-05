import OMAStatements.S_mo_134011

open Set Real Polynomial OMA.S_mo_134011

theorem dx_coeff' (P : Bivar) (k : ℕ) : (dx P).coeff k = (P.coeff k).derivative := rfl

theorem part1 (h L : ℝ × ℝ → ℝ) (hh : ContDiff ℝ 1 h) (hL : ContDiff ℝ 1 L)
    (y : ℝ → ℝ) (hy : Continuous y) (a b : ℝ) (hab : a < b)
    (hyd : ∀ t ∈ Ioo a b, HasDerivAt y (h (t,y t)) t) :
    ((∀ t ∈ Ioo a b, fderiv ℝ L (t,y t) (1,h (t,y t)) =
        L (t,y t) * vertical h (t,y t)) ↔
       (∀ t ∈ Icc a b, L (t,y t) = L (a,y a) *
        exp (∫ s in a..t, vertical h (s,y s)))) := by
  have hv : Continuous (fun t => vertical h (t, y t)) := by
    unfold vertical
    exact ((hh.continuous_fderiv (by norm_num)).comp (continuous_id.prodMk hy)).clm_apply
      continuous_const
  have hF : ∀ t, HasDerivAt (fun u => ∫ s in a..u, vertical h (s,y s)) (vertical h (t, y t)) t :=
    fun t => (hv.integral_hasStrictDerivAt a t).hasDerivAt
  have hFc : Continuous (fun u => ∫ s in a..u, vertical h (s,y s)) :=
    continuous_iff_continuousAt.2 fun t => (hF t).continuousAt
  have hu : ∀ t ∈ Ioo a b, HasDerivAt (fun t => L (t, y t))
      (fderiv ℝ L (t,y t) (1, h (t,y t))) t := by
    intro t ht
    have hγ : HasDerivAt (fun t => (t, y t)) (1, h (t,y t)) t :=
      (hasDerivAt_id t).prodMk (hyd t ht)
    exact ((hL.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t hγ
  have huc : Continuous (fun t => L (t, y t)) :=
    hL.continuous.comp (continuous_id.prodMk hy)
  constructor
  · intro hode t ht
    rcases eq_or_lt_of_le ht.1 with hta | hta
    · subst hta; simp
    have hw : ∀ x ∈ Ioo a t, HasDerivAt
        (fun s => L (s, y s) * exp (-(∫ r in a..s, vertical h (r,y r)))) (0 : ℝ) x := by
      intro x hx
      have hx' : x ∈ Ioo a b := ⟨hx.1, hx.2.trans_le ht.2⟩
      have h1 := (hu x hx').mul (hF x).neg.exp
      refine h1.congr_deriv ?_
      rw [hode x hx']
      ring
    obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_slope
      (fun s => L (s, y s) * exp (-(∫ r in a..s, vertical h (r,y r)))) (fun _ => (0:ℝ)) hta
      ((huc.mul hFc.neg.rexp).continuousOn) hw
    have hne : t - a ≠ 0 := by linarith
    have key : L (t, y t) * exp (-(∫ r in a..t, vertical h (r,y r))) = L (a, y a) := by
      have h5 : (L (t, y t) * exp (-(∫ r in a..t, vertical h (r,y r))) -
          L (a, y a) * exp (-(∫ r in a..a, vertical h (r,y r)))) / (t - a) = 0 := hc0.symm
      rw [div_eq_zero_iff] at h5
      rcases h5 with h0 | h0
      · rw [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at h0
        linarith
      · exact absurd h0 hne
    have e1 : exp (-(∫ r in a..t, vertical h (r,y r))) * exp (∫ r in a..t, vertical h (r,y r)) = 1 := by
      rw [← Real.exp_add]; simp
    calc L (t, y t) = L (t, y t) * exp (-(∫ r in a..t, vertical h (r,y r))) *
          exp (∫ r in a..t, vertical h (r,y r)) := by rw [mul_assoc, e1, mul_one]
      _ = _ := by rw [key]
  · intro hform t ht
    have hev : (fun s => L (s, y s)) =ᶠ[nhds t]
        fun s => L (a, y a) * exp (∫ r in a..s, vertical h (r,y r)) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using hform s (Ioo_subset_Icc_self hs)
    have h2 : HasDerivAt (fun s => L (a, y a) * exp (∫ r in a..s, vertical h (r,y r)))
        (L (a, y a) * (exp (∫ r in a..t, vertical h (r,y r)) * vertical h (t,y t))) t :=
      ((hF t).exp).const_mul _
    have h3 := (hu t ht).unique (h2.congr_of_eventuallyEq hev)
    rw [h3, hform t (Ioo_subset_Icc_self ht)]
    ring

theorem part2 (H P : Bivar) : dx P + H * P.derivative = P * H.derivative ↔
      ∀ k : ℕ, (P.coeff k).derivative +
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, H.coeff ij.1 * (P.coeff (ij.2+1) * (ij.2+1)) =
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, P.coeff ij.1 * (H.coeff (ij.2+1) * (ij.2+1)) := by
  rw [Polynomial.ext_iff]
  refine forall_congr' fun k => ?_
  rw [coeff_add, dx_coeff', coeff_mul, coeff_mul]
  simp [coeff_derivative]

theorem part3 (H P : Bivar) (hH : 2 ≤ H.natDegree) (hP : P ≠ 0)
    (heq : dx P + H * P.derivative = P * H.derivative) : P.natDegree = H.natDegree := by
  obtain ⟨d', hd'⟩ : ∃ d', H.natDegree = d' + 2 := ⟨H.natDegree - 2, by omega⟩
  have hH0 : H ≠ 0 := by rintro rfl; simp at hH
  have hHd : H.coeff (d'+2) ≠ 0 := by
    rw [← hd']; exact mt leadingCoeff_eq_zero.1 hH0
  have hPe : P.coeff P.natDegree ≠ 0 := mt leadingCoeff_eq_zero.1 hP
  set e := P.natDegree with he
  have hc := congrArg (fun q => q.coeff (e + (d'+1))) heq
  simp only [coeff_add] at hc
  have h1 : (dx P).coeff (e + (d'+1)) = 0 := by
    rw [dx_coeff', coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have h3 : (P * H.derivative).coeff (e + (d'+1)) =
      P.coeff e * (H.coeff (d'+2) * ((d':ℝ[X])+1+1)) := by
    rw [coeff_mul_add_eq_of_natDegree_le (le_refl e) (dg := d'+1)]
    · rw [coeff_derivative]; push_cast; try ring_nf
    · have := natDegree_derivative_le H; omega
  rw [h1, h3, zero_add] at hc
  rcases Nat.eq_zero_or_pos e with he0 | he0
  · exfalso
    have hP' : P.derivative = 0 := derivative_eq_zero.2 he0
    rw [hP', mul_zero, coeff_zero] at hc
    have hne : ((d':ℝ[X])+1+1) ≠ 0 := by
      have : (((d'+2 : ℕ)) : ℝ[X]) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      intro h0; apply this; push_cast; linear_combination h0
    exact mul_ne_zero hPe (mul_ne_zero hHd hne) hc.symm
  · obtain ⟨e', he'⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have h2 : (H * P.derivative).coeff (e + (d'+1)) =
        H.coeff (d'+2) * (P.coeff e * ((e':ℝ[X])+1)) := by
      rw [show e + (d'+1) = (d'+2) + e' by omega,
        coeff_mul_add_eq_of_natDegree_le hd'.le (dg := e')]
      · rw [coeff_derivative, he']
      · have := natDegree_derivative_le P; omega
    rw [h2] at hc
    have h4 : (H.coeff (d'+2) * P.coeff e) * ((e'+1 : ℕ) : ℝ[X]) =
        (H.coeff (d'+2) * P.coeff e) * ((d'+2 : ℕ) : ℝ[X]) := by
      push_cast; linear_combination hc
    have := mul_left_cancel₀ (mul_ne_zero hHd hPe) h4
    have := Nat.cast_injective this
    omega

theorem OMA.solution : type_of% @OMA.S_mo_134011.main := by
  refine ⟨part1, part2, part3, ?_⟩
  intro N
  refine ⟨X ^ (N+1), X ^ (N+1), by simp, by simp, ?_⟩
  have : dx ((X : Bivar) ^ (N+1)) = 0 := by
    ext k
    rw [dx_coeff', coeff_X_pow]
    split_ifs <;> simp
  rw [this]
  ring
