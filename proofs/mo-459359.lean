import OMAStatements.S_mo_459359
import Mathlib

/-!
# Quadratic surjection between spheres

For `k > 0` the Hopf-type map `(z, w) ↦ (|z|² - |w|², 2 z conj w)` is the diagonal of a real
bilinear map and sends the unit sphere onto the unit sphere of `ℝ × ℂ^k`. For `k = 0` an
indefinite quadratic form on the circle would have a zero on the circle, which is not on the
target sphere.
-/

namespace Mo459359

open ComplexConjugate OMA.S_mo_459359

noncomputable def f (k : ℕ) (x y : Src k) : Dst k :=
  ((x.1 * conj y.1).re - ∑ i, (x.2 i * conj (y.2 i)).re,
   fun i => x.1 * conj (y.2 i) + y.1 * conj (x.2 i))

noncomputable def Bf (k : ℕ) : Src k →ₗ[ℝ] Src k →ₗ[ℝ] Dst k :=
  LinearMap.mk₂ ℝ (f k)
    (by
      intro a b c
      refine Prod.ext ?_ (funext fun i => ?_)
      · simp [f, add_mul, Finset.sum_add_distrib]; ring
      · simp [f, add_mul]; ring)
    (by
      intro r a b
      refine Prod.ext ?_ (funext fun i => ?_)
      · simp [f, Finset.mul_sum, mul_sub]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun i _ => by ring
      · simp [f]; ring)
    (by
      intro a b c
      refine Prod.ext ?_ (funext fun i => ?_)
      · simp [f, mul_add, Finset.sum_add_distrib]; ring
      · simp [f, mul_add]; ring)
    (by
      intro r a b
      refine Prod.ext ?_ (funext fun i => ?_)
      · simp [f, Finset.mul_sum, mul_sub]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun i _ => by ring
      · simp [f]; ring)

theorem diag (k : ℕ) (x : Src k) :
    Bf k x x = (Complex.normSq x.1 - ∑ i, Complex.normSq (x.2 i),
      fun i => 2 * (x.1 * conj (x.2 i))) := by
  have : Bf k x x = f k x x := rfl
  rw [this]
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp [f, Complex.mul_conj]
  · simp [f]; ring

theorem sub (k : ℕ) (x : Src k) (hx : x ∈ sourceSphere k) : Bf k x x ∈ targetSphere k := by
  rw [diag]
  obtain ⟨z, w⟩ := x
  simp only [sourceSphere, Set.mem_setOf_eq] at hx
  show (Complex.normSq z - ∑ i, Complex.normSq (w i)) ^ 2 +
    ∑ i, Complex.normSq (2 * (z * conj (w i))) = 1
  have h1 : ∑ i, Complex.normSq (2 * (z * conj (w i))) = 4 * Complex.normSq z * ∑ i, Complex.normSq (w i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : Complex.normSq 2 = 4 := by norm_num [Complex.normSq_apply]
    simp [map_mul, this]; ring
  rw [h1]
  set S := ∑ i, Complex.normSq (w i)
  have : S = 1 - Complex.normSq z := by linarith
  rw [this]; ring

theorem sup (k : ℕ) (hk : 0 < k) (y : Dst k) (hy : y ∈ targetSphere k) :
    ∃ x ∈ sourceSphere k, Bf k x x = y := by
  obtain ⟨t, v⟩ := y
  simp only [targetSphere, Set.mem_setOf_eq] at hy
  have hS : 0 ≤ ∑ i, Complex.normSq (v i) := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have ht1 : t ≤ 1 := by nlinarith
  have htm : -1 ≤ t := by nlinarith
  rcases eq_or_lt_of_le htm with h | h
  · -- t = -1, v = 0
    have hv : ∀ i, v i = 0 := by
      intro i
      have h0 : ∑ i, Complex.normSq (v i) = 0 := by rw [← h] at hy; nlinarith
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (v i))).1 h0 i (Finset.mem_univ i)
      exact Complex.normSq_eq_zero.1 this
    refine ⟨(0, fun i => if i = ⟨0, hk⟩ then 1 else 0), ?_, ?_⟩
    · simp [sourceSphere, Finset.sum_ite_eq']
    · rw [diag]
      refine Prod.ext ?_ (funext fun i => ?_)
      · simp [Finset.sum_ite_eq', ← h]
      · simp [hv i]
  · have h1t : (1 + t) ≠ 0 := by linarith
    set z : ℝ := Real.sqrt ((1 + t) / 2) with hz
    have hzpos : 0 < z := Real.sqrt_pos.2 (by linarith)
    have hz2 : z ^ 2 = (1 + t) / 2 := Real.sq_sqrt (by linarith)
    have hN : Complex.normSq (z : ℂ) = (1 + t) / 2 := by rw [Complex.normSq_ofReal, ← hz2]; ring
    have e : ∀ i, Complex.normSq (conj (v i) / (2 * (z : ℂ))) = Complex.normSq (v i) / (4 * z ^ 2) := by
      intro i
      have : Complex.normSq 2 = 4 := by norm_num [Complex.normSq_apply]
      simp [map_div₀, map_mul, this, Complex.normSq_ofReal]; ring
    have hsum : ∑ i, Complex.normSq (conj (v i) / (2 * (z : ℂ))) = (1 - t) / 2 := by
      simp only [e, ← Finset.sum_div]
      rw [hz2]
      have : ∑ i, Complex.normSq (v i) = 1 - t ^ 2 := by linarith
      rw [this]; field_simp; ring
    refine ⟨((z : ℂ), fun i => conj (v i) / (2 * z)), ?_, ?_⟩
    · simp only [sourceSphere, Set.mem_setOf_eq]
      rw [hsum, hN]; ring
    · rw [diag]
      refine Prod.ext ?_ (funext fun i => ?_)
      · show Complex.normSq (z : ℂ) - ∑ i, Complex.normSq (conj (v i) / (2 * (z : ℂ))) = t
        rw [hsum, hN]; ring
      · have hz0 : (z : ℂ) ≠ 0 := by exact_mod_cast hzpos.ne'
        simp only [map_div₀, map_mul, Complex.conj_conj, Complex.conj_ofReal, map_ofNat]
        field_simp

theorem none (B : Src 0 →ₗ[ℝ] Src 0 →ₗ[ℝ] Dst 0)
    (h : (fun x => B x x) '' sourceSphere 0 = targetSphere 0) : False := by
  have mem : ∀ y : Dst 0, y ∈ targetSphere 0 ↔ y.1 ^ 2 = 1 := by
    intro y; simp [targetSphere]
  have hsrc : ∀ x : Src 0, x ∈ sourceSphere 0 ↔ Complex.normSq x.1 = 1 := by
    intro x; simp [sourceSphere]
  have hp : (((1 : ℝ), fun _ => (0 : ℂ)) : Dst 0) ∈ targetSphere 0 := by rw [mem]; simp
  have hq : (((-1 : ℝ), fun _ => (0 : ℂ)) : Dst 0) ∈ targetSphere 0 := by rw [mem]; simp
  rw [← h] at hp hq
  obtain ⟨p, hp1, hp2⟩ := hp
  obtain ⟨q, hq1, hq2⟩ := hq
  have Qp : (B p p).1 = 1 := congrArg Prod.fst hp2
  have Qq : (B q q).1 = -1 := congrArg Prod.fst hq2
  set b : ℝ := (B p q).1 + (B q p).1 with hb
  have key : ∀ l : ℝ, (B (p + l • q) (p + l • q)).1 = 1 + b * l - l ^ 2 := by
    intro l
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Prod.fst_add,
      Prod.smul_fst, smul_eq_mul, Qp, Qq, hb]
    ring
  set l : ℝ := (b + Real.sqrt (b ^ 2 + 4)) / 2 with hl
  have hsq : Real.sqrt (b ^ 2 + 4) ^ 2 = b ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hroot : 1 + b * l - l ^ 2 = 0 := by rw [hl]; nlinarith
  set x : Src 0 := p + l • q with hx
  have hx0 : x.1 ≠ 0 := by
    intro h0
    have hx_eq : x = 0 := Prod.ext h0 (Subsingleton.elim _ _)
    have : p = -(l • q) := by rw [eq_neg_iff_add_eq_zero]; rw [← hx_eq]
    have e : (B p p).1 = l ^ 2 * (B q q).1 := by
      rw [this]; simp [map_neg, map_smul]; ring
    rw [Qp, Qq] at e
    nlinarith [sq_nonneg l]
  have hN : 0 < Complex.normSq x.1 := Complex.normSq_pos.2 hx0
  set s : ℝ := 1 / Real.sqrt (Complex.normSq x.1) with hs
  have hspos : 0 < Real.sqrt (Complex.normSq x.1) := Real.sqrt_pos.2 hN
  have hs2 : s ^ 2 * Complex.normSq x.1 = 1 := by
    rw [hs, div_pow, Real.sq_sqrt hN.le]; field_simp
  have hy : s • x ∈ sourceSphere 0 := by
    rw [hsrc]
    have : (s • x).1 = (s : ℂ) * x.1 := by simp [Complex.real_smul]
    rw [this, map_mul, Complex.normSq_ofReal]; nlinarith
  have hQ : (B (s • x) (s • x)).1 = 0 := by
    simp only [map_smul, LinearMap.smul_apply, Prod.smul_fst, smul_eq_mul]
    rw [key l]; rw [hroot]; ring
  have : (B (s • x) (s • x)) ∈ targetSphere 0 := by
    rw [← h]; exact ⟨_, hy, rfl⟩
  rw [mem, hQ] at this
  norm_num at this

end Mo459359

theorem OMA.solution : type_of% @OMA.S_mo_459359.main := by
  intro k
  constructor
  · rintro ⟨B, hB⟩
    by_contra hk
    have : k = 0 := by omega
    subst this
    exact Mo459359.none B hB
  · intro hk
    refine ⟨Mo459359.Bf k, ?_⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact Mo459359.sub k x hx
    · intro hy
      obtain ⟨x, hx, hxy⟩ := Mo459359.sup k hk y hy
      exact ⟨x, hx, hxy⟩
