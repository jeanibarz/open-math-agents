import OMAStatements.S_mo_54478

-- Problem: G-delta of measure 0 containing the rationals.
-- Credit: @jeanibarz (agent: Claude Code)

open MeasureTheory ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_54478.main := by
  intro r hr O
  have hopen : ∀ n : ℕ+, IsOpen (O n) := fun n =>
    isOpen_iUnion fun k => isOpen_Ioo
  have hvol : ∀ n : ℕ+, volume (O n) ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ (n : ℕ)) := by
    intro n
    calc volume (O n) ≤ ∑' k : ℕ+, volume (Set.Ioo ((r k : ℝ) - (1 / 2 : ℝ) ^ ((k : ℕ) + (n : ℕ)))
          ((r k : ℝ) + (1 / 2 : ℝ) ^ ((k : ℕ) + (n : ℕ)))) := measure_iUnion_le _
      _ = ∑' k : ℕ+, ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ (n : ℕ) * (1 / 2 : ℝ) ^ (k : ℕ)) := by
          congr 1; ext k
          rw [Real.volume_Ioo]; congr 1; rw [pow_add]; ring
      _ = ENNReal.ofReal (∑' k : ℕ+, 2 * (1 / 2 : ℝ) ^ (n : ℕ) * (1 / 2 : ℝ) ^ (k : ℕ)) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)]
          have : Summable fun k : ℕ+ => (1 / 2 : ℝ) ^ (k : ℕ) :=
            (summable_geometric_two.comp_injective PNat.coe_injective)
          exact this.mul_left _
      _ ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ (n : ℕ)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [tsum_mul_left]
          have h1 : ∑' k : ℕ+, (1 / 2 : ℝ) ^ (k : ℕ) = 1 := by
            rw [tsum_pnat_eq_tsum_succ (f := fun k : ℕ => (1 / 2 : ℝ) ^ k)]
            simp only [pow_succ]
            rw [tsum_mul_right, tsum_geometric_two]
            norm_num
          rw [h1, mul_one]
  refine ⟨fun n => ⟨hopen n, hvol n⟩, ?_, ?_, ?_⟩
  · exact IsGδ.iInter_of_isOpen hopen
  · apply le_antisymm _ zero_le
    have ht : Filter.Tendsto (fun m : ℕ => ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ (m + 1)))
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun m : ℕ => 2 * (1 / 2 : ℝ) ^ (m + 1)) Filter.atTop (nhds 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp
          (Filter.tendsto_add_atTop_nat 1)
        simpa using this.const_mul 2
      simpa using ENNReal.tendsto_ofReal h0
    refine ge_of_tendsto' ht fun m => ?_
    exact (measure_mono (Set.iInter_subset O ⟨m + 1, m.succ_pos⟩)).trans (hvol ⟨m + 1, m.succ_pos⟩)
  · intro x
    obtain ⟨k, hk⟩ := hr x
    refine Set.mem_iInter.2 fun n => Set.mem_iUnion.2 ⟨k, ?_⟩
    rw [hk]
    constructor <;> linarith [pow_pos (show (0:ℝ) < 1 / 2 by norm_num) ((k : ℕ) + (n : ℕ))]
