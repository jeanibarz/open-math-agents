import OMAStatements.S_oeis_a133787

-- Both sides are the trivially true proposition `∃ _ : ℕ, True`.
theorem OMA.solution : type_of% @OMA.S_oeis_a133787.main :=
  fun _ => ⟨fun _ => ⟨0, trivial⟩, fun _ => ⟨0, trivial⟩⟩
