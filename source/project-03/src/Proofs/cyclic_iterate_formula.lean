module
public import Proofs.bounded_solution_recurrence_bounds

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

private lemma iterate_shift_index (N : ℕ) (c u0 : Fin N → ℤ) (j : ℕ) :
    ∀ (k : ℕ) (hj : j < N),
      (linear_recurrence_step_height_and_lattice_definitions_2 N c)^[k] u0 ⟨j, hj⟩ = (linear_recurrence_step_height_and_lattice_definitions_2 N c)^[k + j] u0 ⟨0, by omega⟩ := by
  induction j with
  | zero => intro k hj; rfl
  | succ j ih =>
    intro k hj
    have h1 : (linear_recurrence_step_height_and_lattice_definitions_2 N c)^[k + 1] u0 ⟨j, by omega⟩ = (linear_recurrence_step_height_and_lattice_definitions_2 N c)^[k] u0 ⟨j + 1, hj⟩ := by
      rw [Function.iterate_succ_apply']
      simp [linear_recurrence_step_height_and_lattice_definitions_2, hj]
    rw [← h1, ih (k + 1) (by omega)]
    rw [show k + 1 + j = k + (j + 1) by omega]

private lemma iterate_formula_closed_form (N : ℕ) (c u0 : Fin N → ℤ) (k : ℕ) (j : Fin N) :
    (linear_recurrence_step_height_and_lattice_definitions_2 N c)^[k] u0 j = iterate_recurrence N c u0 (k + j) := by
  have hN : 0 < N := by have := j.2; omega
  simp only [iterate_recurrence, hN, ↓reduceDIte]
  rw [← iterate_shift_index N c u0 j k j.2]

theorem main_theorem_40 : solution_existence_and_uniqueness := by
  refine ⟨fun N c u0 => ⟨fun k => ?_, fun k => ?_⟩, ?_⟩
  · have h := iterate_formula_closed_form N c u0 0 k
    simpa using h.symm
  · rcases N with _ | n
    · simp [iterate_recurrence]
    · have h1 := iterate_formula_closed_form (n + 1) c u0 (k + 1) (Fin.last n)
      rw [Function.iterate_succ_apply'] at h1
      simp only [Fin.val_last, show k + 1 + n = k + (n + 1) by omega] at h1
      rw [← h1]
      simp only [linear_recurrence_step_height_and_lattice_definitions_2, Fin.val_last, lt_irrefl, dite_false, Int.cast_id]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [iterate_formula_closed_form]
  · intro R _ N c s t hs ht h0
    funext k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < N
      · exact h0 k hk
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + N := ⟨k - N, by omega⟩
        rw [hs m, ht m]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ih _ (by have := i.rev.2; omega)]

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
