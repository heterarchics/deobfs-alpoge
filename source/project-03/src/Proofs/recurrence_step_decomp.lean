module
public import Proofs.bounded_solution_recurrence_bounds

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

private lemma step_one_succ_decomposition (N : ℕ) (c v : Fin (N + 1) → ℤ) (hc : c (Fin.last N) = 0)
    (j : Fin N) :
    linear_recurrence_step_height_and_lattice_definitions_2 (N + 1) c v j.succ = linear_recurrence_step_height_and_lattice_definitions_2 N (fun i => c i.castSucc) (fun i => v i.succ) j := by
  unfold linear_recurrence_step_height_and_lattice_definitions_2
  by_cases h : j.val + 1 < N
  · have h' : j.succ.val + 1 < N + 1 := by simp only [Fin.val_succ]; omega
    rw [dite_eq_left h', dite_eq_left h]
    congr 1
  · have h' : ¬ (j.succ.val + 1 < N + 1) := by simp only [Fin.val_succ]; omega
    rw [dite_eq_right h', dite_eq_right h, Fin.sum_univ_castSucc, hc, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.rev_castSucc]

private lemma iterate_step_succ_decomposition (N : ℕ) (c u0 : Fin (N + 1) → ℤ) (hc : c (Fin.last N) = 0)
    (k : ℕ) (j : Fin N) :
    (linear_recurrence_step_height_and_lattice_definitions_2 (N + 1) c)^[k] u0 j.succ =
      (linear_recurrence_step_height_and_lattice_definitions_2 N (fun i => c i.castSucc))^[k] (fun i => u0 i.succ) j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h_sum_elim_eq : (linear_recurrence_step_height_and_lattice_definitions_2 N (fun i => c i.castSucc))^[k] (fun i => u0 i.succ) =
        fun i => (linear_recurrence_step_height_and_lattice_definitions_2 (N + 1) c)^[k] u0 i.succ := funext fun i => (ih i).symm
    rw [h_sum_elim_eq]
    exact step_one_succ_decomposition N c _ hc j

theorem namespace_instantiation_2 : recurrence_shift_when_leading_zero := by
  intro N c u0 hc k
  cases N with
  | zero =>
    have h0 : c 0 = 0 := hc
    simp [iterate_recurrence, Function.iterate_succ_apply', linear_recurrence_step_height_and_lattice_definitions_2, h0]
  | succ n =>
    have hpos : 0 < n + 1 + 1 := by omega
    have h_diag_im_lower_bound : 0 < n + 1 := by omega
    rw [iterate_recurrence, iterate_recurrence, dite_eq_left hpos, dite_eq_left h_diag_im_lower_bound, Function.iterate_succ_apply',
      ← iterate_step_succ_decomposition (n + 1) c u0 hc k ⟨0, h_diag_im_lower_bound⟩]
    unfold linear_recurrence_step_height_and_lattice_definitions_2
    split_ifs with h
    · rfl
    · simp at h

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
