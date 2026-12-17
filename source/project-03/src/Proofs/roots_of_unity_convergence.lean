module
public import Proofs.root_of_unity_height_approx

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

theorem roots_of_unity_approximation_height_and_lattice_definitions_2 : roots_of_unity_approximation_height_and_lattice_definitions_3 := by
  intro n x hx η hη M
  have h_y_pow_ne_zero : ∀ (l : Fin n) (q : ℕ), ‖(x l ^ (M + 1)) ^ q‖ = 1 := by
    intro l q
    simp [norm_pow, hx l]
  let Y : ℕ → (Fin n → ℂ) := fun q l => (x l ^ (M + 1)) ^ q
  have hmem : ∀ q, Y q ∈ Metric.closedBall (0 : Fin n → ℂ) 1 := by
    intro q
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => (h_y_pow_ne_zero l q).le
  obtain ⟨_a, -, φ, hφ, hlim⟩ :=
    (isCompact_closedBall (0 : Fin n → ℂ) 1).tendsto_subseq hmem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq η hη
  have hd := hN (N + 1) (Nat.le_succ N)
  have hlt : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
  refine ⟨(M + 1) * (φ (N + 1) - φ N), ?_, ?_, ?_⟩
  · have h1 : 1 ≤ φ (N + 1) - φ N := by omega
    nlinarith
  · exact Nat.mul_pos (Nat.succ_pos M) (by omega)
  · intro l
    have key : ‖(x l ^ (M + 1)) ^ φ (N + 1) - (x l ^ (M + 1)) ^ φ N‖ < η := by
      rw [dist_eq_norm] at hd
      exact lt_of_le_of_lt (norm_le_pi_norm (Y (φ (N + 1)) - Y (φ N)) l) hd
    have hsplit : (x l ^ (M + 1)) ^ φ (N + 1) - (x l ^ (M + 1)) ^ φ N =
        (x l ^ (M + 1)) ^ φ N * ((x l ^ (M + 1)) ^ (φ (N + 1) - φ N) - 1) := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hlt.le]
    rw [hsplit, norm_mul, h_y_pow_ne_zero, one_mul] at key
    rwa [pow_mul]

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
