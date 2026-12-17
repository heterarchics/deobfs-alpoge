module
public import Proofs.isotropic_vectors_mod_p

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 Matrix

theorem matrix_invertible_det_and_entry_nonzero {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) : J.det ≠ 0 ∧ J 1 0 ≠ 0 := by
  refine ⟨by simpa using left_kernel_of_one_minus_eps.2 0, fun h0 => left_kernel_of_one_minus_eps.2 (J 0 0) ?_⟩
  have hd_one_one : J 1 1 = -J 0 0 := by
    have h := left_kernel_of_one_minus_eps.1
    rw [Matrix.trace_fin_two] at h
    linear_combination h
  rw [Matrix.det_fin_two, h0, hd_one_one]
  ring

theorem nonvanishing_double_sum_implies_character_sum (h : nonvanishing_double_sum) : nonvanishing_character_sum_valuation_height_bounds_5_2 := by
  intro p _ K _ ψ J s V Z ν c hψ hp left_kernel_of_one_minus_eps hs kernel_nonzero hg hV h_kernel_nonzero_3 hν norm_eq_nu morphism_evaluation_at_points hc
  obtain ⟨det_bound_divisibility, eval_sum_result⟩ := matrix_invertible_det_and_entry_nonzero left_kernel_of_one_minus_eps
  exact h p K ψ J s V Z ν c hψ hp left_kernel_of_one_minus_eps.1 det_bound_divisibility eval_sum_result hs kernel_nonzero hg hV h_kernel_nonzero_3 hν norm_eq_nu morphism_evaluation_at_points hc

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
