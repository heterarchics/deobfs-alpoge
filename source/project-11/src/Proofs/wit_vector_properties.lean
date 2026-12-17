import Proofs.witt_poly_valuation_bound
import Proofs.padic_norm_ball_bounds
import Proofs.witt_vector_teichmuller
import Proofs.witt_vector_valuation
import Proofs.witt_vector_renaming
import Proofs.witt_vector_graded_ring

namespace multivariate_polynomial_homogeneous.witt_vector_filtered_ring

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem wit_vector_counting_bound (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type)
    [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) : number_field_height_closure.witt_transfer_operator_exists p K n den num := by
  intro c t hn ht hden hnum scaled_eval_bound_2
  exact ⟨frobenius_sum_linear_map p K n den num t, fun N A => witt_poly_map_mul_inl den num t N A,
    witt_poly_map_one den num hn ht,
    fun τ t₀ γ A h0 hτ hA => witt_poly_map_valuation_bound den num hn hden hnum h0 hτ hA,
    fun b A hb hA hV => denominator_clearing_bound_witt_vector_filtered_ring den num hn ht hden hnum scaled_eval_bound_2 hb hA hV⟩

theorem wit_vector_main_result : number_field_height_closure.algebraic_hypotheses := fun p _ K _ _ n =>
  ⟨fun α β _ _ den num => wit_vector_counting_bound p K n α β den num, witt_vector_existence_for_char_p_field p K n, main_teckel_theorem p K n,
    wick_power_surjective p K n, clear p K n⟩

end multivariate_polynomial_homogeneous.witt_vector_filtered_ring
