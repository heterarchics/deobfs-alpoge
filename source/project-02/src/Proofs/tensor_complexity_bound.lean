import Proofs.diophantine_height_bounds_4
import Proofs.cardinality_complexity_bounds

noncomputable section
namespace bounded_height_framework.diophantine_height_bounds
open D E E.diophantine_approximation_main_4 MvPolynomial

theorem tensor_complexity_bound_diophantine_height_bounds_3_2 : tensor_complexity_bound_diophantine_height_bounds_3_3 := by
  intro ι κ φ _ _ _ n s k J₀ Q hι hκ hφ hn hnk hs hC
  obtain ⟨-, -, -, -, -, degree_le_2, from_membership⟩ := bounding_constant_existence_2 ι κ φ n s k hι hκ hφ hn hnk hs
  intro J z ρ u g τ γ M left_kernel_of_one_minus_eps hz hρ hu hM h_main_3
  have hH : hilbert_nullstellensatz_core.diophantine_approximation_conditions s k (Q + 1) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hX : 0 < (10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2 :=
    pow_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos from_membership 8)) (Nat.succ_pos Q)) 2
  have hJ' : (((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2 : ℕ) : ℝ) ≤ J := (Nat.cast_le.mpr (le_max_right J₀ _)).trans left_kernel_of_one_minus_eps
  have h_pos_2 : (0 : ℝ) < J := (Nat.cast_pos.mpr hX).trans_le hJ'
  have j_squared_eq_neg_one : ((J₀ : ℕ) : ℝ) ≤ four_times_k k * J := by
    have h1 : ((J₀ : ℕ) : ℝ) ≤ J := (Nat.cast_le.mpr (le_max_left J₀ _)).trans left_kernel_of_one_minus_eps
    have h2 : (1 : ℝ) ≤ four_times_k k := by exact_mod_cast (show 1 ≤ four_times_k k by unfold four_times_k; omega)
    exact h1.trans (le_mul_of_one_le_left h_pos_2.le h2)
  obtain ⟨hτ', intertwining_structured_decomposition_partition_3, omega1_relation, rho_edge_bound⟩ := diophantine_approximation_property_main_result ι κ φ n s k hι hκ hφ hn hnk hs (Q + 1) J z ρ u g τ γ M h_pos_2 hH hM h_main_3
  obtain ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, cubic_diophantine_bound_for_helper_fn⟩ := hC (four_times_k k * J) (conditional_index s) (fun j f => eval z (u j f)) g (weight_vector_witt_vector_weight_filtration n k τ u) (shifted_ratio k γ)
    (M' s z u M) j_squared_eq_neg_one hτ' intertwining_structured_decomposition_partition_3 omega1_relation rho_edge_bound
  obtain ⟨hrel, h_alg_indep_4⟩ := algebraic_independence_property_holds ι κ φ n s k hι hκ hφ hn hnk hs (Q + 1) Q J z ρ u g τ γ q hJ'
    le_rfl hH hq norm_inv_two_rat_le_one
  obtain ⟨p, hp, prime_factor_data, hkp, h_forall_b_y⟩ := cubic_diophantine_bound_for_helper_fn (y' n k q J z u) (e' n k q J τ z u) (system_polynomials_witt_vector_weight_filtration n k τ ρ u)
    (main_result_instance_witt_vector_weight_filtration ι κ φ n s k hι hκ hφ hn hnk hs (Q + 1) Q J z ρ u g τ γ q hJ' le_rfl hH hq norm_inv_two_rat_le_one) hrel h_alg_indep_4
  refine ⟨p, hp, fun hd => prime_factor_data (Dvd.dvd.mul_left (by unfold M'; exact Dvd.dvd.mul_right hd _) _),
    lt_trans degree_le_2 hkp, ?_⟩
  exact dynamical_system_data.p_adic_transfer_property_holds_ramsey_complexity_bounds ι κ φ n s k hι hκ hφ hn hnk hs (Q + 1) J z ρ u g τ γ q h_pos_2 hH p
    (fun h => prime_factor_data (Dvd.dvd.mul_right h _)) h_forall_b_y

end bounded_height_framework.diophantine_height_bounds
