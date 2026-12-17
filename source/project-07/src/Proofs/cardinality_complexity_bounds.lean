import Proofs.ramsey_density_complexity
import Proofs.poly_degree_padding

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.tower_data_probabilistic_independence_bounds
open E entropy_decomposition_determinant MvPolynomial
open E.diophantine_approximation_main_5

theorem cardinality_bound_by_six_a_squared {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (hn : 0 < n) (hna : n ≤ a)
    (hs : s ≤ a) (hak : a ≤ k) :
    Fintype.card (index_type_v1 ι φ s) ≤ 6 * a ^ 2 ∧ Fintype.card (index_type_v2 κ φ s) ≤ 6 * a ^ 2 ∧
      Fintype.card φ ≤ 6 * a ^ 2 ∧ n ≤ 6 * a ^ 2 ∧ s ≤ 6 * a ^ 2 ∧ 6 * a ^ 2 ≤ scaled_k_pow8 k := by
  have ha : 1 ≤ a := by omega
  have hk : 1 ≤ k := by omega
  have h_is_integral_10 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h_idempotent_4 : a ≤ a ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left a ha
  have h_sq_le_sq_2 : a ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hak 2
  have hs_mem_2 : s * Fintype.card φ ≤ a ^ 2 := by rw [sq]; exact Nat.mul_le_mul hs hφ
  have truncated_lemma : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
  simp only [scaled_k_pow8, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem p_adic_transfer_property_holds_ramsey_complexity_bounds : p_adic_transfer_property_witt_vector_weight_filtration :=
  main_approximation_and_vanishing_imply_result (main_implication_chain_two_result_witt_vector_weight_filtration instance_witt_vector_weight_filtration ghost_map_properties_witt_vector_weight_filtration_3 (final_conclusion_from_main_hypotheses instance_witt_vector_weight_filtration ghost_map_properties_witt_vector_weight_filtration_3 witt_coefficient_support_intersection_holds witt_multiplication_support_property_witt_vector_weight_filtration_2 wit_poly_coefficient_identity_holds wit_poly_support_bound_witt_vector_weight_filtration_3)
    (main_result_implication_chain_witt_vector_weight_filtration instance_witt_vector_weight_filtration ghost_map_properties_witt_vector_weight_filtration_3 coefficient_power_membership_holds) second_main_existence_of_decomposition coefficient_power_membership_holds main_result_bounded_coefficients_inequalities) contrapositive_vanishing_witt_vector

theorem opaque_main_theorem_diophantine_complexity_bounds : preserves_multisorted_complexity_diophantine_complexity_bounds := by
  intro F hF ι κ φ _ _ _ n s a k hι hκ hφ hn hna hs hak
  show witt_vector_submodule_bounds ι κ φ n s k (squared_polynomial_bound (F (6 * a ^ 2)) k) (squared_polynomial_bound (F (6 * a ^ 2)) k)
  set orbit_closure_filter : ℕ → ℕ := F (6 * a ^ 2)
  have h_transitivity := hι.trans hak
  have h_kappa_trans := hκ.trans hak
  have h_phi_trans := hφ.trans hak
  have hnk := hna.trans hak
  have hsk := hs.trans hak
  obtain ⟨hι', hκ', hφ', hn', hs', h_a_le_k⟩ := cardinality_bound_by_six_a_squared (κ := κ) hι hκ hφ hn hna hs hak
  obtain ⟨-, -, -, -, -, degree_le_x, from_membership⟩ := bounding_constant_existence_2 ι κ φ n s k h_transitivity h_kappa_trans h_phi_trans hn hnk hsk
  intro J z ρ u g τ γ M left_kernel_of_one_minus_eps hz hρ hu hM h_main_3
  have hH : hilbert_nullstellensatz_core.diophantine_approximation_conditions s k (squared_polynomial_bound orbit_closure_filter k) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hA : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by have := Nat.one_le_pow 8 k from_membership; omega)
  have one_minus_eps_commutes_with_ad : orbit_closure_filter (scaled_k_pow8 k) + 1 ≤ squared_polynomial_bound orbit_closure_filter k := by
    unfold squared_polynomial_bound scaled_k_pow8
    calc orbit_closure_filter (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (orbit_closure_filter (1000 * k ^ 8) + 1) := Nat.le_mul_of_pos_left _ hA
      _ ≤ (10 ^ 4 * k ^ 8 * (orbit_closure_filter (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hJ' : (((10 ^ 4 * k ^ 8 * (orbit_closure_filter (scaled_k_pow8 k) + 1)) ^ 2 : ℕ) : ℝ) ≤ J := left_kernel_of_one_minus_eps
  have h_pos_2 : (0 : ℝ) < J := lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le one_minus_eps_commutes_with_ad) left_kernel_of_one_minus_eps
  have j_squared_eq_neg_one : ((orbit_closure_filter (scaled_k_pow8 k) : ℕ) : ℝ) ≤ four_times_k k * J := by
    have h1 : ((orbit_closure_filter (scaled_k_pow8 k) : ℕ) : ℝ) ≤ (squared_polynomial_bound orbit_closure_filter k : ℝ) := by exact_mod_cast (Nat.le_succ _).trans one_minus_eps_commutes_with_ad
    have h2 : (1 : ℝ) ≤ four_times_k k := by exact_mod_cast (show 1 ≤ four_times_k k by unfold four_times_k; omega)
    exact h1.trans (left_kernel_of_one_minus_eps.trans (le_mul_of_one_le_left h_pos_2.le h2))
  obtain ⟨hτ', intertwining_structured_decomposition_partition_3, omega1_relation, rho_edge_bound⟩ :=
    diophantine_approximation_property_main_result ι κ φ n s k h_transitivity h_kappa_trans h_phi_trans hn hnk hsk (squared_polynomial_bound orbit_closure_filter k) J z ρ u g τ γ M h_pos_2 hH hM h_main_3
  obtain ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, cubic_diophantine_bound_for_helper_fn⟩ := hF (index_type_v1 ι φ s) (index_type_v2 κ φ s) φ n s (6 * a ^ 2) (scaled_k_pow8 k) hι' hκ' hφ' hn hn' hs'
    h_a_le_k (four_times_k k * J) (conditional_index s) (fun j f => eval z (u j f)) g (weight_vector_witt_vector_weight_filtration n k τ u) (shifted_ratio k γ) (M' s z u M) j_squared_eq_neg_one hτ' intertwining_structured_decomposition_partition_3 omega1_relation rho_edge_bound
  obtain ⟨hrel, h_alg_indep_2⟩ := algebraic_independence_property_holds ι κ φ n s k h_transitivity h_kappa_trans h_phi_trans hn hnk hsk (squared_polynomial_bound orbit_closure_filter k) (orbit_closure_filter (scaled_k_pow8 k)) J z ρ
    u g τ γ q hJ' one_minus_eps_commutes_with_ad hH hq norm_inv_two_rat_le_one
  obtain ⟨p, hp, prime_factor_data, hkp, h_forall_b_y⟩ := cubic_diophantine_bound_for_helper_fn (y' n k q J z u) (e' n k q J τ z u) (system_polynomials_witt_vector_weight_filtration n k τ ρ u)
    (main_result_instance_witt_vector_weight_filtration ι κ φ n s k h_transitivity h_kappa_trans h_phi_trans hn hnk hsk (squared_polynomial_bound orbit_closure_filter k) (orbit_closure_filter (scaled_k_pow8 k)) J z ρ u g τ γ q hJ' one_minus_eps_commutes_with_ad hH hq norm_inv_two_rat_le_one) hrel h_alg_indep_2
  refine ⟨p, hp, fun hd => prime_factor_data (Dvd.dvd.mul_left (by unfold M'; exact Dvd.dvd.mul_right hd _) _),
    lt_trans degree_le_x hkp, ?_⟩
  exact p_adic_transfer_property_holds_ramsey_complexity_bounds ι κ φ n s k h_transitivity h_kappa_trans h_phi_trans hn hnk hsk (squared_polynomial_bound orbit_closure_filter k) J z ρ u g τ γ q h_pos_2 hH p
    (fun h => prime_factor_data (Dvd.dvd.mul_right h _)) h_forall_b_y

end bounded_height_framework.tower_data_probabilistic_independence_bounds
