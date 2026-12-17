import Proofs.diophantine_approx_bound_4
import Proofs.coprime_unit_mod_p
import Proofs.minkowski_reduced_basis
import Proofs.bounding_constant_existence

open scoped BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.diophantine_approximation_main_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField
open bounded_height_framework_2.number_field_data (log_house)
open bounded_height_framework_2.E.diophantine_approximation_main_2 (index_type_v1 index_type_v2 zero_label nonzero_label count_bound_formula sum_lo_sq_times scaled_k_pow8 four_times_k node_scale_map weight_vector_witt_vector_weight_filtration shifted_ratio conditional_index log_scaled_ceil_bound)

theorem implies_diophantine_approximation_main_9_2 (h : division_approximation_property_algebraic_number_theory_minkowski) : approximation_existence_statement_diophantine_approximation_main_9 :=
  fun F _ _ a u hu => h F a u hu

theorem implies_diophantine_approximation_main_9_3 (hT : properties_algebraic_number_theory_minkowski) (hR : division_approximation_property_algebraic_number_theory_minkowski) (hP : main_inequality_framework) (hV : auxiliary_inequality_proposition) (radius_bound_2 : polynomial_evaluation_proposition)
    (h_covariance : polynomial_ring_homomorphism_degree_bound) (hK : auxiliary_prop_for_degree_bound) (hU : coprime_implies_unit_mod_p_diophantine_approximation_main_9_3) : implies_algebraic_number_theory_minkowski_2 := by
  intro B hA F _ _ ι κ _ _ n s k J hι hκ hn hnk hs left_kernel_of_one_minus_eps z ρ u g τ γ M hz hρ hu omega1_relation h_main_4
  classical
  obtain ⟨-, hmono, independent_on_Z, -, -⟩ := hT F
  obtain ⟨hι', hκ', -, hn', hs', degree_le_x, from_membership⟩ :=
    bounded_height_framework_2.E.diophantine_approximation_main_2.bounding_constant_existence_2 ι κ Unit n s k hι hκ (by simp only [Fintype.card_unit]; omega) hn hnk hs
  have b_le_g_sub_u : B (scaled_k_pow8 k) + 1 ≤ E.squared_polynomial_bound B k := by
    unfold E.squared_polynomial_bound scaled_k_pow8
    have hA1 : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc B (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1) := Nat.le_mul_of_pos_left _ hA1
      _ ≤ (10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h_pos_2 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le b_le_g_sub_u) ((independent_on_Z _).trans left_kernel_of_one_minus_eps)
  have aeval_homogeneous_scalar_mul_polynomial_kernel_quotient : (1 : ℝ) ≤ four_times_k k := by exact_mod_cast (show 1 ≤ four_times_k k by unfold four_times_k; omega)
  have hJ' : auxiliary_bound_gaussian_theta_transformations (B (scaled_k_pow8 k)) F ≤ four_times_k k * J :=
    ((hmono _ _ (Nat.le_of_succ_le b_le_g_sub_u)).trans left_kernel_of_one_minus_eps).trans (le_mul_of_one_le_left h_pos_2.le aeval_homogeneous_scalar_mul_polynomial_kernel_quotient)
  obtain ⟨g_nonzero_tau, hτ', intertwining_structured_decomposition_partition_3, h_m_prime_ne_zero, h_height_bound_29⟩ := hP F ι n s k hι hn hnk hs J z u g τ γ M h_pos_2 hz
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) omega1_relation h_main_4
  obtain ⟨q, hq, norm_inv_two_rat_le_one, cubic_diophantine_bound_for_helper_fn⟩ := hA F (index_type_v1 ι Unit s) (index_type_v2 κ Unit s) n s (scaled_k_pow8 k) (four_times_k k * J) hι' hκ' hn hn' hs' hJ'
    (index_injection s) (fun j => z (u j)) g (evaluation_with_poly_map n k τ u) (shifted_ratio k γ) (product_with_multiplier s z u M) hτ'
    (fun j hj => ⟨(intertwining_structured_decomposition_partition_3 j hj).1, (intertwining_structured_decomposition_partition_3 j hj).2.2.1, (intertwining_structured_decomposition_partition_3 j hj).2.2.2.1, (intertwining_structured_decomposition_partition_3 j hj).2.2.2.2.1, (intertwining_structured_decomposition_partition_3 j hj).2.2.2.2.2.1⟩)
    h_m_prime_ne_zero h_height_bound_29
  have hDiv := implies_diophantine_approximation_main_9_2 hR
  let c : ℕ → 𝓞 F := fun j => if h : z (u j) ≠ 0 then
    Classical.choose (hDiv F ((q : 𝓞 F) ^ (log_scaled_ceil_bound n k q J + finsupp_of_fin_function q (z (u j)) + 1)) (z (u j)) h) else 0
  have hc : ∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (log_scaled_ceil_bound n k q J + finsupp_of_fin_function q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ aux_diameter_fn F * w (z (u j) : F) := by
    intro j hj w
    have h := (intertwining_structured_decomposition_partition_3 j hj).2.1
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (hDiv F _ _ h) w
  have h_height_error_eq : auxiliary_bound_gaussian_theta_transformations ((10 ^ 4 * k ^ 8 * (B (scaled_k_pow8 k) + 1)) ^ 2) F ≤ J := left_kernel_of_one_minus_eps
  obtain ⟨hadm, -⟩ := hV hT F ι n s k hι hn hnk hs (B (scaled_k_pow8 k)) J z u τ q c h_height_error_eq hz
    (fun j hj => ⟨(intertwining_structured_decomposition_partition_3 j hj).2.1, (hu j hj).2.1⟩) hq norm_inv_two_rat_le_one hc
  have alg_indep_result_3 : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨g_nonzero_tau l, (hz l).2⟩
  obtain ⟨hrel, h_alg_indep_4⟩ := radius_bound_2 F ι κ n s k hι hκ hn hnk hs (E.squared_polynomial_bound B k) (B (scaled_k_pow8 k)) J z ρ u τ q c h_pos_2 b_le_g_sub_u alg_indep_result_3 hρ hq
  obtain ⟨p, hp, σ, hpq, hunit, hkp, h_forall_b_y⟩ := cubic_diophantine_bound_for_helper_fn (algebraic_value_assignment n k q J z u c) (degree_bound_assignment n k q J τ z u)
    (height_product_height_and_lattice_definitions n k τ (left_weight_function n k τ ρ) ρ u) hadm hrel h_alg_indep_4
  obtain ⟨rational_units_to_U_map, q_le_u⟩ := hU p q ((Nat.coprime_primes hq hp.out).2 (Ne.symm hpq))
  let z' : index_type_v1 ι Unit s → witt_vector_over_Zp p := fun l => (↑rational_units_to_U_map⁻¹ : witt_vector_over_Zp p) ^ degree_bound_assignment n k q J τ z u l * σ (algebraic_value_assignment n k q J z u c l)
  have hz' : ∀ l, ((q : ℕ) : witt_vector_over_Zp p) ^ degree_bound_assignment n k q J τ z u l * z' l = σ (algebraic_value_assignment n k q J z u c l) := by
    intro l
    simp only [z']
    rw [← q_le_u, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions := h_covariance F ι κ n s k τ ρ u (witt_vector_over_Zp p) σ alg_indep_result_3 (fun i => (hρ i).1.1)
  have hK2 : Witt_vector_vanishing_condition p n s (scaled_k_pow8 k) z' (height_product_height_and_lattice_definitions n k τ (left_weight_function n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u)
      (index_injection s) g (evaluation_with_poly_map n k τ u) (shifted_ratio k γ) := by
    have e : (fun i => MvPolynomial.map σ (height_product_height_and_lattice_definitions (s := s) n k τ (left_weight_function n k τ ρ) ρ u i)) =
        height_product_height_and_lattice_definitions n k τ (left_weight_function n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u := funext map_commutes_homogeneous_component_linear_forms_and_integrality_conditions.1
    rw [← e]
    exact h_forall_b_y z' hz'
  have hmt : ((q : ℕ) : witt_vector_over_Zp p) ^ log_scaled_ceil_bound n k q J * z' zero_label = 1 := (hz' zero_label).trans (map_one σ)
  have h_one_le_pow := hK ι κ n s k hι hκ hn hnk hs τ γ u g p (fun i => MvPolynomial.map σ (ρ i)) (left_weight_function n k τ ρ) alg_indep_result_3
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (intertwining_structured_decomposition_partition_3 j hj).2.2.2.2.2.2⟩) map_commutes_homogeneous_component_linear_forms_and_integrality_conditions.2 _ z' hmt hK2
  have existence_special_eigenvector : (fun l => (((q : ℕ) : witt_vector_over_Zp p) ^ log_scaled_ceil_bound n k q J) ^ sum_lo_sq_times n k τ l * z' (Sum.inl l)) = fun l => σ (z l) := by
    funext l
    rw [← pow_mul]
    exact hz' (Sum.inl l)
  rw [existence_special_eigenvector] at h_one_le_pow
  refine ⟨p, hp, σ, ?_, degree_le_x.trans hkp, h_one_le_pow⟩
  have e : σ (product_with_multiplier s z u M) = σ M * σ (∏ j : Fin s, z (u j)) := by rw [product_with_multiplier, map_mul]
  rw [e] at hunit
  exact isUnit_of_mul_isUnit_left hunit

end bounded_height_framework_2.algebraic_number_theory_minkowski.diophantine_approximation_main_2
