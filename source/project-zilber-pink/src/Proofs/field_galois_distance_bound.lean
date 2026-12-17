module
public import Proofs.recursive_approximation
public import Proofs.index_split_bijection
public import Proofs.recursive_approximation_distance
public import Proofs.galois_averaging_construction
import Proofs.vojta_integral_functional
import Proofs.zmod_approximation_lift
import Proofs.recursive_coefficient_sequence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem field_approximation_distance_bound (hR : additive_combinatorics_sieve.Field.field_galois_approximation.local_uniqueness_property L) : ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters)
    (p₀ : transcendental_witness L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : field_data_structure_field_valuation_galois (w.ext_galois_basis 1) w.supported_by_K_only)
    (C : chain_of_boxes g sc.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (G₀ e₀ ε₀ : ℝ),
    G.parameter_constraints_modular_lift_approximations w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ →
    ∀ (extended_configuration_data : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.approximation_structure_field_sieve_construction sc.ω τ' (G.modulus_exponent_shifted k) sc.n (C.S r τ').iterative_join G₀ G₀ e₀ sc.τ ε₀)
      (to_real_block_matrix : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.approximation_structure_field_sieve_construction sc.ω τ' (G.M k) sc.n (C.S r τ').iterative_join G₀ G₀ e₀ sc.τ ε₀),
      dist ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • G.family_from_modified_indexed_data w (fun r τ' => (C.S r τ').iterative_join) to_real_block_matrix))
          ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data)) ≤
        G.n * g.β / sc.T := by
  obtain ⟨c, hc⟩ := field_main_existence_recursive_approximation hR
  exact ⟨c, fun w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF extended_configuration_data to_real_block_matrix => dist_trunc_approximation_bound w G C hF G.tower_one_lower_bound G.M extended_configuration_data to_real_block_matrix
    (fun j hj => G.m_k_valid_for_k_le_n hj.le) (fun j hj => G.proj_k hj.le)
    (fun k hk => (hc w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF k hk).1)⟩

theorem field_galois_action_distance_bound (hR : additive_combinatorics_sieve.Field.field_galois_approximation.local_uniqueness_property L) : ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters)
    (p₀ : transcendental_witness L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : field_data_structure_field_valuation_galois (w.ext_galois_basis 1) w.supported_by_K_only)
    (C : chain_of_boxes g sc.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (G₀ e₀ ε₀ : ℝ),
    G.parameter_constraints_modular_lift_approximations w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ →
    ∀ (extended_configuration_data : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.approximation_structure_field_sieve_construction sc.ω τ' (G.modulus_exponent_shifted k) sc.n (C.S r τ').iterative_join G₀ G₀ e₀ sc.τ ε₀)
      (γ : equiv_relabeling_as_monodromy_matrix),
      (∀ k < G.n, loc_action γ (G.X k) = w.elementary_row_map 1 (G.X k) fun o => G.partial_product_primes k * w.twisted_module_map 1 G.R o) →
      dist ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • (γ • G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data)))
          ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data)) ≤
        2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
  obtain ⟨c, hc⟩ := field_main_existence_recursive_approximation hR
  refine ⟨c, fun w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF extended_configuration_data γ hγ => ?_⟩
  classical
  rcases Nat.eq_zero_or_pos G.n with quadratic_form_real_part_nonnegativity | hnpos
  · have h0 : G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data = 0 := by simp [family_from_indexed_data, quadratic_form_real_part_nonnegativity, span_of_finset_pairwise]
    rw [h0, smul_zero_eq_zero_indexed_family_kernel_3]
    simp [quadratic_form_real_part_nonnegativity]
  obtain ⟨γ₀, good_gamma, -, -, -, h_sixth⟩ := G.exists_good_gamma
  let ν : w.W.M.F → (w.valuation_subring_from_prime_ideal_valuation_galois_descent p₀).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X := fun y => (w.valuation_subring_from_prime_ideal_valuation_galois_descent p₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • y)
  have h_stabilizer_eigenvalue : ∀ (h : equiv_relabeling_as_monodromy_matrix) (y : w.W.M.F), ν (h • y) = (w.universal_parametrization_main p₀).eval_preserves_domain h (ν y) := by
    intro h y
    show (w.valuation_subring_from_prime_ideal_valuation_galois_descent p₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • h • y) = (w.universal_parametrization_main p₀).eval_preserves_domain h ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • y))
    rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, ← admissible_structure_entropy_decomposition_determinant.action_commutes_with_smul]
    exact w.tomasking_structure.equivariant_linear_map p₀ h (g.β.toNNReal • y)
  let x₀ := G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data
  let S₀ := span_of_finset_pairwise (Finset.range G.n ×ˢ Finset.univ) fun computable_tau : ℕ × (L ≃ₐ[ℚ] L) =>
    (extended_configuration_data (G.n - computable_tau.1) computable_tau.1 computable_tau.2).Y fun o => basis_repr_to_zmod (w.ext_galois_basis 1) (G.modulus_exponent_shifted computable_tau.1) (G.small (G.scaled_R_element 0) computable_tau.1 o)
  let S₁ := span_of_finset_pairwise (Finset.range G.n ×ˢ Finset.univ) fun computable_tau : ℕ × (L ≃ₐ[ℚ] L) =>
    (extended_configuration_data (G.n - computable_tau.1) computable_tau.1 computable_tau.2).Y fun o => basis_repr_to_zmod (w.ext_galois_basis 1) (G.modulus_exponent_shifted computable_tau.1) (G.small (G.scaled_R_element 1) computable_tau.1 o)
  let P₁ := span_of_finset_pairwise (Finset.range G.n ×ˢ Finset.univ) fun computable_tau : ℕ × (L ≃ₐ[ℚ] L) =>
    (extended_configuration_data (G.n - computable_tau.1) computable_tau.1 computable_tau.2).Y (loc_action γ₀ (loc_action γ (G.X computable_tau.1)))
  have top_nonneg : G.small (G.scaled_R_element 0) = G.small (fun _ => 0) := by
    congr 1
    funext o
    simp [scaled_R_element]
  have h_regulator_bound : γ₀ • x₀ = S₀ := by
    show γ₀ • span_of_finset_pairwise _ _ = _
    rw [smul_finite_sum]
    refine finite_sum_congruence_scaled_grid_lattice_3 fun computable_tau h_aeval_ne_zero_6 => ?_
    have hk' : computable_tau.1 < G.n := Finset.mem_range.1 (Finset.mem_product.1 h_aeval_ne_zero_6).1
    rw [(extended_configuration_data (G.n - computable_tau.1) computable_tau.1 computable_tau.2).eqv γ₀ (G.X computable_tau.1) (G.X_k_is_valid_element hk'), good_gamma computable_tau.1 hk', top_nonneg]
  have hP₁ : γ₀ • γ • x₀ = P₁ := by
    show γ₀ • γ • span_of_finset_pairwise _ _ = _
    rw [smul_finite_sum, smul_finite_sum]
    refine finite_sum_congruence_scaled_grid_lattice_3 fun computable_tau h_aeval_ne_zero_6 => ?_
    have hu := G.X_k_is_valid_element (Finset.mem_range.1 (Finset.mem_product.1 h_aeval_ne_zero_6).1)
    rw [(extended_configuration_data (G.n - computable_tau.1) computable_tau.1 computable_tau.2).eqv γ (G.X computable_tau.1) hu, (extended_configuration_data (G.n - computable_tau.1) computable_tau.1 computable_tau.2).eqv γ₀ _ (hu.loc_action γ)]
  have iso : dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := by
    rw [← hP₁, ← h_regulator_bound, h_stabilizer_eigenvalue γ₀ (γ • x₀), h_stabilizer_eigenvalue γ₀ x₀]
    exact (((w.universal_parametrization_main p₀).action_is_isometry_group_action_on_points γ₀).dist_eq _ _).symm
  have h_j_bound_2 : ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
      dist (ν (span_of_finset_pairwise (Finset.range G.n ×ˢ Finset.univ) fun computable_tau : ℕ × (L ≃ₐ[ℚ] L) =>
        (extended_configuration_data (G.n - computable_tau.1) computable_tau.1 computable_tau.2).Y fun o => basis_repr_to_zmod (w.ext_galois_basis 1) (G.modulus_exponent_shifted computable_tau.1) (G.small (G.scaled_R_element c') computable_tau.1 o)))
        (ν x₀) ≤ G.n * g.β / sc.T := by
    intro c' hc'
    let v : ℕ → saturation_set → 𝓞 L := fun j =>
      if j = G.n then fun o => inv_apply_2 (w.ext_galois_basis 1) (G.R o) else G.small (G.scaled_R_element c') j
    have boolean_component_weight : ∀ j < G.n, v j = G.small (G.scaled_R_element c') j := fun j hj => if_neg (by omega)
    have key := dist_trunc_approximation_bound w G C hF v G.modulus_exponent_shifted extended_configuration_data extended_configuration_data
      (fun j hj => by rw [boolean_component_weight j hj]; exact G.small_term_valid_approx hc' hj)
      (fun j hj => by rw [boolean_component_weight j hj]; exact G.proj_small_term hc' hj)
      (fun k hk x x' h1 h2 => (hc w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF k hk).2 c' hc' x x' h1
        (by rw [boolean_component_weight k hk] at h2; exact h2))
    rwa [finite_sum_congruence_scaled_grid_lattice_3 fun computable_tau h_aeval_ne_zero_6 => by
      rw [boolean_component_weight computable_tau.1 (Finset.mem_range.1 (Finset.mem_product.1 h_aeval_ne_zero_6).1)]] at key
  have h_sieve_weight_2 : ∀ y : w.W.M.F, y = P₁ ∨ y = S₁ → (g.β.toNNReal • y).step_mean = 0 := by
    rintro y (rfl | rfl) <;> rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, product_vanishing_on_zero_factors _ _ fun computable_tau h_aeval_ne_zero_6 => ?_, mul_zero]
    · exact (extended_configuration_data _ _ _).step_mean w (((G.X_k_is_valid_element (Finset.mem_range.1 (Finset.mem_product.1 h_aeval_ne_zero_6).1)).loc_action γ).loc_action γ₀)
    · exact (extended_configuration_data _ _ _).step_mean w (G.small_term_valid_approx (Or.inr rfl) (Finset.mem_range.1 (Finset.mem_product.1 h_aeval_ne_zero_6).1))
  have hβ : (g.β.toNNReal : ℝ) = g.β := Real.coe_toNNReal _ g.beta_pos_x.le
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by
    have := (w.ext_galois_basis 1).index_nonempty
    exact_mod_cast Fintype.card_pos
  have twisted_module_nonzero : ∀ k < G.n, probability_x (fun o => w.twisted_module_map 1 (loc_action γ₀ (w.elementary_row_map 1 (G.X k) fun o => G.partial_product_primes k * w.twisted_module_map 1 G.R o)) o ≠
      G.small (w.twisted_module_map 1 G.R) k o) ≤ 2 * (G.n : ℝ) * (Fintype.card w.D : ℝ) / (G.u : ℝ) := by
    intro k hk
    refine (h_sixth k hk).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have : (0 : ℝ) ≤ 2 * G.n := by positivity
    nlinarith
  have norm_sq_eq_4 : dist (ν P₁) (ν S₁) ≤ g.β * (20 * sc.e) := by
    have h1 := ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p₀).g_lipschitz_and_bilinear_bound (g.β.toNNReal • P₁) (g.β.toNNReal • S₁)).1
    have h_val_ideal : ∀ y : w.W.M.F, y.step_mean = 0 → y.is_rat_of = y := fun y hy => by
      unfold step_function_structure_entropy_decomposition_determinant.is_rat_of
      rw [hy, neg_zero, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]
    rw [h_val_ideal _ (h_sieve_weight_2 _ (Or.inl rfl)), h_val_ideal _ (h_sieve_weight_2 _ (Or.inr rfl)), normed_smul_metric_space.dist_smul_nnreal, hβ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (galois_averaging_distance_bound w G C hF hnpos extended_configuration_data γ γ₀ hγ twisted_module_nonzero) g.beta_pos_x.le)
  have h1 := h_j_bound_2 1 (Or.inr rfl)
  have h0 := h_j_bound_2 0 (Or.inl rfl)
  have hn1 : (1 : ℝ) ≤ G.n := by exact_mod_cast hnpos
  have he : 0 ≤ sc.e := sc.chain_edge_lengths_positive.le
  have h_beta_lt_bound : 0 ≤ g.β := g.beta_pos_x.le
  calc dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := iso
    _ ≤ dist (ν P₁) (ν S₁) + dist (ν S₁) (ν x₀) + dist (ν x₀) (ν S₀) := dist_triangle4 _ _ _ _
    _ ≤ g.β * (20 * sc.e) + G.n * g.β / sc.T + G.n * g.β / sc.T := by
        rw [dist_comm (ν x₀) (ν S₀)]
        gcongr
    _ ≤ 2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
        have : g.β * (20 * sc.e) ≤ 20 * G.n * sc.e * g.β := by nlinarith [mul_nonneg he h_beta_lt_bound]
        have e2 : 2 * G.n * g.β / sc.T = G.n * g.β / sc.T + G.n * g.β / sc.T := by ring
        linarith

end additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois
