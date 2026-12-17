module
public import Proofs.sieve_moment_construction
public import Proofs.local_approximation_property
public import Proofs.truncated_product_moment
public import Proofs.relation_modification_bounds
public import Proofs.recursive_coefficient_state
public import Proofs.span_finset_approximation
public import Proofs.recursive_approximation_telescoping
public import Proofs.equivariant_lattice_pairing
public import Proofs.index_split_composition

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace spectral_character_approximation.lattice_approximation_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_bound_two_approximants (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (cp : ext_group_action_structure w.toExt) (p₀ : place_type_measure_minkowski_constructions L)
    (S : dense_embedding_data w.tomasking_structure cp p₀) (sc : sieve_parameter_context) (g : Parameters) (approximation_step_frobenius_approximation_convergence : ℕ → (L ≃ₐ[ℚ] L)) (G : field_data_structure_field_valuation_galois (w.basis_poly_term 1) w.supported_by_K_only) (m : ℕ)
    (C : sieve_data_structure_lattice_approximation_and_height_bounds g m G.n approximation_step_frobenius_approximation_convergence (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (nat_matrix_to_real : ℕ) (B : ℝ) (ℛ : sieve_data_structure_spectral_character_approximation w sc nat_matrix_to_real B),
    1 ≤ m → m ≤ sc.n → local_approximation_property_with_shift c₀ w S → auxiliary_hypotheses_structure w G c (sieve_parameter_context.depth sc m) g p₀ approximation_step_frobenius_approximation_convergence →
    (∀ r ≤ G.n, chain_and_tails_property w sc nat_matrix_to_real B m (C.weighted_step_function r)) →
    (∀ k < G.n, is_admissible_packing w sc m (G.modulus_exponent_shifted k) ∧ is_admissible_packing w sc m (G.M k)) →
      dist (S.base_point (g.β.toNNReal • build_moment_sequence_via_M ℛ G C.weighted_step_function)) (S.base_point (g.β.toNNReal • build_moment_sequence_via_range ℛ G C.weighted_step_function)) ≤
        G.n * g.β / sc.T := by
  obtain ⟨c, hc⟩ := recursive_approximation_distance.main_distance_bound_existence (L := L) c₀
  refine ⟨c, fun w cp p₀ S sc g approximation_step_frobenius_approximation_convergence G m C nat_matrix_to_real B ℛ hm1 hmn hR hF hT hA => ?_⟩
  exact (recursive_approximation_distance.main_distance_bound_conjunction c w cp p₀ S sc g approximation_step_frobenius_approximation_convergence G m C nat_matrix_to_real B ℛ hm1 hmn hF hT hA).1
    fun k hk => (hc w cp p₀ S sc g approximation_step_frobenius_approximation_convergence G m C nat_matrix_to_real B ℛ hm1 hmn hR hF hT hA k hk).1

theorem dist_bound_gamma_transformed_approximant (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (cp : ext_group_action_structure w.toExt) (p₀ : place_type_measure_minkowski_constructions L)
    (S : dense_embedding_data w.tomasking_structure cp p₀) (sc : sieve_parameter_context) (g : Parameters) (approximation_step_frobenius_approximation_convergence : ℕ → (L ≃ₐ[ℚ] L)) (G : field_data_structure_field_valuation_galois (w.basis_poly_term 1) w.supported_by_K_only) (m : ℕ)
    (C : sieve_data_structure_lattice_approximation_and_height_bounds g m G.n approximation_step_frobenius_approximation_convergence (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (nat_matrix_to_real : ℕ) (B : ℝ) (ℛ : sieve_data_structure_spectral_character_approximation w sc nat_matrix_to_real B),
    1 ≤ m → m ≤ sc.n → local_approximation_property_with_shift c₀ w S → auxiliary_hypotheses_structure w G c (sieve_parameter_context.depth sc m) g p₀ approximation_step_frobenius_approximation_convergence →
    (∀ r ≤ G.n, chain_and_tails_property w sc nat_matrix_to_real B m (C.weighted_step_function r)) →
    (∀ k < G.n, is_admissible_packing w sc m (G.modulus_exponent_shifted k) ∧ is_admissible_packing w sc m (G.M k)) →
    ∀ weakly_in_subalgebra : product_finite_type → vec_mod_q w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)), (weakly_in_subalgebra = G.R ∨ ∃ j < G.N, weakly_in_subalgebra = G.sign_order_encard_bounds j) →
    ∀ γ : equiv_relabeling_as_monodromy_matrix, (∀ k < G.n, loc_action γ (G.X k) = w.elementary_row_map 1 (G.X k) fun o => G.weighted_sum_motive k * w.twisted_module_map 1 weakly_in_subalgebra o) →
      dist (S.base_point (g.β.toNNReal • (γ • build_moment_sequence_via_range ℛ G C.weighted_step_function))) (S.base_point (g.β.toNNReal • build_moment_sequence_via_range ℛ G C.weighted_step_function)) ≤
        2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
  obtain ⟨c, hc⟩ := recursive_approximation_distance.main_distance_bound_existence (L := L) c₀
  refine ⟨c, fun w cp p₀ S sc g approximation_step_frobenius_approximation_convergence G m C nat_matrix_to_real B ℛ hm1 hmn hR hF hT hA weakly_in_subalgebra mul_inv_cancel_2 γ hγ => ?_⟩
  classical
  rcases Nat.eq_zero_or_pos G.n with quadratic_form_real_part_nonnegativity | hnpos
  · have h0 : build_moment_sequence_via_range ℛ G C.weighted_step_function = 0 := by simp [build_moment_sequence_via_range, quadratic_form_real_part_nonnegativity, span_of_finset_pairwise]
    rw [h0, smul_zero_eq_zero_indexed_family_kernel_3]
    simp [quadratic_form_real_part_nonnegativity]
  have quarter_min : ∀ {s : Finset ℕ} {u u' : ℕ → w.W.M.F}, (∀ j ∈ s, u j = u' j) → span_of_finset_pairwise s u = span_of_finset_pairwise s u' := by
    intro s u u' h
    unfold span_of_finset_pairwise
    rw [List.map_congr_left fun j hj => h j (Finset.mem_toList.mp hj)]
  obtain ⟨γ₀, good_gamma, h_sixth⟩ := recursive_approximation_distance.gamma_approximation_existence_extended w G weakly_in_subalgebra mul_inv_cancel_2
  let ν : w.W.M.F → S.X := fun y => S.base_point (g.β.toNNReal • y)
  have h_stabilizer_eigenvalue : ∀ (h : equiv_relabeling_as_monodromy_matrix) (y : w.W.M.F), ν (h • y) = h • ν y := by
    intro h y
    show S.base_point (g.β.toNNReal • h • y) = h • S.base_point (g.β.toNNReal • y)
    rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, ← admissible_structure_entropy_decomposition_determinant.action_commutes_with_smul]
    exact spectral_character_approximation.dense_embedding_data.equivariant_linear_map S h (g.β.toNNReal • y)
  let x₀ := build_moment_sequence_via_range ℛ G C.weighted_step_function
  let S₀ := recursive_approximation_distance.truncated_product_def ℛ G C.weighted_step_function G.modulus_exponent_shifted (G.small (recursive_approximation_distance.quotient_mod_v w 0 weakly_in_subalgebra)) 0
  let S₁ := recursive_approximation_distance.truncated_product_def ℛ G C.weighted_step_function G.modulus_exponent_shifted (G.small (recursive_approximation_distance.quotient_mod_v w 1 weakly_in_subalgebra)) 0
  let P₁ := span_of_finset_pairwise (Finset.range G.n) fun j => ℛ.sieve_map_definition (C.weighted_step_function (G.n - j)) (G.modulus_exponent_shifted j) (loc_action γ₀ (loc_action γ (G.X j)))
  have top_nonneg : G.small (recursive_approximation_distance.quotient_mod_v w 0 weakly_in_subalgebra) = G.small (fun _ => 0) := by
    congr 1
    funext o
    simp [recursive_approximation_distance.quotient_mod_v]
  have h_main_2 : ∀ j < G.n, chain_and_tails_property w sc nat_matrix_to_real B m (C.weighted_step_function (G.n - j)) := fun j _ => hT _ (Nat.sub_le _ _)
  have h_regulator_bound : γ₀ • x₀ = S₀ := by
    show γ₀ • span_of_finset_pairwise _ _ = recursive_approximation_distance.truncated_product_def ℛ G C.weighted_step_function G.modulus_exponent_shifted (G.small (recursive_approximation_distance.quotient_mod_v w 0 weakly_in_subalgebra)) 0
    rw [smul_finite_sum, recursive_approximation_distance.truncated_product_at_zero]
    refine quarter_min fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [ℛ.eqv (h_main_2 j hj') (hA j hj').1 γ₀ (G.X j) (G.X_k_is_valid_element hj'), good_gamma j hj', top_nonneg]
  have hP₁ : γ₀ • γ • x₀ = P₁ := by
    show γ₀ • γ • span_of_finset_pairwise _ _ = _
    rw [smul_finite_sum, smul_finite_sum]
    refine quarter_min fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have hu := G.X_k_is_valid_element hj'
    rw [ℛ.eqv (h_main_2 j hj') (hA j hj').1 γ (G.X j) hu, ℛ.eqv (h_main_2 j hj') (hA j hj').1 γ₀ _ (hu.loc_action γ)]
  have iso : dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := by
    rw [← hP₁, ← h_regulator_bound, h_stabilizer_eigenvalue γ₀ (γ • x₀), h_stabilizer_eigenvalue γ₀ x₀]
    exact ((S.universal_parametrization_main.action_is_isometry_group_action_on_points γ₀).dist_eq _ _).symm
  have h_j_bound_2 : ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
      dist (ν (recursive_approximation_distance.truncated_product_def ℛ G C.weighted_step_function G.modulus_exponent_shifted (G.small (recursive_approximation_distance.quotient_mod_v w c' weakly_in_subalgebra)) 0)) (ν x₀) ≤
        G.n * g.β / sc.T := by
    intro c' hc'
    exact (recursive_approximation_distance.main_distance_bound_conjunction c w cp p₀ S sc g approximation_step_frobenius_approximation_convergence G m C nat_matrix_to_real B ℛ hm1 hmn hF hT hA).2 weakly_in_subalgebra mul_inv_cancel_2 c' hc'
      fun k hk => (hc w cp p₀ S sc g approximation_step_frobenius_approximation_convergence G m C nat_matrix_to_real B ℛ hm1 hmn hR hF hT hA k hk).2 weakly_in_subalgebra mul_inv_cancel_2 c' hc'
  have norm_sq_eq_3 : dist (ν P₁) (ν S₁) ≤ g.β * (20 * sc.e) :=
    recursive_approximation_distance.main_approximation_bound_recursive_approximation_distance c w cp p₀ S sc g approximation_step_frobenius_approximation_convergence G m C nat_matrix_to_real B ℛ hm1 hmn hF hT hA hnpos weakly_in_subalgebra mul_inv_cancel_2 γ γ₀ hγ h_sixth
  have h1 := h_j_bound_2 1 (Or.inr rfl)
  have h0 := h_j_bound_2 0 (Or.inl rfl)
  have hn1 : (1 : ℝ) ≤ G.n := by exact_mod_cast hnpos
  have he : 0 ≤ sc.e := sc.chain_edge_lengths_positive.le
  have h_beta_lt_bound : 0 ≤ g.β := g.beta_pos_x.le
  calc dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := iso
    _ ≤ dist (ν P₁) (ν S₁) + dist (ν S₁) (ν x₀) + dist (ν x₀) (ν S₀) := dist_triangle4 _ _ _ _
    _ ≤ g.β * (20 * sc.e) + G.n * g.β / sc.T + G.n * g.β / sc.T := by
        rw [dist_comm (ν x₀) (ν S₀)]
        exact add_le_add (add_le_add norm_sq_eq_3 h1) h0
    _ ≤ 2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
        have : g.β * (20 * sc.e) ≤ 20 * G.n * sc.e * g.β := by nlinarith [mul_nonneg he h_beta_lt_bound]
        have e2 : 2 * G.n * g.β / sc.T = G.n * g.β / sc.T + G.n * g.β / sc.T := by ring
        linarith

end spectral_character_approximation.lattice_approximation_and_height_bounds
