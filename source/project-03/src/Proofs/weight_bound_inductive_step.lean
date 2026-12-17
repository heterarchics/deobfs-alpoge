import Proofs.polynomial_submodule_eval

noncomputable section
namespace bounded_height_framework.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system

def parameter_inequality_chain_weight_bound_inductive_estimates : Prop := ∀ s l m κ d r : ℕ, 1 ≤ d → 2 ≤ r →
  r ^ 2 < threshold_k d r s l m κ ∧ κ < threshold_k d r s l m κ ∧ helper_expr_b r s l m ≤ threshold_k d r s l m κ

def frobenius_coefficient_identities : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m k : ℕ) (j : Fin 7), 1 ≤ k →
  map_stab p (ring_dim_constant r m) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (map (Int.castRingHom _) (rel r j)) ∈ submodule_single p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m k

def witt_vector_map_rename_properties : Prop := ∀ (p : ℕ) [Fact p.Prime] (d r m k : ℕ) (i : Fin d),
  (submodule_single p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m k).map (alg_hom_extension p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m i).toLinearMap ≤
      submodule_product_weight_bound_inductive_estimates p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k ∧
    (∀ f : MvPolynomial (finite_index_full_lattice r) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), alg_hom_extension p _ d r m i (map_stab p (ring_dim_constant r m) _ f) =
      map_stab p (constant_ring_dimension_map d r m) _ (rename (fun y => (y, i)) f)) ∧
    ∀ (τ : finite_index_full_lattice r → ℝ) (x : ℝ) (Q : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ring_dim_constant r m)), Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ τ x →
      alg_hom_extension p _ d r m i Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) _ (fun y => τ y.1) x

def evaluation_factorization_weight_bound_inductive_estimates : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (P : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1))),
  2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p →
  P ∈ expressible_by_small_circuit p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ∃ tree_truncation_data : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ring_dim_constant r m),
    ev (p := p) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1)) (pair_of_elements p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m) P =
      (variable_to_truncated_witt_vector p _ r m finite_index_full_lattice.index_zero_index_type_convenience * variable_to_truncated_witt_vector p _ r m finite_index_full_lattice.index_one_index_type_convenience) ^ helper_expr_a r s l m * tree_truncation_data ∧
    tree_truncation_data ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ (indicator_function_graded_ideal_witt_constructions {finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J}) ((spectral_decomposition_core m * (l + s) : ℕ) : ℝ) ∧
    tree_truncation_data ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ (indicator_function_graded_ideal_witt_constructions {finite_index_full_lattice.index_three}) ((spectral_decomposition_core m * (l + s) : ℕ) : ℝ) ∧
    tree_truncation_data ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ (indicator_function_graded_ideal_witt_constructions {finite_index_full_lattice.index_zero_index_type_convenience}) ((spectral_decomposition_core m * (l + 2 * s * r) : ℕ) : ℝ) ∧
    tree_truncation_data ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ (indicator_function_graded_ideal_witt_constructions {finite_index_full_lattice.index_one_index_type_convenience}) ((spectral_decomposition_core m * (l + 2 * s * r) : ℕ) : ℝ) ∧
    tree_truncation_data ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ (indicator_function_graded_ideal_witt_constructions ({finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J, finite_index_full_lattice.index_three, finite_index_full_lattice.index_zero_index_type_convenience, finite_index_full_lattice.index_one_index_type_convenience}ᶜ)) 0

def remainder_submodule_containment : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (P : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1)))
  (tree_truncation_data : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ring_dim_constant r m)), 2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p → helper_expr_b r s l m ≤ k →
  P ∈ expressible_by_small_circuit p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ev (p := p) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1)) (pair_of_elements p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m) P =
      (variable_to_truncated_witt_vector p _ r m finite_index_full_lattice.index_zero_index_type_convenience * variable_to_truncated_witt_vector p _ r m finite_index_full_lattice.index_one_index_type_convenience) ^ helper_expr_a r s l m * tree_truncation_data →
  tree_truncation_data ∈ (Submodule.span (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {variable_to_truncated_witt_vector p _ r m finite_index_full_lattice.constant_1 ^ (spectral_decomposition_core m * (l - (2 * s + 1)))} ⊔
    submodule_single p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m k) * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ 1 (helper_expr_b r s l m)

def main_submodule_inclusion : Prop := parameter_inequality_chain_weight_bound_inductive_estimates → frobenius_coefficient_identities → witt_vector_map_rename_properties → evaluation_factorization_weight_bound_inductive_estimates → remainder_submodule_containment →
  ∀ (s l m κ d r k : ℕ), 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → threshold_k d r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p →
  ∀ (h : MvPolynomial (Fin 2) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ →
  map_stab p _ (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) h ∈ span_product_submodule p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
  ∀ τ : finite_index_full_lattice r → ℝ, (∀ x, 0 ≤ τ x) →
  map_stab p (constant_ring_dimension_map d r m) _ (factored_polynomial (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r h κ δ 0) ∈
    (null_submodule_family p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k τ (indicator_nnreal_module_map_teichmuller d r s l m κ τ) (degree_sequence d s l m κ) 1 ⊔
      submodule_product_weight_bound_inductive_estimates p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k) * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) _ 1 ((threshold_k d r s l m κ / 2 : ℕ) : ℝ)

def bivariate_poly_degree_swap : Prop := ∀ (K : Type) [Field K] (d r : ℕ) (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d),
  h ≠ 0 → h.IsHomogeneous δ →
  ∃ Q₁ Q₂ Q₃ Q₄ : MvPolynomial (finite_index_full_lattice r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
    Q₃.totalDegree ≤ 3 * G + δ ∧ Q₄.totalDegree ≤ 3 * G + δ ∧
    X (finite_index_full_lattice.c, i) ^ δ * X (finite_index_full_lattice.m, i) ^ G =
      substitute_two_var_weight_bound_inductive_estimates K d r h i * Q₁ + X (finite_index_full_lattice.c, i) ^ G * Q₂ + rename_relation K d r 4 i * Q₃ + rename_relation K d r 5 i * Q₄

def inductive_step_hypothesis_weight_bound_inductive_estimates : Prop := frobenius_coefficient_identities → witt_vector_map_rename_properties → bivariate_poly_degree_swap →
  ∀ (s l m κ d r k : ℕ), 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → threshold_k d r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p →
  ∀ (h : MvPolynomial (Fin 2) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ → ∀ j < d,
  map_stab p (constant_ring_dimension_map d r m) _ (factored_polynomial (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r h κ δ (j + 1)) ∈
    (Submodule.span (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {(∏ i, map_stab p (constant_ring_dimension_map d r m) _ (X (finite_index_full_lattice.c, i))) ^ exists_renaming_subgroup d κ (j + 1)} ⊔
      submodule_product_weight_bound_inductive_estimates p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k ⊔
      Submodule.span (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {map_stab p (constant_ring_dimension_map d r m) _ (factored_polynomial (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r h κ δ j)}) *
    weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) _ 1 ((threshold_k d r s l m κ / 2 : ℕ) : ℝ)

def iterate_bound_property : Prop := ∀ (s l m κ d r : ℕ), 1 ≤ d → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime]
  (h : MvPolynomial (Fin 2) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
  ∀ τ : finite_index_full_lattice r → ℝ, (∀ x, 0 ≤ τ x) → ∀ j, 1 ≤ j → j ≤ d →
  map_stab p (constant_ring_dimension_map d r m) _ (factored_polynomial (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r h κ δ j) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) _ 1 (threshold_k d r s l m κ : ℝ) ∧
  map_stab p (constant_ring_dimension_map d r m) _ (factored_polynomial (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r h κ δ j) ∈
    weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) _ (fun x => τ x.1) (indicator_nnreal_module_map_teichmuller d r s l m κ τ j)

def inductive_closure_property_weight_bound_inductive_estimates_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (d r m k ceil_t_pow : ℕ) (τ : finite_index_full_lattice r → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ)
  (F : ℕ → computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_ring_dimension_map d r m)), 1 ≤ d → 2 * ceil_t_pow ≤ k →
  F 0 ∈ (null_submodule_family p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k τ γ g 1 ⊔ submodule_product_weight_bound_inductive_estimates p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k) *
    weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) _ 1 (ceil_t_pow : ℝ) →
  (∀ j < d, F (j + 1) ∈ (Submodule.span (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {(∏ i, map_stab p (constant_ring_dimension_map d r m) _ (X (finite_index_full_lattice.c, i))) ^ g (j + 1)} ⊔
      submodule_product_weight_bound_inductive_estimates p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k ⊔ Submodule.span (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {F j}) * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) _ 1 (ceil_t_pow : ℝ)) →
  (∀ j, 1 ≤ j → j ≤ d → F j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) _ 1 (k : ℝ) ∧ F j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) _ (fun x => τ x.1) (γ j)) →
  F d ∈ null_submodule_family p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k τ γ g (d + 1)

def finite_prod_pow_erase_swap : Prop := ∀ (K : Type) [Field K] (d r κ δ : ℕ) (h : MvPolynomial (Fin 2) K),
  factored_polynomial K d r h κ δ d = ∏ i, X (finite_index_full_lattice.c, i) ^ delta_plus_sum_over_finite_set d κ δ i * X (finite_index_full_lattice.m, i) ^ monodromy_exponent_alias d κ i

end bounded_height_framework.A
