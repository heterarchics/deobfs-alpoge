import Proofs.polynomial_submodule_eval

noncomputable section
namespace bounded_height_framework.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system

def parameter_inequality_chain_weight_bound_inductive_estimates : Prop := ∀ s l m κ d r : ℕ, 1 ≤ d → 2 ≤ r →
  r ^ 2 < threshold_k d r s l m κ ∧ κ < threshold_k d r s l m κ ∧ helper_expr_b r s l m ≤ threshold_k d r s l m κ

def frobenius_coefficient_identities : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m k : ℕ) (j : Fin 7), 1 ≤ k →
  conjugate_tau p (ring_dim r m) (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) (map (Int.castRingHom _) (rel r j)) ∈ submodule_from_polys p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) r m k

def witt_vector_map_rename_properties : Prop := ∀ (p : ℕ) [Fact p.Prime] (d r m k : ℕ) (i : Fin d),
  (submodule_from_polys p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) r m k).map (alg_hom_extension p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) d r m i).toLinearMap ≤
      submodule_from_polynomials p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) d r m k ∧
    (∀ f : MvPolynomial (lie_algebra_basis_structure r) (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p), alg_hom_extension p _ d r m i (conjugate_tau p (ring_dim r m) _ f) =
      conjugate_tau p (constant_ring_dimension_map d r m) _ (rename (fun y => (y, i)) f)) ∧
    ∀ (τ : lie_algebra_basis_structure r → ℝ) (x : ℝ) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) (ring_dim r m)), Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) _ τ x →
      alg_hom_extension p _ d r m i Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) _ (fun y => τ y.1) x

def evaluation_factorization_weight_bound_inductive_estimates : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (P : main_hypotheses_bundle_automorphic_transfer_framework_2 (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) (const_fin_fun 2 (m + 1))),
  2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p →
  P ∈ expressible_by_small_circuit p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ∃ triplet_structure : main_hypotheses_bundle_automorphic_transfer_framework_2 (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) (ring_dim r m),
    ev (p := p) (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) (const_fin_fun 2 (m + 1)) (pair_of_elements p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) r m) P =
      (variable_to_witt p _ r m lie_algebra_basis_structure.property_z_monotone_in_R * variable_to_witt p _ r m lie_algebra_basis_structure.restrict_last_coords) ^ helper_expr_a r s l m * triplet_structure ∧
    triplet_structure ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) _ (coefficients_small_mod_p {lie_algebra_basis_structure.coefficient_zero_on_inr}) ((spectral_decomposition_core m * (l + s) : ℕ) : ℝ) ∧
    triplet_structure ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) _ (coefficients_small_mod_p {lie_algebra_basis_structure.index_three}) ((spectral_decomposition_core m * (l + s) : ℕ) : ℝ) ∧
    triplet_structure ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) _ (coefficients_small_mod_p {lie_algebra_basis_structure.property_z_monotone_in_R}) ((spectral_decomposition_core m * (l + 2 * s * r) : ℕ) : ℝ) ∧
    triplet_structure ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) _ (coefficients_small_mod_p {lie_algebra_basis_structure.restrict_last_coords}) ((spectral_decomposition_core m * (l + 2 * s * r) : ℕ) : ℝ) ∧
    triplet_structure ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) _ (coefficients_small_mod_p ({lie_algebra_basis_structure.coefficient_zero_on_inr, lie_algebra_basis_structure.index_three, lie_algebra_basis_structure.property_z_monotone_in_R, lie_algebra_basis_structure.restrict_last_coords}ᶜ)) 0

def remainder_submodule_containment : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (P : main_hypotheses_bundle_automorphic_transfer_framework_2 (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) (const_fin_fun 2 (m + 1)))
  (triplet_structure : main_hypotheses_bundle_automorphic_transfer_framework_2 (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) (ring_dim r m)), 2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p → helper_expr_b r s l m ≤ k →
  P ∈ expressible_by_small_circuit p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ev (p := p) (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) (const_fin_fun 2 (m + 1)) (pair_of_elements p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) r m) P =
      (variable_to_witt p _ r m lie_algebra_basis_structure.property_z_monotone_in_R * variable_to_witt p _ r m lie_algebra_basis_structure.restrict_last_coords) ^ helper_expr_a r s l m * triplet_structure →
  triplet_structure ∈ (Submodule.span (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) {variable_to_witt p _ r m lie_algebra_basis_structure.min_gap_nnreal ^ (spectral_decomposition_core m * (l - (2 * s + 1)))} ⊔
    submodule_from_polys p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) r m k) * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) _ 1 (helper_expr_b r s l m)

def main_submodule_inclusion : Prop := parameter_inequality_chain_weight_bound_inductive_estimates → frobenius_coefficient_identities → witt_vector_map_rename_properties → evaluation_factorization_weight_bound_inductive_estimates → remainder_submodule_containment →
  ∀ (s l m κ d r k : ℕ), 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → threshold_k d r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p →
  ∀ (h : MvPolynomial (Fin 2) (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ →
  conjugate_tau p _ (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) h ∈ span_product_submodule p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
  ∀ τ : lie_algebra_basis_structure r → ℝ, (∀ x, 0 ≤ τ x) →
  conjugate_tau p (constant_ring_dimension_map d r m) _ (factored_polynomial (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) d r h κ δ 0) ∈
    (null_submodule_family p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) d r m k τ (indicator_nnreal_module_map_teichmuller d r s l m κ τ) (degree_sequence d s l m κ) 1 ⊔
      submodule_from_polynomials p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) d r m k) * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) _ 1 ((threshold_k d r s l m κ / 2 : ℕ) : ℝ)

def bivariate_poly_degree_swap : Prop := ∀ (K : Type) [Field K] (d r : ℕ) (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d),
  h ≠ 0 → h.IsHomogeneous δ →
  ∃ Q₁ Q₂ Q₃ Q₄ : MvPolynomial (lie_algebra_basis_structure r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
    Q₃.totalDegree ≤ 3 * G + δ ∧ Q₄.totalDegree ≤ 3 * G + δ ∧
    X (lie_algebra_basis_structure.c, i) ^ δ * X (lie_algebra_basis_structure.m, i) ^ G =
      evaluate_two_var_poly K d r h i * Q₁ + X (lie_algebra_basis_structure.c, i) ^ G * Q₂ + rename_relation K d r 4 i * Q₃ + rename_relation K d r 5 i * Q₄

def inductive_step_hypothesis_weight_bound_inductive_estimates : Prop := frobenius_coefficient_identities → witt_vector_map_rename_properties → bivariate_poly_degree_swap →
  ∀ (s l m κ d r k : ℕ), 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → threshold_k d r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p →
  ∀ (h : MvPolynomial (Fin 2) (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ → ∀ j < d,
  conjugate_tau p (constant_ring_dimension_map d r m) _ (factored_polynomial (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) d r h κ δ (j + 1)) ∈
    (Submodule.span (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) {(∏ i, conjugate_tau p (constant_ring_dimension_map d r m) _ (X (lie_algebra_basis_structure.c, i))) ^ exists_renaming_subgroup d κ (j + 1)} ⊔
      submodule_from_polynomials p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) d r m k ⊔
      Submodule.span (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) {conjugate_tau p (constant_ring_dimension_map d r m) _ (factored_polynomial (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) d r h κ δ j)}) *
    weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) _ 1 ((threshold_k d r s l m κ / 2 : ℕ) : ℝ)

def iterate_bound_property : Prop := ∀ (s l m κ d r : ℕ), 1 ≤ d → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime]
  (h : MvPolynomial (Fin 2) (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p)) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
  ∀ τ : lie_algebra_basis_structure r → ℝ, (∀ x, 0 ≤ τ x) → ∀ j, 1 ≤ j → j ≤ d →
  conjugate_tau p (constant_ring_dimension_map d r m) _ (factored_polynomial (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) d r h κ δ j) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) _ 1 (threshold_k d r s l m κ : ℝ) ∧
  conjugate_tau p (constant_ring_dimension_map d r m) _ (factored_polynomial (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) d r h κ δ j) ∈
    weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) _ (fun x => τ x.1) (indicator_nnreal_module_map_teichmuller d r s l m κ τ j)

def inductive_closure_property_weight_bound_inductive_estimates_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (d r m k ceil_t_pow : ℕ) (τ : lie_algebra_basis_structure r → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ)
  (F : ℕ → main_hypotheses_bundle_automorphic_transfer_framework_2 (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) (constant_ring_dimension_map d r m)), 1 ≤ d → 2 * ceil_t_pow ≤ k →
  F 0 ∈ (null_submodule_family p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) d r m k τ γ g 1 ⊔ submodule_from_polynomials p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) d r m k) *
    weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) _ 1 (ceil_t_pow : ℝ) →
  (∀ j < d, F (j + 1) ∈ (Submodule.span (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) {(∏ i, conjugate_tau p (constant_ring_dimension_map d r m) _ (X (lie_algebra_basis_structure.c, i))) ^ g (j + 1)} ⊔
      submodule_from_polynomials p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) d r m k ⊔ Submodule.span (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) {F j}) * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) _ 1 (ceil_t_pow : ℝ)) →
  (∀ j, 1 ≤ j → j ≤ d → F j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) _ 1 (k : ℝ) ∧ F j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) _ (fun x => τ x.1) (γ j)) →
  F d ∈ null_submodule_family p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) d r m k τ γ g (d + 1)

def finite_prod_pow_erase_swap : Prop := ∀ (K : Type) [Field K] (d r κ δ : ℕ) (h : MvPolynomial (Fin 2) K),
  factored_polynomial K d r h κ δ d = ∏ i, X (lie_algebra_basis_structure.c, i) ^ delta_plus_sum_over_finite_set d κ δ i * X (lie_algebra_basis_structure.m, i) ^ monodromy_exponent_alias d κ i

end bounded_height_framework.A
