import Proofs.weight_bound_inductive_step

noncomputable section
namespace bounded_height_framework.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system

def multivar_poly_a (r : ℕ) : MvPolynomial (lie_algebra_basis_structure r) ℤ := nat_poly_bound_growth_bound_predicates r 0 * (nat_poly_bound_growth_bound_predicates r 2 * X (lie_algebra_basis_structure.q 1) + X lie_algebra_basis_structure.restrict_last_coords ^ r * nat_poly_bound_growth_bound_predicates r 1 * X (lie_algebra_basis_structure.q 2))
def multivar_poly_b (r : ℕ) : MvPolynomial (lie_algebra_basis_structure r) ℤ := nat_poly_bound_growth_bound_predicates r 1 * (nat_poly_bound_growth_bound_predicates r 2 * X (lie_algebra_basis_structure.q 0) - X lie_algebra_basis_structure.property_z_monotone_in_R ^ r * nat_poly_bound_growth_bound_predicates r 0 * X (lie_algebra_basis_structure.q 2))

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
def plus_endomorphism : main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m) →ₐ[K] main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m) :=
  ev (p := p) K (ring_dim r m) fun y => if y = lie_algebra_basis_structure.coefficient_zero_on_inr then teichm_ller_lift p (ring_dim r m) K lie_algebra_basis_structure.coefficient_zero_on_inr + aeval (teichm_ller_lift p (ring_dim r m) K) (multivar_poly_a r)
    else if y = lie_algebra_basis_structure.index_three then teichm_ller_lift p (ring_dim r m) K lie_algebra_basis_structure.index_three + aeval (teichm_ller_lift p (ring_dim r m) K) (multivar_poly_b r) else teichm_ller_lift p (ring_dim r m) K y
def minus_endomorphism : main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m) →ₐ[K] main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m) :=
  ev (p := p) K (ring_dim r m) fun y => if y = lie_algebra_basis_structure.coefficient_zero_on_inr then teichm_ller_lift p (ring_dim r m) K lie_algebra_basis_structure.coefficient_zero_on_inr - aeval (teichm_ller_lift p (ring_dim r m) K) (multivar_poly_a r)
    else if y = lie_algebra_basis_structure.index_three then teichm_ller_lift p (ring_dim r m) K lie_algebra_basis_structure.index_three - aeval (teichm_ller_lift p (ring_dim r m) K) (multivar_poly_b r) else teichm_ller_lift p (ring_dim r m) K y
end

def variable_embedding_weight_bound_inductive_estimates {r m : ℕ} (y : lie_algebra_basis_structure r) : tree_node_tree_pullback_submodule (ring_dim r m) := ⟨(y, 0), Nat.succ_pos m⟩

def coefficient_lower_bound_condition (p r s l m : ℕ) (a : spanning_communicator_condition (ring_dim r m)) : Prop :=
  1 ≤ degree_2 p (coefficients_small_mod_p {lie_algebra_basis_structure.coefficient_zero_on_inr, lie_algebra_basis_structure.index_three}) a ∨
    ∀ (v : Fin 3) (j : Fin (r ^ 2 + 1)), 2 ≤ entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds.ex r j →
      (entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds.ex r j - 1) * (spectral_decomposition_core m * (l - (2 * s + 1))) * p ^ m ≤ a (variable_embedding_weight_bound_inductive_estimates (lie_algebra_basis_structure.u v j))

def endomorphism_properties_prop : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m : ℕ), 2 ≤ r →
  (∀ Q, minus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) r m (plus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) r m Q) = Q) ∧
  (∀ (j : ℕ) (hj : j < m + 1), minus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) r m (X ⟨(lie_algebra_basis_structure.coefficient_zero_on_inr, j), hj⟩) = (evaluate_polynomials p _ r m 0).coeff j ∧
    minus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) r m (X ⟨(lie_algebra_basis_structure.index_three, j), hj⟩) = (evaluate_polynomials p _ r m 1).coeff j) ∧
  (∀ (y : lie_algebra_basis_structure r) (j : ℕ) (hj : j < m + 1), y ≠ lie_algebra_basis_structure.coefficient_zero_on_inr → y ≠ lie_algebra_basis_structure.index_three →
    minus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) r m (X ⟨(y, j), hj⟩) = X ⟨(y, j), hj⟩) ∧
  (∀ (x : ℝ) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) (ring_dim r m)), 0 ≤ x → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) _ 1 x →
    minus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) r m Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) _ 1 (6 * r ^ 4 * x)) ∧
  ∀ (x y : ℝ) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) (ring_dim r m)), 0 ≤ y → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) _ 1 x →
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) _ (coefficients_small_mod_p {lie_algebra_basis_structure.coefficient_zero_on_inr, lie_algebra_basis_structure.index_three}) y →
    plus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) r m Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) _ 1 (x + 6 * r ^ 4 * y) ∧
      plus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) r m Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) _ (coefficients_small_mod_p {lie_algebra_basis_structure.coefficient_zero_on_inr, lie_algebra_basis_structure.index_three}) y

def support_coefficient_condition_prop : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (P : main_hypotheses_bundle_automorphic_transfer_framework_2 (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) (const_fin_fun 2 (m + 1)))
  (triplet_structure : main_hypotheses_bundle_automorphic_transfer_framework_2 (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) (ring_dim r m)), 2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p →
  P ∈ expressible_by_small_circuit p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ev (p := p) (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) (const_fin_fun 2 (m + 1)) (pair_of_elements p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) r m) P =
      (variable_to_witt p _ r m lie_algebra_basis_structure.property_z_monotone_in_R * variable_to_witt p _ r m lie_algebra_basis_structure.restrict_last_coords) ^ helper_expr_a r s l m * triplet_structure →
  ∀ a ∈ (plus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) r m triplet_structure).support, coefficient_lower_bound_condition p r s l m a

def span_membership_prop : Prop := frobenius_coefficient_identities → endomorphism_properties_prop → ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) (ring_dim r m)),
  2 ≤ r → 2 * s + 1 ≤ l → helper_expr_b r s l m ≤ k →
  Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) _ 1 (((r + 1) * (2 * spectral_decomposition_core m * (l + s)) : ℕ) : ℝ) →
  Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) _ (coefficients_small_mod_p {lie_algebra_basis_structure.coefficient_zero_on_inr, lie_algebra_basis_structure.index_three}) ((2 * spectral_decomposition_core m * (l + s) : ℕ) : ℝ) →
  (∀ a ∈ (plus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) r m Q).support, coefficient_lower_bound_condition p r s l m a) →
  Q ∈ (Submodule.span (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) {variable_to_witt p _ r m lie_algebra_basis_structure.min_gap_nnreal ^ (spectral_decomposition_core m * (l - (2 * s + 1)))} ⊔
    submodule_from_polys p (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) r m k) * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) _ 1 (helper_expr_b r s l m)

def valuation_intersection_prop : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (triplet_structure : main_hypotheses_bundle_automorphic_transfer_framework_2 (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) (ring_dim r m)),
  2 ≤ r → 2 * s + 1 ≤ l → triplet_structure ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) _ (coefficients_small_mod_p {lie_algebra_basis_structure.coefficient_zero_on_inr}) ((spectral_decomposition_core m * (l + s) : ℕ) : ℝ) →
  triplet_structure ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) _ (coefficients_small_mod_p {lie_algebra_basis_structure.index_three}) ((spectral_decomposition_core m * (l + s) : ℕ) : ℝ) →
  triplet_structure ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) _ (coefficients_small_mod_p {lie_algebra_basis_structure.property_z_monotone_in_R}) ((spectral_decomposition_core m * (l + 2 * s * r) : ℕ) : ℝ) →
  triplet_structure ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) _ (coefficients_small_mod_p {lie_algebra_basis_structure.restrict_last_coords}) ((spectral_decomposition_core m * (l + 2 * s * r) : ℕ) : ℝ) →
  triplet_structure ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) _ (coefficients_small_mod_p ({lie_algebra_basis_structure.coefficient_zero_on_inr, lie_algebra_basis_structure.index_three, lie_algebra_basis_structure.property_z_monotone_in_R, lie_algebra_basis_structure.restrict_last_coords}ᶜ)) 0 →
  triplet_structure ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) _ 1 (((r + 1) * (2 * spectral_decomposition_core m * (l + s)) : ℕ) : ℝ) ∧
    triplet_structure ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) _ (coefficients_small_mod_p {lie_algebra_basis_structure.coefficient_zero_on_inr, lie_algebra_basis_structure.index_three}) ((2 * spectral_decomposition_core m * (l + s) : ℕ) : ℝ)

def cancellation_property_prop : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m g : ℕ) (triplet_structure h_valuation_2 : main_hypotheses_bundle_automorphic_transfer_framework_2 (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) (ring_dim r m)),
  (variable_to_witt p _ r m lie_algebra_basis_structure.property_z_monotone_in_R * variable_to_witt p _ r m lie_algebra_basis_structure.restrict_last_coords) ^ g * triplet_structure = (variable_to_witt p _ r m lie_algebra_basis_structure.property_z_monotone_in_R * variable_to_witt p _ r m lie_algebra_basis_structure.restrict_last_coords) ^ g * h_valuation_2 → triplet_structure = h_valuation_2

theorem remainder_submodule_containment_under_hypotheses (hR : frobenius_coefficient_identities) (h_intro_126 : endomorphism_properties_prop) (cover_by_balls : support_coefficient_condition_prop) (hA : span_membership_prop) (hF : evaluation_factorization_weight_bound_inductive_estimates) (h_finite_dim_4 : valuation_intersection_prop)
    (hU : cancellation_property_prop) : remainder_submodule_containment := by
  intro p _ r s l m k P triplet_structure hr hl hp hk hP hE
  obtain ⟨h_valuation_2, h_k_exists_3, h1, h2, h3, h4, h5⟩ := hF p r s l m P hr hl hp hP
  have e : triplet_structure = h_valuation_2 := hU p r m (helper_expr_a r s l m) triplet_structure h_valuation_2 (hE.symm.trans h_k_exists_3)
  subst e
  obtain ⟨valuation_ring_result_2, n_k_plus_deriv_le_degree_bound⟩ := h_finite_dim_4 p r s l m triplet_structure hr hl h1 h2 h3 h4 h5
  exact hA hR h_intro_126 p r s l m k triplet_structure hr hl hk valuation_ring_result_2 n_k_plus_deriv_le_degree_bound (cover_by_balls p r s l m P triplet_structure hr hl hp hP hE)

end bounded_height_framework.A
