import Proofs.weight_bound_inductive_step

noncomputable section
namespace bounded_height_framework.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system

def multivar_poly_a (r : ℕ) : MvPolynomial (finite_index_full_lattice r) ℤ := power_2 r 0 * (power_2 r 2 * X (finite_index_full_lattice.q 1) + X finite_index_full_lattice.index_one_index_type_convenience ^ r * power_2 r 1 * X (finite_index_full_lattice.q 2))
def multivar_poly_b (r : ℕ) : MvPolynomial (finite_index_full_lattice r) ℤ := power_2 r 1 * (power_2 r 2 * X (finite_index_full_lattice.q 0) - X finite_index_full_lattice.index_zero_index_type_convenience ^ r * power_2 r 0 * X (finite_index_full_lattice.q 2))

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
def plus_endomorphism : computable_with_exp_bound K (ring_dim_constant r m) →ₐ[K] computable_with_exp_bound K (ring_dim_constant r m) :=
  ev (p := p) K (ring_dim_constant r m) fun y => if y = finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J then teichm_ller_lift p (ring_dim_constant r m) K finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J + aeval (teichm_ller_lift p (ring_dim_constant r m) K) (multivar_poly_a r)
    else if y = finite_index_full_lattice.index_three then teichm_ller_lift p (ring_dim_constant r m) K finite_index_full_lattice.index_three + aeval (teichm_ller_lift p (ring_dim_constant r m) K) (multivar_poly_b r) else teichm_ller_lift p (ring_dim_constant r m) K y
def minus_endomorphism : computable_with_exp_bound K (ring_dim_constant r m) →ₐ[K] computable_with_exp_bound K (ring_dim_constant r m) :=
  ev (p := p) K (ring_dim_constant r m) fun y => if y = finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J then teichm_ller_lift p (ring_dim_constant r m) K finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J - aeval (teichm_ller_lift p (ring_dim_constant r m) K) (multivar_poly_a r)
    else if y = finite_index_full_lattice.index_three then teichm_ller_lift p (ring_dim_constant r m) K finite_index_full_lattice.index_three - aeval (teichm_ller_lift p (ring_dim_constant r m) K) (multivar_poly_b r) else teichm_ller_lift p (ring_dim_constant r m) K y
end

def variable_embedding_weight_bound_inductive_estimates {r m : ℕ} (y : finite_index_full_lattice r) : tree_node_tree_pullback_submodule (ring_dim_constant r m) := ⟨(y, 0), Nat.succ_pos m⟩

def coefficient_lower_bound_condition (p r s l m : ℕ) (a : grid_index_type (ring_dim_constant r m)) : Prop :=
  1 ≤ field_extension_degree p (indicator_function_graded_ideal_witt_constructions {finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J, finite_index_full_lattice.index_three}) a ∨
    ∀ (v : Fin 3) (j : Fin (r ^ 2 + 1)), 2 ≤ entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds.ex r j →
      (entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds.ex r j - 1) * (spectral_decomposition_core m * (l - (2 * s + 1))) * p ^ m ≤ a (variable_embedding_weight_bound_inductive_estimates (finite_index_full_lattice.u v j))

def endomorphism_properties_prop : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m : ℕ), 2 ≤ r →
  (∀ Q, minus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (plus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m Q) = Q) ∧
  (∀ (j : ℕ) (hj : j < m + 1), minus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (X ⟨(finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J, j), hj⟩) = (eval_rel_single p _ r m 0).coeff j ∧
    minus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (X ⟨(finite_index_full_lattice.index_three, j), hj⟩) = (eval_rel_single p _ r m 1).coeff j) ∧
  (∀ (y : finite_index_full_lattice r) (j : ℕ) (hj : j < m + 1), y ≠ finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J → y ≠ finite_index_full_lattice.index_three →
    minus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (X ⟨(y, j), hj⟩) = X ⟨(y, j), hj⟩) ∧
  (∀ (x : ℝ) (Q : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ring_dim_constant r m)), 0 ≤ x → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ 1 x →
    minus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ 1 (6 * r ^ 4 * x)) ∧
  ∀ (x y : ℝ) (Q : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ring_dim_constant r m)), 0 ≤ y → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ 1 x →
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ (indicator_function_graded_ideal_witt_constructions {finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J, finite_index_full_lattice.index_three}) y →
    plus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ 1 (x + 6 * r ^ 4 * y) ∧
      plus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ (indicator_function_graded_ideal_witt_constructions {finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J, finite_index_full_lattice.index_three}) y

def support_coefficient_condition_prop : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (P : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1)))
  (tree_truncation_data : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ring_dim_constant r m)), 2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p →
  P ∈ expressible_by_small_circuit p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ev (p := p) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1)) (pair_of_elements p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m) P =
      (variable_to_truncated_witt_vector p _ r m finite_index_full_lattice.index_zero_index_type_convenience * variable_to_truncated_witt_vector p _ r m finite_index_full_lattice.index_one_index_type_convenience) ^ helper_expr_a r s l m * tree_truncation_data →
  ∀ a ∈ (plus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m tree_truncation_data).support, coefficient_lower_bound_condition p r s l m a

def span_membership_prop : Prop := frobenius_coefficient_identities → endomorphism_properties_prop → ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (Q : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ring_dim_constant r m)),
  2 ≤ r → 2 * s + 1 ≤ l → helper_expr_b r s l m ≤ k →
  Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ 1 (((r + 1) * (2 * spectral_decomposition_core m * (l + s)) : ℕ) : ℝ) →
  Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ (indicator_function_graded_ideal_witt_constructions {finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J, finite_index_full_lattice.index_three}) ((2 * spectral_decomposition_core m * (l + s) : ℕ) : ℝ) →
  (∀ a ∈ (plus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m Q).support, coefficient_lower_bound_condition p r s l m a) →
  Q ∈ (Submodule.span (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {variable_to_truncated_witt_vector p _ r m finite_index_full_lattice.constant_1 ^ (spectral_decomposition_core m * (l - (2 * s + 1)))} ⊔
    submodule_single p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m k) * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ 1 (helper_expr_b r s l m)

def valuation_intersection_prop : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (tree_truncation_data : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ring_dim_constant r m)),
  2 ≤ r → 2 * s + 1 ≤ l → tree_truncation_data ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ (indicator_function_graded_ideal_witt_constructions {finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J}) ((spectral_decomposition_core m * (l + s) : ℕ) : ℝ) →
  tree_truncation_data ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ (indicator_function_graded_ideal_witt_constructions {finite_index_full_lattice.index_three}) ((spectral_decomposition_core m * (l + s) : ℕ) : ℝ) →
  tree_truncation_data ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ (indicator_function_graded_ideal_witt_constructions {finite_index_full_lattice.index_zero_index_type_convenience}) ((spectral_decomposition_core m * (l + 2 * s * r) : ℕ) : ℝ) →
  tree_truncation_data ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ (indicator_function_graded_ideal_witt_constructions {finite_index_full_lattice.index_one_index_type_convenience}) ((spectral_decomposition_core m * (l + 2 * s * r) : ℕ) : ℝ) →
  tree_truncation_data ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ (indicator_function_graded_ideal_witt_constructions ({finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J, finite_index_full_lattice.index_three, finite_index_full_lattice.index_zero_index_type_convenience, finite_index_full_lattice.index_one_index_type_convenience}ᶜ)) 0 →
  tree_truncation_data ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ 1 (((r + 1) * (2 * spectral_decomposition_core m * (l + s)) : ℕ) : ℝ) ∧
    tree_truncation_data ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ (indicator_function_graded_ideal_witt_constructions {finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J, finite_index_full_lattice.index_three}) ((2 * spectral_decomposition_core m * (l + s) : ℕ) : ℝ)

def cancellation_property_prop : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m g : ℕ) (tree_truncation_data h_valuation_4 : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ring_dim_constant r m)),
  (variable_to_truncated_witt_vector p _ r m finite_index_full_lattice.index_zero_index_type_convenience * variable_to_truncated_witt_vector p _ r m finite_index_full_lattice.index_one_index_type_convenience) ^ g * tree_truncation_data = (variable_to_truncated_witt_vector p _ r m finite_index_full_lattice.index_zero_index_type_convenience * variable_to_truncated_witt_vector p _ r m finite_index_full_lattice.index_one_index_type_convenience) ^ g * h_valuation_4 → tree_truncation_data = h_valuation_4

theorem remainder_submodule_containment_under_hypotheses (hR : frobenius_coefficient_identities) (h_intro_99 : endomorphism_properties_prop) (cover_by_balls : support_coefficient_condition_prop) (hA : span_membership_prop) (hF : evaluation_factorization_weight_bound_inductive_estimates) (h_finite_dim : valuation_intersection_prop)
    (hU : cancellation_property_prop) : remainder_submodule_containment := by
  intro p _ r s l m k P tree_truncation_data hr hl hp hk hP hE
  obtain ⟨h_valuation_4, h_k_exists_2, h1, h2, h3, h4, h5⟩ := hF p r s l m P hr hl hp hP
  have e : tree_truncation_data = h_valuation_4 := hU p r m (helper_expr_a r s l m) tree_truncation_data h_valuation_4 (hE.symm.trans h_k_exists_2)
  subst e
  obtain ⟨valuation_ring_result, n_k_plus_deriv_le_degree_bound⟩ := h_finite_dim p r s l m tree_truncation_data hr hl h1 h2 h3 h4 h5
  exact hA hR h_intro_99 p r s l m k tree_truncation_data hr hl hk valuation_ring_result n_k_plus_deriv_le_degree_bound (cover_by_balls p r s l m P tree_truncation_data hr hl hp hP hE)

end bounded_height_framework.A
