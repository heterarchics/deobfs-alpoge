import Proofs.weight_bound_inductive_step

noncomputable section
namespace bounded_height_framework.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.number_field_data

def multivar_poly_a (r : ℕ) : MvPolynomial (join_of_ring_hom_ranges r) ℤ := power_2 r 0 * (power_2 r 2 * X (join_of_ring_hom_ranges.q 1) + X join_of_ring_hom_ranges.weight_of_pair ^ r * power_2 r 1 * X (join_of_ring_hom_ranges.q 2))
def multivar_poly_b (r : ℕ) : MvPolynomial (join_of_ring_hom_ranges r) ℤ := power_2 r 1 * (power_2 r 2 * X (join_of_ring_hom_ranges.q 0) - X join_of_ring_hom_ranges.index_zero_index_type_convenience ^ r * power_2 r 0 * X (join_of_ring_hom_ranges.q 2))

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
def plus_endomorphism : computable_with_exp_bound K (ring_dim_constant r m) →ₐ[K] computable_with_exp_bound K (ring_dim_constant r m) :=
  ev (p := p) K (ring_dim_constant r m) fun y => if y = join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J then teichm_ller_lift p (ring_dim_constant r m) K join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J + aeval (teichm_ller_lift p (ring_dim_constant r m) K) (multivar_poly_a r)
    else if y = join_of_ring_hom_ranges.index_three then teichm_ller_lift p (ring_dim_constant r m) K join_of_ring_hom_ranges.index_three + aeval (teichm_ller_lift p (ring_dim_constant r m) K) (multivar_poly_b r) else teichm_ller_lift p (ring_dim_constant r m) K y
def minus_endomorphism : computable_with_exp_bound K (ring_dim_constant r m) →ₐ[K] computable_with_exp_bound K (ring_dim_constant r m) :=
  ev (p := p) K (ring_dim_constant r m) fun y => if y = join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J then teichm_ller_lift p (ring_dim_constant r m) K join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J - aeval (teichm_ller_lift p (ring_dim_constant r m) K) (multivar_poly_a r)
    else if y = join_of_ring_hom_ranges.index_three then teichm_ller_lift p (ring_dim_constant r m) K join_of_ring_hom_ranges.index_three - aeval (teichm_ller_lift p (ring_dim_constant r m) K) (multivar_poly_b r) else teichm_ller_lift p (ring_dim_constant r m) K y
end

def variable_embedding_weight_bound_inductive_estimates {r m : ℕ} (y : join_of_ring_hom_ranges r) : tree_node_tree_pullback_submodule (ring_dim_constant r m) := ⟨(y, 0), Nat.succ_pos m⟩

def coefficient_lower_bound_condition (p r s l m : ℕ) (a : grid_index_type (ring_dim_constant r m)) : Prop :=
  1 ≤ max_fiber_cardinality p (indicator_function_graded_ideal_witt_constructions {join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J, join_of_ring_hom_ranges.index_three}) a ∨
    ∀ (v : Fin 3) (j : Fin (r ^ 2 + 1)), 2 ≤ entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds.ex r j →
      (entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds.ex r j - 1) * (spectral_decomposition_core m * (l - (2 * s + 1))) * p ^ m ≤ a (variable_embedding_weight_bound_inductive_estimates (join_of_ring_hom_ranges.u v j))

def endomorphism_properties_prop : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m : ℕ), 2 ≤ r →
  (∀ Q, minus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) r m (plus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) r m Q) = Q) ∧
  (∀ (j : ℕ) (hj : j < m + 1), minus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) r m (X ⟨(join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J, j), hj⟩) = (eval_rel_single p _ r m 0).coeff j ∧
    minus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) r m (X ⟨(join_of_ring_hom_ranges.index_three, j), hj⟩) = (eval_rel_single p _ r m 1).coeff j) ∧
  (∀ (y : join_of_ring_hom_ranges r) (j : ℕ) (hj : j < m + 1), y ≠ join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J → y ≠ join_of_ring_hom_ranges.index_three →
    minus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) r m (X ⟨(y, j), hj⟩) = X ⟨(y, j), hj⟩) ∧
  (∀ (x : ℝ) (Q : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) (ring_dim_constant r m)), 0 ≤ x → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ 1 x →
    minus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) r m Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ 1 (6 * r ^ 4 * x)) ∧
  ∀ (x y : ℝ) (Q : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) (ring_dim_constant r m)), 0 ≤ y → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ 1 x →
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ (indicator_function_graded_ideal_witt_constructions {join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J, join_of_ring_hom_ranges.index_three}) y →
    plus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) r m Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ 1 (x + 6 * r ^ 4 * y) ∧
      plus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) r m Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ (indicator_function_graded_ideal_witt_constructions {join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J, join_of_ring_hom_ranges.index_three}) y

def support_coefficient_condition_prop : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (P : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) (const_fin_fun 2 (m + 1)))
  (valuation_ring_structure : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) (ring_dim_constant r m)), 2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p →
  P ∈ expressible_by_small_circuit p (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ev (p := p) (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) (const_fin_fun 2 (m + 1)) (pair_of_elements p (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) r m) P =
      (variable_to_truncated_witt_vector p _ r m join_of_ring_hom_ranges.index_zero_index_type_convenience * variable_to_truncated_witt_vector p _ r m join_of_ring_hom_ranges.weight_of_pair) ^ helper_expr_a r s l m * valuation_ring_structure →
  ∀ a ∈ (plus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) r m valuation_ring_structure).support, coefficient_lower_bound_condition p r s l m a

def span_membership_prop : Prop := frobenius_coefficient_identities → endomorphism_properties_prop → ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (Q : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) (ring_dim_constant r m)),
  2 ≤ r → 2 * s + 1 ≤ l → helper_expr_b r s l m ≤ k →
  Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ 1 (((r + 1) * (2 * spectral_decomposition_core m * (l + s)) : ℕ) : ℝ) →
  Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ (indicator_function_graded_ideal_witt_constructions {join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J, join_of_ring_hom_ranges.index_three}) ((2 * spectral_decomposition_core m * (l + s) : ℕ) : ℝ) →
  (∀ a ∈ (plus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) r m Q).support, coefficient_lower_bound_condition p r s l m a) →
  Q ∈ (Submodule.span (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) {variable_to_truncated_witt_vector p _ r m join_of_ring_hom_ranges.teichmuller_product ^ (spectral_decomposition_core m * (l - (2 * s + 1)))} ⊔
    submodule_single p (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) r m k) * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ 1 (helper_expr_b r s l m)

def valuation_intersection_prop : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (valuation_ring_structure : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) (ring_dim_constant r m)),
  2 ≤ r → 2 * s + 1 ≤ l → valuation_ring_structure ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ (indicator_function_graded_ideal_witt_constructions {join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J}) ((spectral_decomposition_core m * (l + s) : ℕ) : ℝ) →
  valuation_ring_structure ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ (indicator_function_graded_ideal_witt_constructions {join_of_ring_hom_ranges.index_three}) ((spectral_decomposition_core m * (l + s) : ℕ) : ℝ) →
  valuation_ring_structure ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ (indicator_function_graded_ideal_witt_constructions {join_of_ring_hom_ranges.index_zero_index_type_convenience}) ((spectral_decomposition_core m * (l + 2 * s * r) : ℕ) : ℝ) →
  valuation_ring_structure ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ (indicator_function_graded_ideal_witt_constructions {join_of_ring_hom_ranges.weight_of_pair}) ((spectral_decomposition_core m * (l + 2 * s * r) : ℕ) : ℝ) →
  valuation_ring_structure ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ (indicator_function_graded_ideal_witt_constructions ({join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J, join_of_ring_hom_ranges.index_three, join_of_ring_hom_ranges.index_zero_index_type_convenience, join_of_ring_hom_ranges.weight_of_pair}ᶜ)) 0 →
  valuation_ring_structure ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ 1 (((r + 1) * (2 * spectral_decomposition_core m * (l + s)) : ℕ) : ℝ) ∧
    valuation_ring_structure ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ (indicator_function_graded_ideal_witt_constructions {join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J, join_of_ring_hom_ranges.index_three}) ((2 * spectral_decomposition_core m * (l + s) : ℕ) : ℝ)

def cancellation_property_prop : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m g : ℕ) (valuation_ring_structure h_valuation_6 : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) (ring_dim_constant r m)),
  (variable_to_truncated_witt_vector p _ r m join_of_ring_hom_ranges.index_zero_index_type_convenience * variable_to_truncated_witt_vector p _ r m join_of_ring_hom_ranges.weight_of_pair) ^ g * valuation_ring_structure = (variable_to_truncated_witt_vector p _ r m join_of_ring_hom_ranges.index_zero_index_type_convenience * variable_to_truncated_witt_vector p _ r m join_of_ring_hom_ranges.weight_of_pair) ^ g * h_valuation_6 → valuation_ring_structure = h_valuation_6

theorem remainder_submodule_containment_under_hypotheses (hR : frobenius_coefficient_identities) (h_intro_93 : endomorphism_properties_prop) (cover_by_balls_2 : support_coefficient_condition_prop) (hA : span_membership_prop) (hF : evaluation_factorization_weight_bound_inductive_estimates) (h_finite_dim_2 : valuation_intersection_prop)
    (hU : cancellation_property_prop) : remainder_submodule_containment := by
  intro p _ r s l m k P valuation_ring_structure hr hl hp hk hP hE
  obtain ⟨h_valuation_6, h_k_exists_2, h1, h2, h3, h4, h5⟩ := hF p r s l m P hr hl hp hP
  have e : valuation_ring_structure = h_valuation_6 := hU p r m (helper_expr_a r s l m) valuation_ring_structure h_valuation_6 (hE.symm.trans h_k_exists_2)
  subst e
  obtain ⟨valuation_ring_result, n_k_plus_deriv_le_degree_bound⟩ := h_finite_dim_2 p r s l m valuation_ring_structure hr hl h1 h2 h3 h4 h5
  exact hA hR h_intro_93 p r s l m k valuation_ring_structure hr hl hk valuation_ring_result n_k_plus_deriv_le_degree_bound (cover_by_balls_2 p r s l m P valuation_ring_structure hr hl hp hP hE)

end bounded_height_framework.A
