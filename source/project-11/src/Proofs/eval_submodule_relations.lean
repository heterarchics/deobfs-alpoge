import Proofs.probabilistic_independence_bounds_3
import Proofs.prime_factorization_bounds
import Proofs.frobenius_lift_filtration
import Proofs.index_type_convenience
import Proofs.height_data_and_rules
import Proofs.zmod_lattice_rank
import Proofs.expression_tree_distance_bounds
import Proofs.homogeneous_polynomial_existence

section

noncomputable section

namespace multivariate_polynomial_homogeneous.witt_vector_polynomial_bounds

open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

abbrev constant_dim_single_value (r m : ℕ) : bounded_height_framework.height_bound_monomial_system.index_type_convenience r → ℕ := fun _ => m + 1

abbrev constant_dim_product_value (d r m : ℕ) : bounded_height_framework.height_bound_monomial_system.index_type_convenience r × Fin d → ℕ := fun _ => m + 1

section valuation_subring_bundle

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def eval_map_fin7_relations : witt_vector_family p (Fin 7) (computable_with_exp_bound K (constant_dim_single_value r m)) :=
  fun j => aeval (teichm_ller_lift p (constant_dim_single_value r m) K) (bounded_height_framework.height_bound_monomial_system.rel r j)

def eval_map_fin7_product_relations : witt_vector_family p (Fin 7 × Fin d) (computable_with_exp_bound K (constant_dim_product_value d r m)) :=
  fun x => aeval (fun y => teichm_ller_lift p (constant_dim_product_value d r m) K (y, x.2)) (bounded_height_framework.height_bound_monomial_system.rel r x.1)

def evaluation_submodule_from_relations (k : ℕ) : Submodule K (computable_with_exp_bound K (constant_dim_single_value r m)) :=
  bounded_height_framework.evaluation_submodule_bounded_height_framework p K (m + 1) k (eval_map_fin7_relations p K r m)

def submodule_from_eval_product_at_k (k : ℕ) : Submodule K (computable_with_exp_bound K (constant_dim_product_value d r m)) :=
  bounded_height_framework.evaluation_submodule_bounded_height_framework p K (m + 1) k (eval_map_fin7_product_relations p K d r m)

def alg_hom_extend_index (i : Fin d) : computable_with_exp_bound K (constant_dim_single_value r m) →ₐ[K] computable_with_exp_bound K (constant_dim_product_value d r m) :=
  ev (p := p) K (constant_dim_single_value r m) (fun y => teichm_ller_lift p (constant_dim_product_value d r m) K (y, i))

def pair_of_polynomials_vector : witt_vector_family p (Fin 2) (computable_with_exp_bound K (constant_dim_single_value r m)) :=
  ![teichm_ller_lift p (constant_dim_single_value r m) K bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience ^ r * teichm_ller_lift p (constant_dim_single_value r m) K
      bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two,
    teichm_ller_lift p (constant_dim_single_value r m) K bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience ^ r * teichm_ller_lift p (constant_dim_single_value r m) K
                     bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three]

def eval_X_at_element (y : bounded_height_framework.height_bound_monomial_system.index_type_convenience r) : computable_with_exp_bound K (constant_dim_single_value r m) := map_stab p (constant_dim_single_value r m) K (X y)

end valuation_subring_bundle

section subalgebra_extension_existence

variable (K : Type) [Field K] (d r : ℕ)

def substitute_two_var_witt_vector_polynomial_bounds_2 (h : MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r × Fin d)
    K :=
  aeval ![X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.a, i), X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i) - X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.a, i)] h

def shifted_index_function (κ : ℕ) (i : Fin d) : ℕ := bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ ((i : ℕ) + 1)

def monomial_product_term (κ δ : ℕ) (i : Fin d) : MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r × Fin d) K :=
  X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i) ^ δ * X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.m, i) ^ shifted_index_function d κ i *
    (∏ i' ∈ Finset.univ.erase i, X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i')) ^ shifted_index_function d κ i

def split_product_polynomial (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) : MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r × Fin d) K :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), substitute_two_var_witt_vector_polynomial_bounds_2 K d r h i) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), monomial_product_term K d r κ δ i

def rename_relation_at_index_i (j : Fin 7) (i : Fin d) : MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r × Fin d) K :=
  rename (fun y => (y, i)) (map (Int.castRingHom K) (bounded_height_framework.height_bound_monomial_system.rel r j))

end subalgebra_extension_existence

def degree_formula_value (r s l m : ℕ) : ℕ := bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * ((r - 1) * l - s * r)

def complexity_bound_witt_vector_polynomial_bounds_2 (r s l m : ℕ) : ℕ := 3 * (6 * r ^ 4) * (2 * bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s))

def delta_plus_sum_excluding (d κ δ : ℕ) (i : Fin d) : ℕ :=
  δ + ∑ i' ∈ Finset.univ.erase i, shifted_index_function d κ i'

def alias_exponent_function (d κ : ℕ) (i : Fin d) : ℕ := shifted_index_function d κ i

section valuation_pullback_relations

def multivar_poly_first (r : ℕ) : MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r) ℤ :=
  bounded_height_framework.height_bound_monomial_system.power_2 r 0 * (bounded_height_framework.height_bound_monomial_system.power_2 r 2 * X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.q 1) + X bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience ^ r * bounded_height_framework.height_bound_monomial_system.power_2 r
      1 * X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.q 2))

def multivar_poly_second (r : ℕ) : MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r) ℤ :=
  bounded_height_framework.height_bound_monomial_system.power_2 r 1 * (bounded_height_framework.height_bound_monomial_system.power_2 r 2 * X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.q 0) - X bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience ^ r * bounded_height_framework.height_bound_monomial_system.power_2
      r 0 * X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.q 2))

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def alg_hom_plus_variant : computable_with_exp_bound K (constant_dim_single_value r m) →ₐ[K] computable_with_exp_bound K (constant_dim_single_value r m) :=
  ev (p := p) K (constant_dim_single_value r m) fun y =>
    if y = bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two then
      teichm_ller_lift p (constant_dim_single_value r m) K bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two + aeval (teichm_ller_lift p (constant_dim_single_value r m) K)
                       (multivar_poly_first r)
    else if y = bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three then
      teichm_ller_lift p (constant_dim_single_value r m) K bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three + aeval (teichm_ller_lift p (constant_dim_single_value r m) K)
                       (multivar_poly_second r)
    else teichm_ller_lift p (constant_dim_single_value r m) K y

def alg_hom_minus_variant : computable_with_exp_bound K (constant_dim_single_value r m) →ₐ[K] computable_with_exp_bound K (constant_dim_single_value r m) :=
  ev (p := p) K (constant_dim_single_value r m) fun y =>
    if y = bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two then
      teichm_ller_lift p (constant_dim_single_value r m) K bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two - aeval (teichm_ller_lift p (constant_dim_single_value r m) K)
                       (multivar_poly_first r)
    else if y = bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three then
      teichm_ller_lift p (constant_dim_single_value r m) K bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three - aeval (teichm_ller_lift p (constant_dim_single_value r m) K)
                       (multivar_poly_second r)
    else teichm_ller_lift p (constant_dim_single_value r m) K y

end valuation_pullback_relations

def embed_index_pair_with_zero {r m : ℕ} (y : bounded_height_framework.height_bound_monomial_system.index_type_convenience r) : tree_node_tree_pullback_submodule (constant_dim_single_value r m) := ⟨(y, 0), Nat.succ_pos
    m⟩

def valuation_lower_bound_condition_witt_vector_polynomial_bounds_2 (p r s l m : ℕ) (a : grid_index_type (constant_dim_single_value r m)) : Prop :=
  1 ≤ field_extension_degree p (indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three}) a ∨
    ∀ (v : Fin 3) (j : Fin (r ^ 2 + 1)), 2 ≤ entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds.ex r j →
      (entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds.ex r j - 1) * (bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l - (2 * s + 1))) * p ^ m ≤
        a (embed_index_pair_with_zero (bounded_height_framework.height_bound_monomial_system.index_type_convenience.u v j))

def weighted_trace_sum (r s l m : ℕ) (τ : bounded_height_framework.height_bound_monomial_system.index_type_convenience r → ℝ) : ℝ :=
  τ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two * ((bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s) : ℕ) : ℝ) + τ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three *
      ((bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s) : ℕ) : ℝ) +
    τ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience * ((bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + 2 * s * r) : ℕ) : ℝ) + τ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience *
        ((bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + 2 * s * r) : ℕ) : ℝ)

def constrained_submodule_set (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (τ : bounded_height_framework.height_bound_monomial_system.index_type_convenience r → ℝ) :
    Set (computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_dim_single_value r m)) :=
  {Q | Q ∈ (Submodule.span (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        {eval_X_at_element p _ r m bounded_height_framework.height_bound_monomial_system.index_type_convenience.constant_1 ^ (bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l - (2 * s + 1)))} ⊔
        evaluation_submodule_from_relations p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m k) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ 1 (complexity_bound_witt_vector_polynomial_bounds_2 r s l m) ∧
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ 1 (complexity_bound_witt_vector_polynomial_bounds_2 r s l m) ∧
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ τ (weighted_trace_sum r s l m τ)}

end multivariate_polynomial_homogeneous.witt_vector_polynomial_bounds
