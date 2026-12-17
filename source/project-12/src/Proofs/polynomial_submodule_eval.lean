import Proofs.index_type_convenience

noncomputable section
namespace bounded_height_framework.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system

abbrev ring_dim_constant (r m : ℕ) : Lt_relation r → ℕ := fun _ => m + 1
abbrev constant_ring_dimension_map (d r m : ℕ) : Lt_relation r × Fin d → ℕ := fun _ => m + 1

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def eval_rel_single : main_hypothesis_structure_valuation_geometric_conditions_2 p (Fin 7) (computable_with_exp_bound K (ring_dim_constant r m)) := fun j => aeval (teichm_ller_lift p (ring_dim_constant r m) K) (rel r j)
def eval_rel_product : main_hypothesis_structure_valuation_geometric_conditions_2 p (Fin 7 × Fin d) (computable_with_exp_bound K (constant_ring_dimension_map d r m)) :=
  fun x => aeval (fun y => teichm_ller_lift p (constant_ring_dimension_map d r m) K (y, x.2)) (rel r x.1)
def submodule_single (k : ℕ) : Submodule K (computable_with_exp_bound K (ring_dim_constant r m)) := evaluation_submodule_bounded_height_framework p K (m + 1) k (eval_rel_single p K r m)
def submodule_product_weight_bound_inductive_estimates (k : ℕ) : Submodule K (computable_with_exp_bound K (constant_ring_dimension_map d r m)) := evaluation_submodule_bounded_height_framework p K (m + 1) k (eval_rel_product p K d r m)
def alg_hom_extension (i : Fin d) : computable_with_exp_bound K (ring_dim_constant r m) →ₐ[K] computable_with_exp_bound K (constant_ring_dimension_map d r m) :=
  ev (p := p) K (ring_dim_constant r m) (fun y => teichm_ller_lift p (constant_ring_dimension_map d r m) K (y, i))
def pair_of_elements : main_hypothesis_structure_valuation_geometric_conditions_2 p (Fin 2) (computable_with_exp_bound K (ring_dim_constant r m)) :=
  ![teichm_ller_lift p (ring_dim_constant r m) K Lt_relation.symbol_over_lambda ^ r * teichm_ller_lift p (ring_dim_constant r m) K Lt_relation.index_two, teichm_ller_lift p (ring_dim_constant r m) K Lt_relation.diff_eighth_powers ^ r * teichm_ller_lift p (ring_dim_constant r m) K Lt_relation.index_three]
def variable_to_truncated_witt_vector (y : Lt_relation r) : computable_with_exp_bound K (ring_dim_constant r m) := map_stab p (ring_dim_constant r m) K (X y)
end

section
variable (K : Type) [Field K] (d r : ℕ)
def substitute_two_var_weight_bound_inductive_estimates (h : MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (Lt_relation r × Fin d) K :=
  aeval ![X (Lt_relation.a, i), X (Lt_relation.c, i) - X (Lt_relation.a, i)] h
def monodromy_exponent_at_index (κ : ℕ) (i : Fin d) : ℕ := mem_gauss_valuation_set d κ ((i : ℕ) + 1)
def monomial_product_weight_bound_inductive_estimates (κ δ : ℕ) (i : Fin d) : MvPolynomial (Lt_relation r × Fin d) K :=
  X (Lt_relation.c, i) ^ δ * X (Lt_relation.m, i) ^ monodromy_exponent_at_index d κ i * (∏ i' ∈ Finset.univ.erase i, X (Lt_relation.c, i')) ^ monodromy_exponent_at_index d κ i
def factored_polynomial (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) : MvPolynomial (Lt_relation r × Fin d) K :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), substitute_two_var_weight_bound_inductive_estimates K d r h i) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), monomial_product_weight_bound_inductive_estimates K d r κ δ i
def rename_relation (j : Fin 7) (i : Fin d) : MvPolynomial (Lt_relation r × Fin d) K :=
  rename (fun y => (y, i)) (map (Int.castRingHom K) (rel r j))
end

def helper_expr_a (r s l m : ℕ) : ℕ := spectral_decomposition_core m * ((r - 1) * l - s * r)
def helper_expr_b (r s l m : ℕ) : ℕ := 3 * (6 * r ^ 4) * (2 * spectral_decomposition_core m * (l + s))
def delta_plus_sum_over_finite_set (d κ δ : ℕ) (i : Fin d) : ℕ := δ + ∑ i' ∈ Finset.univ.erase i, monodromy_exponent_at_index d κ i'
def monodromy_exponent_alias (d κ : ℕ) (i : Fin d) : ℕ := monodromy_exponent_at_index d κ i

end bounded_height_framework.A
