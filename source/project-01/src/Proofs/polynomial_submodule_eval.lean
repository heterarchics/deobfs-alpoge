import Proofs.index_type_convenience

noncomputable section
namespace bounded_height_framework_2.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework_2.number_field_data

abbrev ring_dim (r m : ℕ) : finite_index_full_lattice r → ℕ := fun _ => m + 1
abbrev constant_ring_dimension_map (d r m : ℕ) : finite_index_full_lattice r × Fin d → ℕ := fun _ => m + 1

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def evaluate_polynomials : valuation_ring_structure p (Fin 7) (computable_with_exp_bound K (ring_dim r m)) := fun j => aeval (teichm_ller_lift p (ring_dim r m) K) (rel r j)
def eval_rel_product : valuation_ring_structure p (Fin 7 × Fin d) (computable_with_exp_bound K (constant_ring_dimension_map d r m)) :=
  fun x => aeval (fun y => teichm_ller_lift p (constant_ring_dimension_map d r m) K (y, x.2)) (rel r x.1)
def submodule_from_polys (k : ℕ) : Submodule K (computable_with_exp_bound K (ring_dim r m)) := evaluation_submodule_bounded_height_framework p K (m + 1) k (evaluate_polynomials p K r m)
def submodule_from_polynomials (k : ℕ) : Submodule K (computable_with_exp_bound K (constant_ring_dimension_map d r m)) := evaluation_submodule_bounded_height_framework p K (m + 1) k (eval_rel_product p K d r m)
def alg_hom_extension (i : Fin d) : computable_with_exp_bound K (ring_dim r m) →ₐ[K] computable_with_exp_bound K (constant_ring_dimension_map d r m) :=
  ev (p := p) K (ring_dim r m) (fun y => teichm_ller_lift p (constant_ring_dimension_map d r m) K (y, i))
def pair_of_elements : valuation_ring_structure p (Fin 2) (computable_with_exp_bound K (ring_dim r m)) :=
  ![teichm_ller_lift p (ring_dim r m) K finite_index_full_lattice.forall_from_sigma_predicate ^ r * teichm_ller_lift p (ring_dim r m) K finite_index_full_lattice.coefficient_zero_on_inr, teichm_ller_lift p (ring_dim r m) K finite_index_full_lattice.weight_of_pair ^ r * teichm_ller_lift p (ring_dim r m) K finite_index_full_lattice.index_three]
def variable_to_witt (y : finite_index_full_lattice r) : computable_with_exp_bound K (ring_dim r m) := d_minus p (ring_dim r m) K (X y)
end

section
variable (K : Type) [Field K] (d r : ℕ)
def evaluate_two_var_poly (h : MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (finite_index_full_lattice r × Fin d) K :=
  aeval ![X (finite_index_full_lattice.a, i), X (finite_index_full_lattice.c, i) - X (finite_index_full_lattice.a, i)] h
def monodromy_exponent_at_index (κ : ℕ) (i : Fin d) : ℕ := exists_renaming_subgroup d κ ((i : ℕ) + 1)
def quadratic_over_linear_bound (κ δ : ℕ) (i : Fin d) : MvPolynomial (finite_index_full_lattice r × Fin d) K :=
  X (finite_index_full_lattice.c, i) ^ δ * X (finite_index_full_lattice.m, i) ^ monodromy_exponent_at_index d κ i * (∏ i' ∈ Finset.univ.erase i, X (finite_index_full_lattice.c, i')) ^ monodromy_exponent_at_index d κ i
def factored_polynomial (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) : MvPolynomial (finite_index_full_lattice r × Fin d) K :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), evaluate_two_var_poly K d r h i) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), quadratic_over_linear_bound K d r κ δ i
def rename_relation (j : Fin 7) (i : Fin d) : MvPolynomial (finite_index_full_lattice r × Fin d) K :=
  rename (fun y => (y, i)) (map (Int.castRingHom K) (rel r j))
end

def helper_expr_a (r s l m : ℕ) : ℕ := spectral_decomposition_core m * ((r - 1) * l - s * r)
def helper_expr_b (r s l m : ℕ) : ℕ := 3 * (6 * r ^ 4) * (2 * spectral_decomposition_core m * (l + s))
def delta_plus_sum_over_finite_set (d κ δ : ℕ) (i : Fin d) : ℕ := δ + ∑ i' ∈ Finset.univ.erase i, monodromy_exponent_at_index d κ i'
def monodromy_exponent_alias (d κ : ℕ) (i : Fin d) : ℕ := monodromy_exponent_at_index d κ i

end bounded_height_framework_2.A
