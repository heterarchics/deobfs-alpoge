module
public import Proofs.poly_height_lower_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.height_bound_framework

abbrev ring_dim (r m : ℕ) : move_type r → ℕ := fun _ => m + 1

def twisted_gl_map (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) : WittVector p K →+* K :=
  (iterateFrobenius K p m).comp (WittVector.constantCoeff)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def evaluate_polynomials (ρ : Fin 5 → MvPolynomial (move_type r) (WittVector p K)) : triplet_structure p (Fin 5) (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))) (teichm_ller_lift p (ring_dim r m) K) (ρ j)

def submodule_from_polys (k : ℕ) (ρ : Fin 5 → MvPolynomial (move_type r) (WittVector p K)) : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)) :=
  evaluation_submodule_bounded_height_framework p K (m + 1) k (evaluate_polynomials p K r m ρ)

def submodule_from_polynomials (k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (move_type r) (WittVector p K)) :
    Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K (constant_level_map d r m)) :=
  evaluation_submodule_bounded_height_framework p K (m + 1) k (polynomial_evaluation_map_height_bound_framework_4 p K d r m ρ)

def alg_hom_extension (i : Fin d) : main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m) →ₐ[K] main_hypotheses_bundle_automorphic_transfer_framework_2 K (constant_level_map d r m) :=
  ev (p := p) K (ring_dim r m) (fun y => teichm_ller_lift p (constant_level_map d r m) K (y, i))

def variable_to_witt (y : move_type r) : main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m) := conjugate_tau p (ring_dim r m) K (X y)

def base_pair : triplet_structure p (Fin 2) (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)) :=
  ![teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3, teichm_ller_lift p (ring_dim r m) K move_type.index_one_index_type_constructors_3]

end

section subalgebra_extension_existence
variable (K : Type) [Field K] (d r : ℕ)

def evaluate_two_var_poly (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (move_type r × Fin d) K :=
  aeval ![X (move_type.index_zero_index_type_constructors_3, i), X (move_type.index_one_index_type_constructors_3, i)] (h i)

def monomial_times_evaluated_poly (root_of_power_in_ring_of_integers : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (move_type r × Fin d) K :=
  X (move_type.index_zero_index_type_constructors_3, i) ^ root_of_power_in_ring_of_integers * evaluate_two_var_poly K d r h i

def quadratic_over_linear_bound (root_of_power_in_ring_of_integers E : ℕ) (δ : Fin d → ℕ) (i : Fin d) : MvPolynomial (move_type r × Fin d) K :=
  X (move_type.index_zero_index_type_constructors_3, i) ^ (root_of_power_in_ring_of_integers + δ i) * (∏ i' ∈ Finset.univ.erase i, X (move_type.index_zero_index_type_constructors_3, i')) ^ E

def factored_polynomial (root_of_power_in_ring_of_integers : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (j : ℕ) :
    MvPolynomial (move_type r × Fin d) K :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), monomial_times_evaluated_poly K d r root_of_power_in_ring_of_integers h i) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), quadratic_over_linear_bound K d r root_of_power_in_ring_of_integers (E ((i : ℕ) + 1)) δ i

def total_degree_formula (root_of_power_in_ring_of_integers : ℕ) (E : ℕ → ℕ) (δ : Fin d → ℕ) (i : Fin d) : ℕ :=
  root_of_power_in_ring_of_integers + δ i + ∑ i' ∈ Finset.univ.erase i, E ((i' : ℕ) + 1)

def quadratic_relation_polynomial_weighted_homogeneous_ideal_bound (c : K) (i : Fin d) : MvPolynomial (move_type r × Fin d) K :=
  X (move_type.eta_index, i) * X (move_type.index_zero_index_type_constructors_3, i) + X (move_type.theta_index, i) * X (move_type.index_one_index_type_constructors_3, i) - C c

end subalgebra_extension_existence

end bounded_height_framework.height_bound_framework.polynomial_data_structure
