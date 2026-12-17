import Proofs.minkowski_constraint_system
import Proofs.witt_weighted_homogeneous_ideal

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.complex_structure_matrix.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski

abbrev move_type (r : ℕ) : Type := index_type_algebraic_number_theory_minkowski r

namespace move_type
variable {r : ℕ}
abbrev index_zero_index_type_constructors_3 : move_type r := .inl 0
abbrev index_one_index_type_constructors_3 : move_type r := .inl 1
abbrev beta : move_type r := .inl 2
abbrev index_type_constructor : move_type r := .inl 3
abbrev zeta : move_type r := .inl 4
abbrev delta_index : move_type r := .inl 5
abbrev def_complement_element : move_type r := .inl 6
abbrev lead : move_type r := .inl 7
abbrev eta_index : move_type r := .inl 8
abbrev theta_index : move_type r := .inl 9
abbrev index_var (j : Fin (r ^ 2 + 1)) : move_type r := .inr j
end move_type

abbrev ring_dim (r m : ℕ) : move_type r → ℕ := fun _ => m + 1

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def evaluate_polynomials (ρ : Fin 5 → MvPolynomial (move_type r) (WittVector p K)) : triplet_structure p (Fin 5) (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))) (teichm_ller_lift p (ring_dim r m) K) (ρ j)

def submodule_from_polys (k : ℕ) (ρ : Fin 5 → MvPolynomial (move_type r) (WittVector p K)) : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)) :=
  evaluation_submodule_bounded_height_framework p K (m + 1) k (evaluate_polynomials p K r m ρ)

def variable_to_witt (y : move_type r) : main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m) := conjugate_tau p (ring_dim r m) K (X y)

def base_pair : triplet_structure p (Fin 2) (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)) :=
  ![teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3, teichm_ller_lift p (ring_dim r m) K move_type.index_one_index_type_constructors_3]

def polynomial_from_product (K' : ℕ) {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    Fin 5 → MvPolynomial (move_type r) (WittVector p K) :=
  constraint_system_algebraic_number_theory_minkowski r K' (C g₀ * ∏ v, (X 1 - C (θ v) * X 0)) s₀ n₀ M

def eval2_witt_map_weighted_homogeneous_ideal_bound (G : MvPolynomial (Fin 2) (WittVector p K)) : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)) :=
  eval₂ (WittVector.map (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))) (base_pair p K r m) G

def interpolation_product {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)) :=
  WittVector.map C g₀ * ∏ w ∈ Finset.univ.erase v,
    (teichm_ller_lift p (ring_dim r m) K move_type.index_one_index_type_constructors_3 - WittVector.map C (θ w) * teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3)

end

def height_bound_max_expression (q r : ℕ) (τ : move_type r → ℝ) : ℝ :=
  max (τ move_type.index_zero_index_type_constructors_3) (max (τ move_type.index_one_index_type_constructors_3) ((r * τ move_type.beta + τ move_type.index_type_constructor) / q))

end bounded_height_framework.algebraic_number_theory_minkowski.complex_structure_matrix.polynomial_data_structure
