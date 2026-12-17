import Proofs.weight_lattice_factorization
import Proofs.bounded_field_degree_2
import Proofs.bounded_coefficient_decomposition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix data_bundle_almost_complex_lattice_automorphic
open frobenius_lift_framework (rule_entry graded_structure)
open Lie (is_good_transform)
section
variable (p : ℕ) {n l m : ℕ} (H : graded_structure n l) (μ : Fin l → ℤ) (Λ : algebraic_group_decomposition.lie_algebra_basis_structure l) {A R : Type} [CommRing A] [CommRing R]
variable (a : matrix_inverse_data n m R)
end
def prime_bounded_dot_product_condition (term_lkhxgh : ℕ) (Sₜ : fast_growing_bounds_algebraic.Y.bound_predicate) (Q : ∀ (_ : ℕ) {n l : ℕ}, graded_structure n l → (Fin l → ℤ) → algebraic_group_decomposition.lie_algebra_basis_structure l → ℕ → Prop) : Prop :=
  algebraic_group_decomposition.bounded_coefficient_existence_algebraic_group_decomposition (term_lkhxgh := term_lkhxgh) (Sₜ := Sₜ) fun H c Λ => ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → Q p H μ Λ c
theorem prime_bounded_dot_product_condition.up {pad_dim term_lkhxgh shift_le_out_inst : ℕ} {Sₜ s_t_2 : fast_growing_bounds_algebraic.Y.bound_predicate} {Q} (shift_le_inst : prime_bounded_dot_product_condition (term_lkhxgh := pad_dim) (Sₜ := s_t_2) Q) [h_eq_10 : fast_growing_bounds_algebraic.Y.shift_le_out Sₜ s_t_2 shift_le_out_inst]
    [fast_growing_bounds_algebraic.Y.Le (Nat.add pad_dim shift_le_out_inst) term_lkhxgh] : prime_bounded_dot_product_condition (term_lkhxgh := term_lkhxgh) (Sₜ := Sₜ) Q := almost_complex_lattice_automorphic.algebraic_group_decomposition.bounded_coefficient_existence_algebraic_group_decomposition.up shift_le_inst
section
variable {p : ℕ} (e : Loc p)
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] (e : p_adic_data_structure D C p)
variable {e}
variable (e)
def tower_positive_condition (term_lkhxgh : ℕ) (Sₜ : fast_growing_bounds_algebraic.Y.bound_predicate) (Q : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime], p_adic_data_structure D C p → ℕ → Prop) : Prop :=
  ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (g : local_data_structure_weight_decomposition_proximity D C), Top.is_zero_or_monomial D → fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds C).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds g).tower_le_prod (Sₜ)))) term_lkhxgh fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun c => 0 < c ∧
    ∀ (p : ℕ) [Fact p.Prime] (e : p_adic_data_structure D C p), e.tolocal_data_structure_weight_decomposition_proximity = g → c < p → Q e c
theorem tower_positive_condition.up {pad_dim term_lkhxgh shift_le_out_inst : ℕ} {Sₜ s_t_2 : fast_growing_bounds_algebraic.Y.bound_predicate} {Q} (shift_le_inst : tower_positive_condition (term_lkhxgh := pad_dim) (Sₜ := s_t_2) Q) [h_eq_10 : fast_growing_bounds_algebraic.Y.shift_le_out Sₜ s_t_2 shift_le_out_inst]
    [fast_growing_bounds_algebraic.Y.Le (Nat.add pad_dim shift_le_out_inst) term_lkhxgh] : tower_positive_condition (term_lkhxgh := term_lkhxgh) (Sₜ := Sₜ) Q := @fun x0 x1 c0_prime_bound n0_times_c0_cubed_bound => (@shift_le_inst x0 x1 c0_prime_bound n0_times_c0_cubed_bound).lift h_eq_10
def tower_condition_level_35 : Prop := tower_positive_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 35)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun e c => ∃ Y, approximation_scheme_axioms e c Y
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
