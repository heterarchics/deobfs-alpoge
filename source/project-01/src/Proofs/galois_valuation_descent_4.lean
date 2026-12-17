import Proofs.dual_basis_derivations
import Proofs.quadratic_form_admissibility

set_option autoImplicit false
noncomputable section
namespace analytic_box_measure_dynamics.W
open MvPolynomial reduction_valuation_roth special_subvariety_dynamical_conjectures

def jet_uniqueness_up_to_twist (H : equivariant_matrix) : Prop := ∀ (W : galois_setting) (K : W.F), H W K → ∃ (M b : ℕ) (θ : rigid_polynomial_system ℂ M (W.d ^ b)) (B : Set (Fin (M + 1) → ℂ)) (U : abelian_function_data θ B)
  (c : Fin (M + 1) → W.Ω) (a : W.Ω), 0 < b ∧ A.Std U ∧ A.compatible_norm_map_structure U ∧ epsilon_closure (ratio_in_field c) = K ∧ ((W.s ^ b) ∘ c = a • fun i => aeval c (θ.F i)) ∧
    ∀ (e : ℕ) (P : MvPolynomial (Fin (M + 1)) ℂ), P.IsHomogeneous e → (aeval c P = 0 ↔ ∀ x ∈ B, eval x P = 0)
def lift_to_sequence (A : A.mass_structure) : height_axiom_structure := fun _ _ x => A.h x
def subgroup_from_local_data (H : equivariant_matrix) : Prop := ∀ (W : galois_setting) (T : W.F) (τ : ℂ ≃+* ℂ), equivariant_projection T → ∃ (W' : galois_setting) (e : W'.Ω →+* W.Ω), W'.d ∈ Submonoid.powers W.d ∧ Set.range e = T ∧
  (∀ c, e (algebraMap ℂ _ (τ c)) = algebraMap ℂ _ c) ∧ ∀ (K K₁ : W.F) (K' K₁' : W'.F), e '' K' = K → e '' K₁' = K₁ →
    (equivariant_projection K ↔ equivariant_projection K') ∧ specialized_dimension K = specialized_dimension K' ∧ (H W K ↔ H W' K') ∧ (equivariant_projection K₁ → (all_splitting_conditions K K₁ ↔ all_splitting_conditions K' K₁') ∧ (type_g K K₁ ↔ type_g K' K₁')) ∧ ∀ O, strong_nondegeneracy O →
      strong_nondegeneracy (W := W') (O.comap e) ∧ (equivariant_projection K → ∀ j, data_structure_height_bounds_and_theta_series_approximation O K j ↔ data_structure_height_bounds_and_theta_series_approximation (O.comap e) K' j) ∧ ∀ A A' : analytic_box_measure_dynamics.A.mass_structure, (∀ n (x : Fin n → ℂ), A'.h (τ ∘ x) = A.h x) →
        choice_admissibility (lift_to_sequence A) O → choice_admissibility (W := W') (lift_to_sequence A') (O.comap e)
def main_implication_galois_valuation_descent (H : equivariant_matrix) : Prop := (∀ A n, valuation_property_by_invariant_n H (lift_to_sequence A) n) → existence_maximal_hereditary H → jet_uniqueness_up_to_twist H → A.transcendence_degree

theorem top (H : equivariant_matrix) (lattice_span : bounded_isomorphism_conjecture) (pattern_combine_with_sequence : existence_maximal_hereditary H) (iterated_power_tower_bounded_height_finiteness : hereditary_upward_closed H) (g : maximality_from_non_relation H) (iterated_ackermann_bound_galois_descent_iterated_bounds : ∀ A, non_splitting_chain (lift_to_sequence A)) (h_bound_le_threshold : ∀ A, gl_valuation_lift H (lift_to_sequence A))
    (coeff_map_sum : ∀ A, conjecture_implies_counterexample H (lift_to_sequence A)) (reduction_map_nonvanishing_coefficient : number_field_data) (e : main_dichotomy_analytic_box_measure_dynamics) (jet_galois_equivariance_local : derivative_integral_vanishing) (base_case_implies_step : no_vanishing_on_zero_set) (intermediate_field_finite_automorphism_implication_intermediate_field_nullstellensatz : no_special_filter) (u : jet_uniqueness_up_to_twist H) (amf_construction : main_implication_galois_valuation_descent H)
    (algebraic_element_in_some_Kn : A.height_realization_exists) (hh : A.theta_submodule) (embed_real_vector : A.dense_image_property) (t : A.final_contradiction) : main_conjecture_polynomial_automorphism_dynamics ∧ schanuel_main :=
  t algebraic_element_in_some_Kn hh (amf_construction (fun A => from_avg H _ lattice_span pattern_combine_with_sequence iterated_power_tower_bounded_height_finiteness g (hensel_derivative_val_one_factorization (coeff_map_sum A) reduction_map_nonvanishing_coefficient e jet_galois_equivariance_local base_case_implies_step intermediate_field_finite_automorphism_implication_intermediate_field_nullstellensatz) (iterated_ackermann_bound_galois_descent_iterated_bounds A) (h_bound_le_threshold A)) pattern_combine_with_sequence u) embed_real_vector

end analytic_box_measure_dynamics.W
