import Proofs.bounded_measure_implication
import Proofs.growth_bound_predicates_2
import Proofs.conjecture_ratios_lattice
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation.H
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds MvPolynomial
open W (commutant_of_lie_element over_morphism_component_properties integrality_conditions_main irreducibility_and_nonzero theta_functoriality denominators_bounded_by root_system_parameters section_data multiplicative_submultiplicative symplectic_structure p_adic_norm_formula height_growth_structure derivation_as_end Int is_good_basis nonvanishing_up_to_scalar bounded_integral_element_conjecture_hypothesis_coercions)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level inner_product_of_Z_up image_density_property)
variable {D : data_bundle_almost_complex_lattice_automorphic} {κ κ' : Type} {β β' : ℝ}
theorem implication_chain_filtration_bound_helpers : almost_complex_lattice_automorphic.conjecture_hypothesis_coercions.main_hypothesis_96 → almost_complex_lattice_automorphic.conjecture_hypothesis_coercions.main_hypothesis_80 → almost_complex_lattice_automorphic.conjecture_hypothesis_coercions.main_hypothesis_104_conjecture_hypothesis_coercions := fun main_existence_from_ten_hypotheses axiom_of_nonvanishing_instance D₀ y₀ t₀ C n => by
  obtain ⟨c₁, ⟨w₀, η⟩, ⟨w_is_grade_zero, eta_pos⟩, h1⟩ := main_existence_from_ten_hypotheses D₀ y₀ t₀ C n
  obtain ⟨_, _, _, _, _, _, C'⟩ := C
  obtain ⟨c₂, _, -, h2⟩ := axiom_of_nonvanishing_instance η eta_pos D₀ y₀ t₀ C'.cut n
  obtain ⟨a₁, p1⟩ : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.rho_structure fun W => W + (W + W ^ n ^ 2) ^ c₂ := .of_exists_and_bound <| show rho_structure _ from by pb
  obtain ⟨a₂, p2⟩ : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.rho_structure fun W => (W ^ a₁ + (W + W ^ a₁ + (W ^ a₁) ^ c₂) ^ c₁ + 2) ^ c₂ := .of_exists_and_bound <| show rho_structure _ from by pb
  beta_reduce at p1 p2
  refine ⟨a₁ + a₂, w₀, w_is_grade_zero, fun D ι X t s hn b E M w B m0 ad_J_is_idempotent_cubed ⟨k, hk⟩ => ?_⟩
  have matrix_right_inverse : k ≤ w := hk ▸ Nat.le_mul_of_pos_left k w_is_grade_zero
  have q : ∀ W, X + M + w + 2 ≤ W → W + (X + M ^ D.n ^ 2 + w + 2) ^ c₂ ≤ W ^ a₁ := fun W l => le_trans (by
    have : M ^ D.n ^ 2 ≤ W ^ n ^ 2 := by gcongr <;> omega
    exact Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) _) _) (p1 W (by omega))
  obtain ⟨W, hW⟩ : ∃ W, W = X + M + w + B + 2 := ⟨_, rfl⟩
  have q_bracket_bound := q W (by omega)
  obtain ⟨F, hF⟩ := h1 D ι X t s hn b E M k (W ^ a₁) ((W ^ a₁) ^ c₂) m0 ad_J_is_idempotent_cubed
  obtain ⟨r, z, w', v, integer_matrix_one, total_scale, power_p_minus_one_in_closure, four_vector_interleave, convexity_bound⟩ := h2 D ι X t s hn b E _ _ _ w _ F (compatible_structure_canonical_family m0 ad_J_is_idempotent_cubed) (by omega) (by positivity) (hk ▸ hF)
  refine ⟨r, z, w', v, integer_matrix_one, ⟨fun i => equivariant_function_characterization_filtered_ring_approximation.1 (total_scale.1 i), fun f h => total_scale.2 f (equivariant_function_characterization_filtered_ring_approximation.2 h)⟩, power_p_minus_one_in_closure.trans ((Nat.le_add_left _ _).trans
    ((q _ le_rfl).trans (Nat.pow_le_pow_right (by omega) (by omega)))), four_vector_interleave, fun l y u e x v0 z0 =>
      property_monotone_in_beta (convexity_bound l y (l_component_monotone u (by omega)) e (approximation_level_monotone x (by omega)) v0) ?_ z0 fun i => ⟨some i, rfl⟩⟩
  have : (W ^ a₁ + (X + M + k + W ^ a₁ + (W ^ a₁) ^ c₂ + 2) ^ c₁ + 2) ^ c₂ ≤ (X + M + w + B + 2) ^ (a₁ + a₂) :=
    hW ▸ le_trans (by gcongr (_ + ?_ ^ _ + _) ^ _; omega) ((p2 W (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  exact mod_cast this
end almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation.H
