import Proofs.level3_conjugation_embedding
import Proofs.growth_bound_predicates_2
import Proofs.descent_approx_framework
import Proofs.orthogonality_approximation
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds MvPolynomial
open W (commutant_of_lie_element over_morphism_component_properties integrality_conditions_main irreducibility_and_nonzero theta_functoriality denominators_bounded_by root_system_parameters section_data multiplicative_submultiplicative symplectic_structure p_adic_norm_formula height_growth_structure derivation_as_end Int is_good_basis nonvanishing_up_to_scalar bounded_integral_element_conjecture_hypothesis_coercions)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level inner_product_of_Z_up image_density_property)
variable {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)} {γ : gl_int D.n} {l t : sq_matrix D.n ℚ} {y : vec_2 D.n ℝ} {B k Y : ℕ} {f g : vec_2 D.n ℝ → ℂ}
def opaque_definition : Prop := iterative_approximation_simplified (term_lkhxgh := (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 40)) (Sₜ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bound_predicate.top) fun c D X _ t => ∀ Γ Y B, filtration_pair D Γ Y → ∃ s : Finset (sq_matrix D.n ℚ), s.card ≤ (X + Y + B + 2) ^ c ∧
  ∀ i l, morphism_data_spectral_diophantine_framework D B (t i) l → (symplectic_structure D (over_morphism_component_properties l)).Nonempty ∧ (∃ γ ∈ Γ, map_int_to_rat γ * l * map_int_to_rat γ⁻¹ ∈ s) ∧ ∀ γ ∈ Γ, morphism_data_spectral_diophantine_framework D B (t i) (map_int_to_rat γ * l * map_int_to_rat γ⁻¹)
theorem opaque_definition.exists_witness_bounded_search_witness : opaque_definition  → spectral_data_statement  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters.search_elimination fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance opaque_definition.coe : Coe (opaque_definition ) (spectral_data_statement ) := ⟨opaque_definition.exists_witness_bounded_search_witness⟩
theorem construct_opaque_definition_element (gp : gl_n_over_l) (property_downward : joint_property_prop) (finsupp_of_tuple : hypothesis_finite_set_eigenvalue_approximation) (decomposition_implies_height_bound : hypothesis_c_matrix_determinant_diophantine_approximation) (involution_irreducible_submodule_result : def_descent_approximation_framework_2) : opaque_definition := fun D₀ y₀ t₀ C n => by
  classical
  obtain ⟨c₁, _, -, h1⟩ := involution_irreducible_submodule_result D₀ y₀ t₀ C n
  obtain ⟨⟨c₂, h2⟩, c₃, h3⟩ := decomposition_implies_height_bound n, finsupp_of_tuple n
  obtain ⟨c, hc⟩ : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.rho_structure fun W => (W + (W ^ c₁ + (W + W ^ c₁) ^ c₂)) ^ c₃ := .of_exists_and_bound <| show rho_structure _ from by pb
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y B L => ?_⟩
  obtain ⟨S, s1, s2⟩ := h3 D X hn s b.2.2.2.2.1 Γ Y ((X + B + 2) ^ c₁ + (X + (X + B + 2) ^ c₁ + 2) ^ c₂) L
  have p : (X + B + 2) ^ c₁ ≤ (X + Y + B + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) _
  have p' := Nat.pow_le_pow_left (show X + (X + B + 2) ^ c₁ + 2 ≤ X + Y + B + 2 + (X + Y + B + 2) ^ c₁ by omega) c₂
  refine ⟨S.image (·.1), Finset.card_image_le.trans (s1.trans ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))),
    fun i l m => ?_⟩
  obtain ⟨-, coefficient_true_branch, -, k⟩ := h1 D ι X t s hn b E
  obtain ⟨-, -, matrix_right_inverse, -, k⟩ := k i
  obtain ⟨i_two_ge_one, -, inv_gamma_mul_eq_one⟩ := k B l m
  have x : ∃ x, x ∈ symplectic_structure D (over_morphism_component_properties l) := m.elim fun α a => ⟨integrality_conditions_main α (integrality_conditions_main ι y₀), a.1.1.2.2.2 _ coefficient_true_branch.1, by
    change integrality_conditions_main _ _ = _
    rw [← matrix_product_composition_filtered_ring_approximation l, a.2, matrix_product_composition_filtered_ring_approximation, matrix_right_inverse]⟩
  obtain ⟨y₁, one_le_y_x, y2, -⟩ := h2 D X hn s b.2.2.2.2.1 _ l _ i_two_ge_one inv_gamma_mul_eq_one x.choose_spec
  obtain ⟨γ, g, q, q_bracket_bound, pm_identity, -⟩ := s2 l y₁ i_two_ge_one (denominator_bound_monotone inv_gamma_mul_eq_one (by omega)) one_le_y_x.2 (monotone_T_centralizer_extension_2 y2 (by omega))
  exact ⟨x, ⟨γ, g, Finset.mem_image.2 ⟨q, q_bracket_bound, by rw [← pm_identity, mul_assoc, (inverse_property γ).1, mul_one]⟩⟩,
    fun γ g => level3_conjugation_preserves gp property_downward s (L.1 g) m⟩
variable (D Γ)
variable {D Γ}
end almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation
