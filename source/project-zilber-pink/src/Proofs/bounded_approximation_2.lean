import Proofs.approximation_data_valuation

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix MvPolynomial Filter Topology
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open W (irreducibility_and_nonzero theta_functoriality derivation_as_end integrality_conditions_main over_morphism_component_properties)
open matrix_determinant_diophantine_approximation (poly_degree_bound_structure filtration_pair Span)
open galois_descent_framework (compatible_data matrix_inverse_data cartan_matrix_condition degree_bound_transfer idempotent_projection full_point rational_hat_eval analytic_at_point_galois_descent_framework)
variable (F : ℕ → ℕ)

def auxiliary_structure_for_height_bound (D : data_bundle_almost_complex_lattice_automorphic) (b : ℕ) : Prop := ∃ g ≤ b, ∃ m ≤ b, ∃ c : automorphic_forms_lie_algebra.group_action_separation_structure D.L D.y₀ g m,
  (∀ i, neighborhood_structure b (c.ρ i)) ∧ (∀ i, neighborhood_structure b (c.z i)) ∧ ∀ i, vanishing_ideal_cone_geometry b (c.t i)
def main_disjunction_or_reduction : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → irreducibility_and_nonzero D → auxiliary_structure_for_height_bound D (F R) ∨
  ∃ D' ι, bounded_integral_element_bounded_integrality D' (F R) ∧ irreducibility_and_nonzero D' ∧ neighborhood_structure (F R) ι ∧ theta_functoriality D D' ι (F R) (F R) ∧ denominable_element F D' (F R)
def bounded_approx_implies_f : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → irreducibility_and_nonzero D → auxiliary_structure_for_height_bound D R → eventually_has_approximation_data F D R

def entrywise_bound_from_embedding : Prop := ∀ D R e, bounded_integral_element_bounded_integrality D R → idempotent_projection D e → ∀ i j, vanishing_ideal_cone_geometry (F R) (e i j)
def local_constancy_from_eigenvalue : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) α u a, ∀ c ∈ D.X, approx_pair_polynomial_approximation_bounds_2 D c α → analytic_at_point_galois_descent_framework D u c → u c ≠ 0 → (∀ᶠ x in 𝓝[D.X] c, u (integrality_conditions_main α x) = a * u x) →
  ∀ᶠ x in 𝓝[D.X] c, u x = u c
def extension_step_statement : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (K : matrix_inverse_data D) M k r (θ : _ → Fin r → ℂ), 0 < M → 3 ∣ M → cartan_matrix_condition M k θ → ∀ x ∈ D.X,
  Function.Injective (fderiv ℂ (fun p i => K.hat k (θ · i) p) (1, K.cd x)) ∧ (∃ O ∈ 𝓝[D.X] x, ∀ a ∈ O, ∀ b ∈ O, valid_params_probabilistic_independence_bounds (θ a) (θ b) → a = b) ∧
  ∀ x' ∈ D.X, ∀ θ' : _ → Fin r → ℂ, (∀ i, analytic_at_point_galois_descent_framework D (θ' · i) x') → valid_params_probabilistic_independence_bounds (θ x) (θ' x') →
    (∀ j (P : MvPolynomial _ ℂ), P.IsHomogeneous j → (∀ y ∈ D.X, eval (θ y) P = 0) → ∀ᶠ y in 𝓝[D.X] x', eval (θ' y) P = 0) →
    ∃ (ψ : _ → vec_2 D.n ℝ) (J : _ → ℂ), ψ x' = x ∧ analytic_at_point_galois_descent_framework D J x' ∧ (∀ i, analytic_at_point_galois_descent_framework D (fun y => K.cd (ψ y) i) x') ∧ ∀ᶠ y in 𝓝[D.X] x', ψ y ∈ D.X ∧ θ' y = J y ^ k • θ (ψ y)
def iterated_f_nine_property : Prop := for_all_lie_algebras F fun D R => ∀ B ≥ R, ∀ M w r (η : _ → Fin r → ℂ) j (κ : Type) [Fintype κ] (f : _ → κ → ℂ), OpSubgroupStructure M B →
  w + r + j + Fintype.card κ ≤ B → good_eta_pair D M w η → Val F D B η → (∀ i, D.symplectic_change_of_basis M (w * j) (f · i)) → data_structure_height_bounds_and_theta_series_approximation D (w * j) f → Val F D B f →
    transcendence_period_bounds D (vanishing_ideal_cone_geometry (F^[9] B)) j η f
def galois_height_theory : Prop := for_all_lie_algebras F fun D R => ∀ B ≥ R, ∀ M w r (η : _ → Fin r → ℂ), OpSubgroupStructure M B → w + r ≤ B → good_eta_pair D M w η → Val F D B η → ∀ γ ∈ D.tag_of 3,
  ∃ A : Matrix (Fin r) (Fin r) ℂ, (∀ i j, vanishing_ideal_cone_geometry (F^[9] B) (A i j)) ∧ ∀ y ∈ D.X, ∀ i, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ w (η · i) y = (A *ᵥ η y) i
def abs_val_le_pow (D : data_bundle_almost_complex_lattice_automorphic) (M w : ℕ) {r : ℕ} (η : vec_2 D.n ℝ → Fin r → ℂ) : Prop := cartan_matrix_condition M w η ∧ ‖η D.y₀‖ = 1
def double_iteration_property : Prop := for_all_lie_algebras F fun D R => compatibility_condition_extension_data_boundedness F D (good_eta_pair D) R → compatibility_condition_extension_data_boundedness (iterate_99 (iterate_99 F)) D (abs_val_le_pow D) R

def morphism_scalar_multiple : Prop := ∀ (H D : data_bundle_almost_complex_lattice_automorphic) (φ : Matrix (Fin D.n) (Fin H.n) ℚ), irreducibility_and_nonzero H → (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) →
  ∃ q : ℚ, φᵀ * transpose_relation D.L ℚ * φ = q • transpose_relation H.L ℚ
def galois_group_compatibility : Prop := ∀ (H D : data_bundle_almost_complex_lattice_automorphic) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) z M R, bounded_integral_element_bounded_integrality H R → bounded_integral_element_bounded_integrality D R → irreducibility_and_nonzero H → OpSubgroupStructure M R → neighborhood_structure R φ → coordinate_integrality ℝ R z →
  (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) → ad D.L ℝ z * map_to_real_x φ = 0 → map_to_real_x φ *ᵥ H.y₀ + z ∈ D.X → ∃ Γ, filtration_pair H Γ (F R) ∧
    ∀ γ ∈ Γ, ∃ γ' ∈ D.tag_of M, int_vec_to_rat γ' * φ = φ * int_vec_to_rat γ ∧ ∀ t, ad D.L ℚ t * φ = 0 → int_vec_to_rat γ' *ᵥ t = t
def nonvanishing_function_existence_approximation_hypotheses_valuation_definitions : Prop := conclusion_holds fun D D' α z M' R => ∃ Γ q k, filtration_pair D Γ (F R) ∧ 0 < q ∧ q + k ≤ F R ∧ ∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ G, D.smooth_decay_condition G ∧
  (∀ y ∈ Ξ, G y ≠ 0) ∧ ∀ w f, D'.symplectic_change_of_basis M' (q * w) f → poly_degree_bound_structure D Γ 1 (k * w) fun y => G y ^ w * f (map_to_real_x α *ᵥ y + z)
def main_conclusion_from_hypotheses_approximation_hypotheses_valuation_definitions : Prop := orthogonal_decomposition_approximation_hypotheses_valuation_definitions F → galois_group_compatibility F → (∀ D R, bounded_integral_element_bounded_integrality D R → compatibility_condition_extension_data_boundedness F D (abs_val_le_pow D) R) → nonvanishing_function_existence_approximation_hypotheses_valuation_definitions (iterate_99 F)
def image_density_property : Prop := for_all_lie_algebras F fun D R => ∀ B ≥ R, ∀ M w r (θ : _ → Fin r → ℂ), OpSubgroupStructure M B → w + r ≤ B → cartan_matrix_condition M w θ → Val F D B θ →
  complex_invariance (F^[9] B) fun p => ∃ y ∈ D.X, valid_params_probabilistic_independence_bounds (θ y) p
def combined_image_density_conclusion : Prop := nonvanishing_function_existence_approximation_hypotheses_valuation_definitions F → image_density_property F → conclusion_holds fun D D' α z M' R => ∀ M w w' r r' (θ : _ → Fin r → ℂ) (θ' : _ → Fin r' → ℂ), good_bound_structure_approximation_hypotheses_valuation_definitions F D R → OpSubgroupStructure M R →
  w + r + w' + r' ≤ R → cartan_matrix_condition M w θ → cartan_matrix_condition M' w' θ' → Val F D R θ → Val F D' R θ' → complex_invariance (iterate_99 F R) (pair_in_scaled_fiber_product D.X θ fun y => θ' (map_to_real_x α *ᵥ y + z))

def unipotent_element_case : Prop := galois_descent_framework.universal_property_at_level_3 fun {D} K k {_} θ => ∀ (σ : ℂ ≃+* ℂ) e α N a r (η : _ → Fin r → ℂ), ∀ c ∈ D.X, approx_pair_polynomial_approximation_bounds_2 D c α → idempotent_projection D e → 0 < N →
  3 ∣ N → cartan_matrix_condition N (k * a) η → σ Complex.I = Complex.I → (∀ i, σ (c i) = c i) → valid_params_probabilistic_independence_bounds (σ ∘ η c) (η c) → sigma_conjugation_pairing σ η →
  transcendence_period_bounds D (fun z => σ z = z) 1 η (deriv_coefficient_vanishing D a θ) → transcendence_period_bounds D (fun z => σ z = z) 1 η (deriv_coefficient_vanishing D a (rational_hat_eval D α k θ)) →
    full_point σ fun d => K.flat_up_to_order d k θ θ ∧ ∃ t : ℂ, t ≠ 0 ∧ K.flat_up_to_order d (k * a) η (t • η)
def auxiliary_bound_property_approximation_hypotheses_valuation_definitions : Prop := for_all_lie_algebras F fun D R => compatibility_condition_extension_data_boundedness F D (abs_val_le_pow D) R → ∀ K Y, theta_function_properties_trace_identities_and_valuation_bounds F Y R → ∀ B ≥ R, ∀ N, OpSubgroupStructure N B → ∀ σ, symplectic_structure (iterate_99 (iterate_99 F) B) σ →
  full_point σ (hypothesis_structure_nonzero_weights (D := D) K Y N)
def transfer_from_height_to_finiteness : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → good_bound_structure_approximation_hypotheses_valuation_definitions F D R ∧ compatibility_condition_extension_data_boundedness F D (abs_val_le_pow D) R
def prop_hypothesis_chain_d : Prop := fast_growing_structure F → main_disjunction_or_reduction F → bounded_approx_implies_f F → unconditional_main_result_approximation_hypotheses_valuation_definitions F → pointwise_valuation_closure F → orthogonal_decomposition_approximation_hypotheses_valuation_definitions F → self_referential_property F →
  (∀ G, fast_growing_structure G → (pointwise_valuation_closure G → lie_algebra_valuation_implication G) ∧ (self_referential_property G → domain_transfer_to G) ∧ direct_sum_construction G ∧ rational_pullback_bounds_axioms G ∧ double_iteration_property G) → transfer_from_height_to_finiteness (iterate_99^[9] F)
def iterated_bound_conclusion : Prop := fast_growing_structure F → galois_descent_framework.nonempty_for_all_domains → galois_descent_framework.structure_nonempty_galois_descent_framework → transfer_from_height_to_finiteness F → orthogonal_decomposition_approximation_hypotheses_valuation_definitions F → galois_group_compatibility F →
  (∀ G, fast_growing_structure G → main_conclusion_from_hypotheses_approximation_hypotheses_valuation_definitions G ∧ image_density_property G ∧ combined_image_density_conclusion G ∧ auxiliary_bound_property_approximation_hypotheses_valuation_definitions G ∧ valuation_agreement_on_range G) → exists_auxiliary_structure (iterate_99^[9] F)

end fast_growing_bounds_algebraic.irreducible_triple_structure
