import Proofs.descent_approximation_lift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework
open Matrix Complex
open W hiding universal_tuple_predicate exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local
open matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out integer_cast_bound_at_level uniformly_expressible_family inner_product_of_Z_up proj_second_component)
open matrix_determinant_diophantine_approximation hiding joint_property_prop subring_sup_etale_patching existence_of_galois_span_family linear_independence_span_bound goal_g transfer_of_structure_between_domains
open scoped Classical

def complex_function_norm_bound_descent_approximation_framework : Prop := ∀ (n : ℕ) (f : ℂ → ℂ) (r η M : ℝ), DifferentiableOn ℂ f (Metric.ball 0 1) → 0 < r → r ≤ 1 →
  (∀ s ∈ Metric.ball (0 : ℂ) 1, ‖f s‖ ≤ M) → (∀ s ∈ Metric.ball (0 : ℂ) r, ‖f s‖ ≤ η) →
    ∀ q : ℂ, ‖q‖ ≤ 1 / 4 → ‖f q‖ ≤ 2 * η / r ^ n + M / 2 ^ n
def bounded_growth_with_lub_condition : Prop := simplified_uniform_bound fun c D X _ t => ∀ B k₀, (X + 2) ^ c ≤ k₀ → ∃ u₀, nondegenerate_shift D (D.tag_of 3) k₀ u₀ ∧ (∀ y ∈ D.X, p_adic_norm_formula D k₀ u₀ y ≤ 1) ∧
  ∀ Γ Y k f (C : ℝ) i l, filtration_pair D Γ Y → morphism_data_spectral_diophantine_framework D B (t i) l → poly_degree_bound_structure D Γ l k f → (∃ C', ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), p_adic_norm_formula D (k₀ + k) (u₀ * f) y ≤ C') ∧
    (0 < k → IsLUB (p_adic_norm_formula D k f '' symplectic_structure D (over_morphism_component_properties l)) C → ∃ y ∈ symplectic_structure D (over_morphism_component_properties l),
      C ≤ Real.exp ((k₀ + k + Real.log (B + Y + 2) + 2) ^ c) * p_adic_norm_formula D (k₀ + k) (u₀ * f) y)
def integral_element_criterion_descent_approximation_framework : Prop := ∀ (e : ℕ) (L : Type) [Field L] (j : MvPolynomial (Fin (e + 1)) ℂ →+* L) (ψ : L) (δ a K : ℕ)
  (I : Submodule ℂ (MvPolynomial (Fin (e + 1)) ℂ)), Function.Injective j → (∃ b : Fin (δ + 1) → MvPolynomial (Fin (e + 1)) ℂ,
    b ≠ 0 ∧ ∑ i, j (b i) * ψ⁻¹ ^ (i : ℕ) = 0) → I ≤ MvPolynomial.homogeneousSubmodule _ ℂ K →
  (K - a + e).choose e < Module.finrank ℂ I → (∀ P ∈ I, j.IsIntegralElem (j P * ψ ^ (δ * a))) → j.IsIntegralElem ψ
def main_existence_statement_lie_adjugation_intertwining : Prop := ∀ D₀ D ι N X, irreducibility_and_nonzero D₀ → irreducibility_and_nonzero D → theta_functoriality D₀ D ι N X → (∀ omega_singleton ∈ commutant_of_lie_element D₀, ∃ ω ∈ commutant_of_lie_element D, ι * omega_singleton = ω * ι) ∧
  ∃ (d : ℕ) (ε : Fin d → sq_matrix D.n ℝ) (P : Fin d → sq_matrix D₀.n ℝ) (π : Fin d → Matrix (Fin D₀.n) (Fin D.n) ℝ), ∑ v, ε v = 1 ∧
    Submodule.span ℝ (Set.range ε) = Submodule.span ℝ (over_morphism_component_properties '' commutant_of_lie_element D) ∧
    Submodule.span ℝ (Set.range P) = Submodule.span ℝ (over_morphism_component_properties '' commutant_of_lie_element D₀) ∧ ∀ v, P v ≠ 0 ∧ ε v * ε v = ε v ∧ P v * P v = P v ∧
      (∀ w, (v ≠ w → ε v * ε w = 0) ∧ (P v ≠ P w → P v * P w = 0)) ∧ π v * map_to_real_x ι = P v ∧ ε v * map_to_real_x ι * π v = ε v ∧ π v * ε v = π v ∧
      (Finset.univ.filter fun w => P w * P v ≠ 0).card * D₀.n = D.n ∧ (ε v * map_to_real_x ι)ᵀ * transpose_relation D.L ℝ * map_to_real_x ι = (P v)ᵀ * transpose_relation D₀.L ℝ
def commuting_element_extension_descent_approximation_framework : Prop := ∀ D₀ D ι N X (t₀ : Fin 2 → sq_matrix D₀.n ℚ), irreducibility_and_nonzero D₀ → irreducibility_and_nonzero D → theta_functoriality D₀ D ι N X →
  (∀ i, ∀ ω ∈ commutant_of_lie_element D₀, ω * t₀ i = t₀ i * ω) → ∃ t, root_system_parameters D ι t₀ t
def involution_and_irreducible_submodule : Prop := simplified_uniform_bound fun c D X y t => growth_param_conditions D ∧ section_data D ((X + 2) ^ c) y ∧ (∀ v ∈ D.pp y, (∀ i, integrality_conditions_main (t i) v = -v) → v = 0) ∧
  ∀ i, D.matroid_isomorphism D (t i) ∧ t i * t i = 1 ∧ integrality_conditions_main (t i) y = y ∧ (∃ P ∈ Submodule.span ℝ (over_morphism_component_properties '' commutant_of_lie_element D), P ≠ 0 ∧ P * P = P ∧
    ∀ W : Submodule ℝ (vec_2 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ transpose_relation D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp y, integrality_conditions_main (t i) v = v →
      ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥) ∧ ∀ B l, morphism_data_spectral_diophantine_framework D B (t i) l → D.matroid_isomorphism D l ∧ l * l = 1 ∧ denominators_bounded_by ((X + B + 2) ^ c) l
def unit_action_preservation : Prop := uniform_property_wrapper fun c D X => ∀ B α y T, D.matroid_isomorphism D α → denominators_bounded_by B α → uniformly_expressible_family D (over_morphism_component_properties α) ∧ D.matroid_isomorphism D α⁻¹ ∧ denominators_bounded_by ((X + B + 2) ^ c) α⁻¹ ∧
  (section_data D T y → section_data D ((X + B + T + 2) ^ c) (integrality_conditions_main α y)) ∧ (multiplicative_submultiplicative D T y → multiplicative_submultiplicative D ((X + B + T + 2) ^ c) (integrality_conditions_main α y)) ∧
    (B = 1 → denominators_bounded_by 1 α⁻¹ → (section_data D T y → section_data D T (integrality_conditions_main α y)) ∧ (multiplicative_submultiplicative D T y → multiplicative_submultiplicative D T (integrality_conditions_main α y)))
def commuting_set_cardinality_bound : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) Γ Y w (κ : Type) [Fintype κ] (z : vec_2 D.n ℝ → κ → ℂ), irreducibility_and_nonzero D → filtration_pair D Γ Y → 0 < w →
  (∀ i, poly_degree_bound_structure D Γ 1 w (z · i)) → (∀ k f, D.symplectic_change_of_basis 3 (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) →
    (∃ I : Fin (derivation_as_end D + 1) → κ, is_good_basis D.X fun y => z y ∘ I) ∧ ∀ Γ' Y' k f, filtration_pair D Γ' Y' → poly_degree_bound_structure D Γ' 1 (w * k) f → Int D.X Set.univ k f z
def matrix_interpolation_property_descent_approximation_framework : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M w r (z : vec_2 D.n ℝ → Fin r → ℂ), 0 < M → 3 ∣ M → 0 < w → (∀ i, D.symplectic_change_of_basis M w (z · i)) →
  (∀ k f, D.symplectic_change_of_basis M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) → ∃ A : Matrix (Fin (derivation_as_end D + 1)) (Fin r) ℂ,
    is_good_basis D.X (fun x => A *ᵥ z x) ∧ ∀ Γ Y k f, filtration_pair D Γ Y → poly_degree_bound_structure D Γ 1 (w * k) f → Int D.X Set.univ k f fun x => A *ᵥ z x

end almost_complex_lattice_automorphic.descent_approximation_framework
