import Proofs.descent_approximation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework
open Matrix Complex
open W hiding universal_tuple_predicate exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local
open matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out integer_cast_bound_at_level uniformly_expressible_family inner_product_of_Z_up proj_second_component)
open matrix_determinant_diophantine_approximation hiding joint_property_prop subring_sup_etale_patching existence_of_galois_span_family linear_independence_span_bound goal_g transfer_of_structure_between_domains
open matrix_quadratic_form_bounds (triplet_structure matrix_over)

section
variable {D : data_bundle_almost_complex_lattice_automorphic} {m : ℕ} (ρ : Fin D.n → sq_matrix m ℚ) (ψ a : sq_matrix m ℚ) (z : sq_matrix m ℝ)
def linear_map_from_basis (x : vec_2 D.n ℝ) : sq_matrix m ℝ := ∑ k, x k • over_morphism_component_properties (ρ k)
def Lift (h : sq_matrix D.n ℝ) (A : sq_matrix m ℝ) : Prop := Aᵀ * over_morphism_component_properties ψ * A = over_morphism_component_properties ψ ∧ A * over_morphism_component_properties a = over_morphism_component_properties a * A ∧ ∀ x, A * linear_map_from_basis ρ x = linear_map_from_basis ρ (h *ᵥ x) * A
structure lie_algebra_data (y : vec_2 D.n ℝ) (t : Fin 2 → sq_matrix D.n ℚ) (e : Fin 2 → sq_matrix m ℚ) (X : ℕ) (q : ℚ) : Prop where
  cut : irreducibility_and_nonzero D ∧ y ∈ D.X ∧ |(transpose_relation D.L ℤ).det| ≤ X ∧ ∀ i, integrality_conditions_main (t i) y = y
  pair : Pair D m ρ ψ a z t e ∧ a ≠ 0 ∧ transcendence_setup_transcendence_approximation_main ρ ψ z y
  eventually_bounded_equiv : ∀ c : sq_matrix m ℚ, c * a = a * c → (∀ i, c * ρ i = ρ i * c) → c ∈ Algebra.adjoin ℚ {a}
  exists_commute : ∀ i (c : sq_matrix m ℚ), c * a = a * c → (∀ x, t i *ᵥ x = x → c * ∑ k, x k • ρ k = (∑ k, x k • ρ k) * c) → c * e i = e i * c
  den : (∀ k, denominators_bounded_by X (ρ k)) ∧ denominators_bounded_by X ψ ∧ denominators_bounded_by X ψ⁻¹ ∧ denominators_bounded_by 1 a ∧ -(a * a).trace ≤ X ∧ ∀ i, denominators_bounded_by X (t i) ∧ denominators_bounded_by X (e i)
  main_result_step_one : 0 < q ∧ (∀ i, ∀ v ∈ D.pp y, integrality_conditions_main (t i) v = v → (linear_map_from_basis ρ v ^ 2 * over_morphism_component_properties (e i)).trace = q * evaluation_norm_bound D y v) ∧
    ∀ v, |(linear_map_from_basis ρ v ^ 2).trace| ≤ X * evaluation_norm_bound D y v
def germ_data_structure {D₀ : data_bundle_almost_complex_lattice_automorphic} {m₀ : ℕ} (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (ρ₀ : Fin D₀.n → sq_matrix m₀ ℚ) (h_iso_2 a₀ : sq_matrix m₀ ℚ) (z₀ : sq_matrix m₀ ℝ)
    (e₀ : Fin 2 → sq_matrix m₀ ℚ) (e : Fin 2 → sq_matrix m ℚ) (X : ℕ) : Prop := ∃ (κ : Algebra.adjoin ℚ (insert a₀ (Set.range ρ₀)) →ₐ[ℚ] sq_matrix m ℚ),
  (∀ b, κ b * a = a * κ b ∧ (denominators_bounded_by 1 b.1 → denominators_bounded_by X (κ b)) ∧ (∀ k, b.1 = ρ₀ k → κ b = ∑ i, ι i k • ρ i) ∧ (∀ i, b.1 = e₀ i → κ b = e i) ∧
    (∀ b', b.1ᵀ * h_iso_2 = h_iso_2 * b'.1 → (κ b)ᵀ * ψ = ψ * κ b') ∧ (b.1 = a₀ → κ b ∈ Algebra.adjoin ℚ {a} ∧
      ∀ P : Polynomial ℝ, z₀ = Polynomial.aeval (over_morphism_component_properties a₀) P → z = Polynomial.aeval (over_morphism_component_properties (κ b)) P)) ∧ m * D₀.n = m₀ * D.n
def structure_morphism_data (h : sq_matrix D.n ℝ) (e e' : sq_matrix m ℚ) : Prop := ∃ A, Lift ρ ψ a h A ∧ over_morphism_component_properties e' * A = A * over_morphism_component_properties e
def shifted_vector_descent_approximation_framework (y : vec_2 D.n ℝ) : sq_matrix m ℝ := (2 : ℝ) • linear_map_from_basis ρ y + z
def galois_descent_condition_descent_approximation_framework {k : ℕ} (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : sq_matrix m ℚ) (d : ℕ) : Prop := ∀ (N : ℕ) (g : sq_matrix m ℤ), 0 < N → 3 ∣ N →
  congruent_mod_n (d * N) g 1 → (frobenius_lift_framework.map_int_to_rat g)ᵀ * ψ * frobenius_lift_framework.map_int_to_rat g = ψ → frobenius_lift_framework.map_int_to_rat g * (1 - e) = 1 - e →
  (∀ c, map_ofReal_formula c ∈ commutes_with_all_tovs ρ a φ → e * c * e * frobenius_lift_framework.map_int_to_rat g = frobenius_lift_framework.map_int_to_rat g * (e * c * e)) → ∃ (G : sq_matrix m ℤ) (γ : gl_int D.n), congruent_mod_n N G 1 ∧ congruent_mod_n N γ.1 1 ∧
    Lift ρ ψ a (over_morphism_component_properties (map_int_to_rat γ)) (over_morphism_component_properties (frobenius_lift_framework.map_int_to_rat G)) ∧ frobenius_lift_framework.map_int_to_rat G * e = frobenius_lift_framework.map_int_to_rat g * e ∧ (∀ c ∈ commutes_with_all_tovs ρ a φ, c * map_ofReal_formula (frobenius_lift_framework.map_int_to_rat G) = map_ofReal_formula (frobenius_lift_framework.map_int_to_rat G) * c) ∧
      ∃ γ', map_int_to_rat γ * φ = φ * γ'
end
def uniform_in_R (P : ℕ → ∀ (D : data_bundle_almost_complex_lattice_automorphic) {m : ℕ}, (Fin D.n → sq_matrix m ℚ) → sq_matrix m ℚ → sq_matrix m ℚ → sq_matrix m ℝ → vec_2 D.n ℝ → (Fin 2 → sq_matrix D.n ℚ) →
    (Fin 2 → sq_matrix m ℚ) → ℕ → ℚ → Prop) : Prop := ∀ n m, ∃ c : ℕ, ∀ (D : data_bundle_almost_complex_lattice_automorphic) ρ ψ a z y t e X q, D.n ≤ n →
  lie_algebra_data (m := m) ρ ψ a z y t e X q → P c D ρ ψ a z y t e X q

def existence_of_bounded_extension : Prop := ∀ D₀ m₀ ρ₀ h_iso_2 a₀ z₀ y₀ t₀ e₀, quaternion_structure (D := D₀) (m := m₀) ρ₀ h_iso_2 a₀ y₀ z₀ t₀ e₀ → transcendence_setup_transcendence_approximation_main ρ₀ h_iso_2 z₀ y₀ → ∀ n, ∃ (c : ℕ) (q : ℚ),
  ∀ D ι X t, irreducibility_and_nonzero D → D.n ≤ n → theta_functoriality D₀ D ι X X → root_system_parameters D ι t₀ t → ∃ m ρ ψ a z e, lie_algebra_data (m := m) ρ ψ a z (integrality_conditions_main ι y₀) t e ((X + 2) ^ c) q ∧
    germ_data_structure ρ ψ a z ι ρ₀ h_iso_2 a₀ z₀ e₀ e ((X + 2) ^ c)
def strong_lift_property : Prop := uniform_in_R fun c D m ρ ψ a z _ t e X _ => (∀ h ∈ height_growth_structure D, ∃ A, Lift ρ ψ a h A) ∧ (∀ y ∈ D.X, transcendence_setup_transcendence_approximation_main ρ ψ z y) ∧
  (∀ B α i, admissible_automorphism D B α → ∃ e', structure_morphism_data ρ ψ a (over_morphism_component_properties α) (e i) e' ∧ denominators_bounded_by ((X + B + 2) ^ c) e' ∧ ∀ γ ∈ D.tag_of 3,
    map_int_to_rat γ * α * t i * α⁻¹ = α * t i * α⁻¹ * map_int_to_rat γ → structure_morphism_data ρ ψ a (over_morphism_component_properties (map_int_to_rat γ * α)) (e i) e') ∧
  ∀ γ ∈ D.tag_of 3, ∃ A : sq_matrix m ℤ, A.det ≠ 0 ∧ (ψ⁻¹ * (frobenius_lift_framework.map_int_to_rat A)ᵀ * ψ * frobenius_lift_framework.map_int_to_rat A).trace ≤ (X + 2) ^ c ∧ frobenius_lift_framework.map_int_to_rat A * a = a * frobenius_lift_framework.map_int_to_rat A ∧
    ∀ x, over_morphism_component_properties (frobenius_lift_framework.map_int_to_rat A) * linear_map_from_basis ρ x = linear_map_from_basis ρ (multiplicative_action_instance γ x) * over_morphism_component_properties (frobenius_lift_framework.map_int_to_rat A)
def main_implication_chain_descent_approximation_framework_3 : Prop := gl_n_over_l → ackermann_growth_bounds_3 → spectral_and_orbit_bound → bounded_rational_solution_existence_bounded_complex_field_properties → h_evaluation_property → joint_property_prop → strong_lift_property
def rank_bound_under_embedding : Prop := ∀ D₀ m₀ ρ₀ h_iso_2 a₀ z₀ y₀ t₀ e₀, quaternion_structure (D := D₀) (m := m₀) ρ₀ h_iso_2 a₀ y₀ z₀ t₀ e₀ → ∃ η > 0, ∀ D ι X t m ρ ψ a z e q,
  theta_functoriality D₀ D ι X X → root_system_parameters D ι t₀ t → lie_algebra_data (m := m) ρ ψ a z (integrality_conditions_main ι y₀) t e X q → germ_data_structure ρ ψ a z ι ρ₀ h_iso_2 a₀ z₀ e₀ e X →
  ∀ B T (α l : Fin 2 → _) (e' : Fin 2 → _) x, (∀ i, admissible_automorphism D B (α i) ∧ l i * α i = α i * t i ∧ structure_morphism_data ρ ψ a (over_morphism_component_properties (α i)) (e i) (e' i)) →
    contraction_condition_matrix_determinant_diophantine_approximation D (integrality_conditions_main ι y₀) t η T l x → (e' 0).rank ≤ (e' 1 * e' 0).rank + (minpoly ℚ a).natDegree
def second_implication_chain_descent_approximation_framework : Prop := gl_n_over_l → isomorphism_existence → strong_lift_property → rank_bound_under_embedding
def weight_decomposition_data {m : ℕ} (a : sq_matrix m ℚ) (u : Fin 2 → sq_matrix m ℝ) (j : sq_matrix m ℝ) (e : Fin 2 → sq_matrix m ℚ) : Prop :=
  (u 0 = u 1 ∧ ∀ b ∈ Algebra.adjoin ℚ {a}, (over_morphism_component_properties (b * (e 0 - e 1)) * j).trace = 0) ∨ (e 1 * e 0).rank < (e 0).rank ∧
    ∀ i v, over_morphism_component_properties (e i) *ᵥ v = v → over_morphism_component_properties (e (i + 1)) *ᵥ v = 0 → j *ᵥ v = u (i + 1) *ᵥ v
def main_lie_classification_prop : Prop := uniform_in_R fun _ D m ρ ψ a z y t e _ _ => (∀ v ∈ D.pp y, (∀ i, integrality_conditions_main (t i) v = -v) → v = 0) → ∃ u : Fin 2 → sq_matrix m ℝ,
  (∀ i, u i ∈ Algebra.adjoin ℝ {over_morphism_component_properties a} ∧ u i ^ 2 = -1) ∧ ∀ (h : Fin 2 → _) (e' : Fin 2 → _) x, (∀ i, h i ∈ height_growth_structure D ∧ h i *ᵥ y = x ∧
    structure_morphism_data ρ ψ a (h i) (e i) (e' i)) → (e' 0).rank ≤ (e' 1 * e' 0).rank + (minpoly ℚ a).natDegree → weight_decomposition_data a u (shifted_vector_descent_approximation_framework ρ z x) e'
def lie_classification_hypothesis_bundle_a : Prop := gl_n_over_l → strong_lift_property → main_lie_classification_prop
def bounded_height_decomposition_descent_approximation_framework : Prop := ∀ m, ∃ c : ℕ, ∀ (ψ a : sq_matrix m ℚ) (X : ℕ) (u : Fin 2 → sq_matrix m ℝ), ψᵀ = -ψ → ψ.det ≠ 0 → aᵀ * ψ + ψ * a = 0 →
  Irreducible (minpoly ℚ a) → denominators_bounded_by X ψ → denominators_bounded_by X ψ⁻¹ → denominators_bounded_by 1 a → -(a * a).trace ≤ X →
  (∀ i, u i ∈ Algebra.adjoin ℝ {over_morphism_component_properties a} ∧ u i ^ 2 = -1) → (∃ Q : sq_matrix m ℝ, Q.PosDef ∧ (over_morphism_component_properties a)ᵀ * Q = -(Q * over_morphism_component_properties a)) →
  ∃ g ≤ m, ∃ (τ : Fin 2 → triplet_structure g) (Z : Fin 2 → Set (matrix_over g ℤ)), (∀ i, τ i ∈ matrix_quadratic_form_bounds.symm_implies g ∧
    matrix_quadratic_form_bounds.cast_to_complex (τ i) ∈ Submodule.span ℝ (matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds '' Z i) ∧ ∀ A ∈ Z i, transformed_trace_formula A ≤ (X + 2) ^ c ∧ matrix_quadratic_form_bounds.anti_commutes_with_J A ∧ ∀ A' ∈ Z i, A * A' = A' * A) ∧
    ∀ (Q j : sq_matrix m ℝ) (e : Fin 2 → sq_matrix m ℚ) (B : ℕ), Q.PosDef → j * over_morphism_component_properties a = over_morphism_component_properties a * j → jᵀ * over_morphism_component_properties ψ + over_morphism_component_properties ψ * j = 0 →
      (∀ i, e i * e i = e i ∧ (e i)ᵀ * ψ = ψ * e i ∧ a * e i = e i * a ∧ denominators_bounded_by B (e i) ∧ j * over_morphism_component_properties (e i) = over_morphism_component_properties (e i) * j ∧
        j ^ 2 * over_morphism_component_properties (e i) = -over_morphism_component_properties (e i) ∧ Q * over_morphism_component_properties (e i) = over_morphism_component_properties ψ * j * over_morphism_component_properties (e i)) → (e 0).rank = (e 1).rank →
      (e 0).rank ≤ (e 1 * e 0).rank + (minpoly ℚ a).natDegree → weight_decomposition_data a u j e →
      ∃ φ φ' : Matrix (Fin m ⊕ matrix_quadratic_form_bounds.fin_g_coproduct g) (Fin m ⊕ matrix_quadratic_form_bounds.fin_g_coproduct g) ℚ, data_structure_height_bounds_and_theta_series_approximation ((X + B + 2) ^ c) φ ∧ φ' * φ = fromBlocks (e 0) 0 0 1 ∧
        φ = fromBlocks (e 1) 0 0 1 * φ * fromBlocks (e 0) 0 0 1 ∧ φ.map Rat.cast * fromBlocks j 0 0 (matrix_quadratic_form_bounds.cast_to_complex (τ 0)) =
          fromBlocks j 0 0 (matrix_quadratic_form_bounds.cast_to_complex (τ 1)) * φ.map Rat.cast ∧ ((fromBlocks ψ 0 0 (-J (Fin g) ℚ))⁻¹ * φᵀ *
            fromBlocks ψ 0 0 (-J (Fin g) ℚ) * φ).trace ≤ (X + B + 2) ^ c
def algebra_extension_step : Prop := ∀ D₀ m₀ ρ₀ h_iso_2 a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁, quaternion_structure (D := D₀) (m := m₀) ρ₀ h_iso_2 a₀ y₀ z₀ t₀ e₀ →
  algebra_homomorphism_data D₀ (t₀ i) H₀ φ₀ c₀ → involutive_structure H₀ y' s₀ → algebra_homomorphism_data H₀ (s₀ j) H₁ φ₁ c₁ → e₁ * e₀ i = e₁ → (∀ b ∈ commutes_with_all_tovs ρ₀ a₀ φ₀, b * map_ofReal_formula e₁ = map_ofReal_formula e₁ * b) →
  good_action_structure ρ₀ h_iso_2 a₀ (integrality_conditions_main φ₀ y' + c₀) (φ₀ * φ₁) e₁ → ∀ n, ∃ c : ℕ, ∀ D ι X t m ρ ψ a z e q α l e' H φ ι' s l' H' φ' z', D.n ≤ n →
    theta_functoriality D₀ D ι X X → root_system_parameters D ι t₀ t → lie_algebra_data (m := m) ρ ψ a z (integrality_conditions_main ι y₀) t e X q → germ_data_structure ρ ψ a z ι ρ₀ h_iso_2 a₀ z₀ e₀ e X → admissible_automorphism D X α →
    l * α = α * t i → structure_morphism_data ρ ψ a (over_morphism_component_properties α) (e i) e' → algebra_homomorphism_data D l H φ (integrality_conditions_main (α * ι) c₀) → denominators_bounded_by 1 φ → φ * ι' = α * ι * φ₀ → theta_functoriality H₀ H ι' X X →
    root_system_parameters H ι' s₀ s → morphism_data_spectral_diophantine_framework H X (s j) l' → algebra_homomorphism_data H l' H' φ' z' → ∃ e'' d, 0 < d ∧ d ≤ (X + 2) ^ c ∧ denominators_bounded_by d e'' ∧ e'' * e' = e'' ∧
      e'' * e'' = e'' ∧ e''ᵀ * ψ = ψ * e'' ∧ map_ofReal_formula e'' ∈ commutes_with_all_tovs ρ a (φ * φ') ∧ (∀ x, complex_matrix_linear_combination ρ (map_ofReal_formula (φ * φ') *ᵥ x) * map_ofReal_formula e'' = 0 → x = 0) ∧
      galois_descent_condition_descent_approximation_framework ρ ψ a (φ * φ') e'' d ∧ ∀ x ∈ symplectic_structure H (over_morphism_component_properties l'), ∀ b ∈ commutes_with_all_tovs ρ a (φ * φ'), map_ofReal_formula e'' * b * map_ofReal_formula e'' * complex_matrix_linear_combination ρ (unit_conjugate (integrality_conditions_main φ x + integrality_conditions_main (α * ι) c₀)) =
        complex_matrix_linear_combination ρ (unit_conjugate (integrality_conditions_main φ x + integrality_conditions_main (α * ι) c₀)) * (map_ofReal_formula e'' * b * map_ofReal_formula e'')
def lie_classification_hypothesis_bundle_b : Prop := bounded_rational_solution_existence_bounded_complex_field_properties → field_adjoin_span_bound_property → strong_lift_property → algebra_extension_step
def main_hypothesis_bundle_2 : Prop := gl_n_over_l → ackermann_growth_bounds_3 → spectral_and_orbit_bound → bounded_rational_solution_existence_bounded_complex_field_properties → h_evaluation_property → joint_property_prop → monic_polynomial_separation → antitone_cone_extension → existence_of_bounded_extension → strong_lift_property → rank_bound_under_embedding → main_lie_classification_prop → bounded_height_decomposition_descent_approximation_framework → lattice_reduction_property_descent_approximation_framework → algebra_extension_step → main_existence_statement_descent_approximation_framework

end almost_complex_lattice_automorphic.descent_approximation_framework
