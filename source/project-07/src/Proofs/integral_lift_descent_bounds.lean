module
public import Proofs.valuation_approximation_heights

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data

def ultrafilter_limit_field_axioms : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K],
  (∀ O : upper_range_set F K, ∃ φ : O.1 →+* F, (∀ f : O.1, φ f = valuation_apply_x O f) ∧ (∀ c : F, valuation_apply_x O (algebraMap F K c) = c) ∧
    ∀ f, valuation_apply_x O f ≠ 0 → f⁻¹ ∈ O.1) ∧
  ∀ t : K, Transcendental F t → FiniteDimensional F⟮t⟯ K → ∀ c : F,
    {O : upper_range_set F K | valuation_apply_x O t = c}.encard ≤ (2 * finrank F⟮t⟯ K : ℕ)

def descent_with_bounded_fiber (G : ℕ → ℕ) : Prop := ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [NumberField F]
  [Algebra F₀ F] [Field K] [Algebra F K] (P : F₀[X][X]) (t y : K) (g : ℕ), transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → bounded_bivariate_polynomial P g →
    entropy_axioms_full (P.map (mapRingHom (algebraMap F₀ F))) t y →
      ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra F₀ K₀) (t₀ y₀ : K₀) (B : Set (upper_range_set F K)), transcendental_extension_with_trivial_residues_heights_valuations_kahler F₀ K₀ ∧
        entropy_axioms_full P t₀ y₀ ∧ kaehler_differential_rank F₀ K₀ = kaehler_differential_rank F K ∧ B.encard ≤ G g ∧
        (∀ (P' : F₀[X][X]) (t' y' : K₀), entropy_axioms_full P' t' y' →
          ∃ t'' y'' : K, entropy_axioms_full (P'.map (mapRingHom (algebraMap F₀ F))) t'' y'') ∧
        ∀ O ∉ B, ∀ a b : F₀, algebraMap F₀ F a = valuation_apply_x O t → algebraMap F₀ F b = valuation_apply_x O y →
          ∃ h_valuation_subring : upper_range_set F₀ K₀, valuation_apply_x h_valuation_subring t₀ = a ∧ valuation_apply_x h_valuation_subring y₀ = b

def primitive_poly_zero_set_bound (G : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (P : k[X][X])
  (t y : K) (n : ℕ), transcendental_extension_with_trivial_residues_heights_valuations_kahler k K → entropy_axioms_full P t y → bounded_bivariate_polynomial P n →
    (P.IsPrimitive → {p : k × k | P.evalEval p.1 p.2 = 0}.encard ≤ (upper_range_set k K).encard + G n) ∧ kaehler_differential_rank k K ≤ G n

def power_series_annihilation_and_derivative_closure (G : ℕ → ℕ) : Prop := ∀ (L : Type) [Field L] [CharZero L] (g : ℕ),
  let A : ℕ → PowerSeries L → Prop := fun n f => ∃ W : L[X][X], W ≠ 0 ∧ bounded_bivariate_polynomial W n ∧
    W.eval₂ (Polynomial.coeToPowerSeries.ringHom) f = 0
  (∀ f, A g f → PowerSeries.X ^ (g + 1) ∣ f → f = 0) ∧ (∀ f, A g f → A (G g) (PowerSeries.derivativeFun f)) ∧
    ∀ (n : ℕ) (a : Fin n → PowerSeries L) (W : Polynomial (MvPolynomial (Fin n) L)) (f : PowerSeries L), n ≤ g →
      (∀ i, A g (a i)) → W.natDegree ≤ g → (∀ j, (W.coeff j).totalDegree ≤ g) →
      W.map (MvPolynomial.aeval a : MvPolynomial (Fin n) L →ₐ[L] PowerSeries L).toRingHom ≠ 0 →
      W.eval₂ (MvPolynomial.aeval a : MvPolynomial (Fin n) L →ₐ[L] PowerSeries L).toRingHom f = 0 → A (G g) f

def implication_chain_basis_valuation_assembly : Prop := basis_with_valuation_existence → basis_properties_conjecture → schanuel_bounded_degree_condition g_cubed_times_twelve
def lift_implies_main_theorem_statement : Prop := ultrafilter_limit_field_axioms → ∀ G G', Lift G G' → main_theorem_statement_heights_valuations_kahler G'
def integral_basis_monotonicity : Prop := growth_hierarchy_axioms_algebraic_independence_bounding → integral_basis_existence_heights_valuations_kahler_3 → kaehler_trace_equivalence_heights_valuations_kahler → basis_properties_conjecture → ∀ G G', level_relation 1 G G' → main_theorem_statement_heights_valuations_kahler G → basis_existence_statement_heights_valuations_kahler_2 G'
def integrality_degree_monotone : Prop := ultrafilter_limit_field_axioms → basis_properties_conjecture → ∀ G G', Lift G G' → main_theorem_statement_heights_valuations_kahler G → valuation_inequality_statement G'
def invertibility_implies_opaque : Prop := ultrafilter_limit_field_axioms → derivation_subring_existence_heights_valuations_kahler
def lift_preserves_power_series_property : Prop := ∀ G G', Lift G G' → power_series_annihilation_and_derivative_closure G'
def lift_implies_property_d_heights_valuations_kahler_2 : Prop := hankel_determinant_rational_approximation → main_implication_framework.algebraic_element_valuation_transfer → basis_properties_conjecture → coefficientwise_derivations → ultrafilter_limit_field_axioms →
  ∀ G G', Lift G G' → main_theorem_statement_heights_valuations_kahler G → power_series_annihilation_and_derivative_closure G → nonvanishing_statement G'
def lift_implies_property_e : Prop := ultrafilter_limit_field_axioms → ∀ G G', Lift G G' → main_theorem_statement_heights_valuations_kahler G → coefficient_height_bound_heights_valuations_kahler G'
def lift_implies_property_f : Prop := derivation_prolongation_exists → prolongation_embedding_compatibility → derivation_subring_existence_heights_valuations_kahler → joint_extension_property → existence_of_valuation → adjoin_simple_basis_and_fiber →
  existence_of_solution_triple_with_factorization → determinant_divisibility_condition → coefficientwise_derivations → valuation_sum_and_det_property → valuation_polynomial_extension_property → valuation_power_series_division_property →
    ∀ G G', Lift G G' → main_theorem_statement_heights_valuations_kahler G → valuation_power_series_pursuit_property G → derivative_coefficient_bound_heights_valuations_kahler G'
def lift_implies_property_g : Prop := ultrafilter_limit_field_axioms → derivation_subring_existence_heights_valuations_kahler → polynomial_l1_norm_height → ∀ G G', Lift G G' → main_theorem_statement_heights_valuations_kahler G → main_parametric_statement_heights_valuations_kahler G'
def lift_implies_property_h : Prop := growth_hierarchy_axioms_algebraic_independence_bounding → ultrafilter_limit_field_axioms → derivation_prolongation_exists → derivation_subring_existence_heights_valuations_kahler → coefficientwise_derivations → basis_properties_conjecture → prolongation_matrix_nonsingular →
  nondegeneracy_conditions_heights_valuations_kahler → valuation_sum_and_det_property → valuation_polynomial_extension_property → polynomial_l1_norm_height → ∀ G G', level_relation 1 G G' → main_theorem_statement_heights_valuations_kahler G → valuation_inequality_statement G →
    nonvanishing_statement G → coefficient_height_bound_heights_valuations_kahler G → derivative_coefficient_bound_heights_valuations_kahler G → valuation_ax_schanuel_property G → auxiliary_parametric_statement G'
def lift_preserves_prop_a_heights_valuations_kahler : Prop := ultrafilter_limit_field_axioms → basis_properties_conjecture → schanuel_bounded_degree_condition g_cubed_times_twelve → ∀ G G', Lift G G' → reduction_step_statement G'
def height_growth_bounds : Prop := ultrafilter_limit_field_axioms → basis_properties_conjecture → ∀ G G', Lift G G' → main_theorem_statement_heights_valuations_kahler G → basis_existence_statement_heights_valuations_kahler_2 G → valuation_inequality_statement G →
  main_parametric_statement_heights_valuations_kahler G → cardinality_bound_statement G'
def lift_preserves_prop_c_heights_valuations_kahler : Prop := ultrafilter_limit_field_axioms → basis_properties_conjecture → derivation_prolongation_exists → ∀ G G', Lift G G' → main_theorem_statement_heights_valuations_kahler G → basis_existence_statement_heights_valuations_kahler_2 G →
  main_parametric_statement_heights_valuations_kahler G → auxiliary_parametric_statement G → reduction_step_statement G → combined_bound_statement G'
def lift_preserves_prop_d_heights_valuations_kahler : Prop := ultrafilter_limit_field_axioms → dichotomy_solution_or_finiteness → invariant_under_specialization → equivalence_preservation_heights_valuations_kahler → ∀ G G', Lift G G' → descent_with_bounded_fiber G'
def lift_preserves_prop_e_heights_valuations_kahler_2 : Prop := kaehler_trace_equivalence_heights_valuations_kahler → ∀ G G', Lift G G' → primitive_poly_zero_set_bound G'
def iterate_growth_and_height_nonneg : Prop := existence_of_special_polynomials g_cubed_times_twelve → ∀ G G', Lift G G' → cardinality_bound_statement G → combined_bound_statement G →
  unconditional_height_bound_implicit_height_bound_framework G → polynomial_factorization_bound_heights_valuations_kahler G'
def iterate_growth_counting_bounds : Prop := ultrafilter_limit_field_axioms → existence_of_special_polynomials g_cubed_times_twelve → number_field_height_lemmas_height_bound_conjecture_chain_3 → ∀ G G', Lift G G' →
  discriminant_and_height_bound G → descent_with_bounded_fiber G → cardinality_bound_statement G → combined_bound_statement G → degree_constrained_height_bound G → fiber_count_bound_heights_valuations_kahler G'
def lift_preserves_prop_h_heights_valuations_kahler : Prop := ∀ G G', Lift G G' → primitive_poly_zero_set_bound G → fiber_count_bound_heights_valuations_kahler G → zero_set_cardinality_bound_heights_valuations_kahler G'

end valuation_height_bounds_4.heights_valuations_kahler
