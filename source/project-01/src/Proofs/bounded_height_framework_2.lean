import Proofs.diophantine_axiom_framework
import Proofs.valuation_dichotomy_height

noncomputable section

open MvPolynomial Metric bounded_height_framework_2 bounded_height_framework_2.V.extended_scheme_height_properties bounded_height_framework_2.main_multivariable_approximation

namespace ideal_saturation_main_theorems

def homogeneous_valuation_dichotomy (a b : ℕ) : Prop := ∀ (N n d M s e : ℕ) (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K]
  (x : Fin M → K) (g : Fin s → MvPolynomial (Fin M) k) (I : Ideal (MvPolynomial (Fin N) K)), x ≠ 0 →
  (∀ l, (g l).IsHomogeneous e) → entropy_axioms_full n d a b I → linear_generation_condition I →
  (∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → cone_bound_implication_chain.bounded_evaluation_condition_cone_bound_implication_chain g e x O → well_behaved_after_move n d a b O I) →
    (∃ (h : GL (Fin N) (AlgebraicClosure K)) (G : Set (MvPolynomial (Fin N) (AlgebraicClosure K))),
      (∀ f ∈ G, ∀ α, IsAlgebraic k (f.coeff α)) ∧
        ∀ f, f ∈ move h (I.map (map (algebraMap K (AlgebraicClosure K)))) ↔ truncation_cone_approximation (Ideal.span G) f) ∨
    ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
      is_proportional_family k p m (fun i => schneider_transcendence_height.shifted_n k m τ (f i)) ∧
        ∀ i (O : ValuationSubring K), (∀ c : k, algebraMap k K c ∈ O) → cone_bound_implication_chain.tensor_decomposition_cone_bound_implication_chain g e x O (schneider_transcendence_height.shifted_n k m τ (f i))

def analytic_log_convexity_condition : Prop := ∀ (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (p : ℕ)
  (δ : Fin p → Derivation k A A) (W : (A →ₐ[k] ℂ) → ℝ) (U : Set (complex_vector_main_multivariable_approximation p)) (Φ : complex_vector_main_multivariable_approximation p → A →ₐ[k] ℂ) (g : complex_vector_main_multivariable_approximation p → ℂ)
  (V : complex_vector_main_multivariable_approximation p → Matrix (Fin p) (Fin p) ℂ), 0 < p → analytic_weight_continuity δ W → IsOpen U →
  (∀ a, AnalyticOnNhd ℂ (fun y => Φ y a) U) → AnalyticOnNhd ℂ g U →
  (∀ y ∈ U, g y ≠ 0 ∧ (V y).det ≠ 0 ∧ ∀ a j, fderiv ℂ (fun y' => Φ y' a) y (pigeonhole_large_coordinate j) = ∑ i, V y j i * Φ y (δ i a)) →
    usc_locally_bounded_below U (fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)) ∧
      ∀ y ∈ U, ∃ r > 0, ∃ c > 0, fully_nonlinear_subsolution (ball y r) c fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)

structure bounded_height_framework : Prop where
  deriv_to_log_convex : second_derivative_axioms → analytic_log_convexity_condition
  valuation_bound_derivation : matrix_shift_integrality → bounded_ratio_of_polynomial_evaluations → derivation_frame_existence.auxiliary_derivations_analytic_property → analytic_log_convexity_condition → derivation_frame_existence.equiv_structure → derivation_frame_existence.bounded_solvability_iteration → valuation_bound_with_derivations_derivation_frame_existence
  prime_ideal_division : covering_space_lift_exists → polynomial_divisibility_property_main_multivariable_approximation → prime_ideal_division_property
  hilbert_irreducibility_criterion_applied : diophantine_full_statement_extends_hypotheses → invariance_properties → stable_form_properties → stable_form_bound → ideal_decomposition_ideal_saturation_main_theorems → property_equivalence_existence → main_frame_existence_theorem → derivation_frame_existence.is_regular_at_valuation_homogeneous_polynomials_3 →
    ∀ a b, 0 < a → height_bounds_and_homogenization a b → homogeneous_valuation_dichotomy a b

theorem bounded_height_main {a b : ℕ} (ha : 0 < a) (hm : height_bounds_and_homogenization a b) (f : derivation_frame_existence.main_axiom_structure) (y : derivation_frame_existence.bounded_height_framework) (z : derivation_frame_existence.main_assumptions_bundle)
    (poly_grade : polynomial_divisibility_property_main_multivariable_approximation) (recursive_sequence_def : derivation_frame_existence.spectral_sl2_analytic.subharmonic_global_bound) (l : diophantine_framework) (m : main_axiom_structure) (t : stability_axiom_structure) (x : bounded_height_framework) :
    (computable_enumeration_number_fields a b ∧ height_bound_theorem a b) ∧ homogeneous_valuation_dichotomy a b :=
  have m_theorem := y.reg z.evaluation f.derivation_axioms_2
  have ev := y.wedge_well_defined z.analytic_solution_set z.cauchy_integral_torus_2 z.analytic_solution_data z.deriv_compat_2 f.derivation_axioms_2
  have be := y.below z.lin_indep_weighted_bound z.bounded_lin_indep (y.bounded_degree_polynomial_representation_height_integrality_etal z.lin_indep_from_norm)
  have anticommuting_kernel_product : derivation_frame_existence.auxiliary_prop_structure := ⟨y.finite_cover_val_subring z.compactness, y.log_deriv_decomp z.h_aeval_inj_height,
    y.h_height_specialization z.main_height_inequality_schneider_transcendence_height_2 m_theorem y.aux_height_bound, y.derivation_stabilizing_submodule z.subalg_deriv_stability f.derivation_axioms_2,
    y.valuation_bound_derivation z.span_to_transcendence_basis_existence_main z.bounded_ratio_impl ev (y.deriv_to_log_convex z.second_derivative_axioms_2) be y.candidate_solution_finset_solution_search_encoding_3⟩
  have swap_flag := x.valuation_bound_derivation z.span_to_transcendence_basis_existence_main z.bounded_ratio_impl ev (x.deriv_to_log_convex z.second_derivative_axioms_2) be y.candidate_solution_finset_solution_search_encoding_3
  have membership_predicate_from_set_family := x.prime_ideal_division z.analytic_solution_data poly_grade
  have k := axioms_imply_main_context f l m
  have bounding_sequence := k.todiophantine_hypotheses
  have mm := t.flat_implies_chain bounding_sequence
  have cl := t.closure k.field
  have fl := t.stable_form_prop k mm cl
  have st := t.stab_u k fl (t.unit_gl_preservation k (t.sep bounding_sequence t.valuation_axiom_6 mm (t.ratio bounding_sequence t.valuation_axiom_6 (t.constant bounding_sequence))
    (t.valuation_scalar_bound_3 bounding_sequence t.valuation_axiom_6 t.derive (t.fromSpecStalk_generic_is_dominant bounding_sequence) (t.witness_basis t.valuation_axiom_6))) cl fl) (t.upper_unipotent_element k.matrix_substitution_polynomial)
    (t.normalized_weyl_element k.matrix_substitution_polynomial) (t.multiplicative_jordan_chevalley k.matrix_substitution_polynomial)
  ⟨trace_embedding_properties ha hm f anticommuting_kernel_product recursive_sequence_def swap_flag membership_predicate_from_set_family l m t,
    x.hilbert_irreducibility_criterion_applied k (m.h_invariance_props k (m.valuation_gl_invariance k) (m.fraction_ring_transfer_2 k)) fl (t.stable_form_bound_2 k st (t.span_ideal_saturation k (m.nonvanishing_det k)))
      (t.ideal_saturation k st) (construct_tangent_result_from_axioms f membership_predicate_from_set_family l m) (main_result_derivation_frame_existence f anticommuting_kernel_product recursive_sequence_def swap_flag l m) m_theorem a b ha hm⟩

end ideal_saturation_main_theorems
