import Statements.SkolemPositivity
import Proofs.recurrence_nonneg_decidability
import Proofs.computable_nonnegativity

theorem smooth_curve_field_corr_2.definitions_match_reference :
    @SkolemPositivity.Arithmetic.Roth.Subspace.IsLinearRecurrence = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.satisfies_linear_recurrence ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.recurrenceCharPoly = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.characteristic_polynomial_height_and_lattice_definitions ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.torsionBound = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.power_2d_d_plus_1 ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.expPolySum = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.weighted_polynomial_eval_sum ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.double_factorial_bound_height_and_lattice_definitions ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.recurrenceStep = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.iterate_step_height_and_lattice_definitions ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.listRecurrence = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.iterate_head_value ∧
    @SkolemPositivity.Arithmetic.Roth.Subspace.IsSimpleList = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.valid_polynomial_input ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsRecurrence = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.bounded_nonzero_poly_sequence ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsClassForm = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.linear_recurrence_representation ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsRecList = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.valid_initial_segment ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantModulus = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.max_abs_char_root ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantIndices = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.dominant_roots_indices ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantPart = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.dominant_term_real_part ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantDegree = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.max_polynomial_degree ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantLead = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.leading_coeff_dominant_sum ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.dominantCount = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.total_degree_plus_one ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsStableClass = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.eventually_nonneg_dominant ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsOscillatingClass = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.some_negative_dominant ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsCriticalClass = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.c_special_form ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.IsTameClass = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.good_case ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassesSatisfy = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.property_holds_for_all_representations ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormExists = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.existence_of_binet_representation ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormCount = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.degree_sum_bound_exponential_and_computability_lemmas ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdWith = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.positive_diagonal_quadratic_form ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.SignThresholdEffective = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.exists_computable_positive_bound ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassDichotomyWith = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.dichotomy_property ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.ClassDichotomyEffective = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.computable_dichotomy ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivityDecisionOn = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.computable_global_nonnegativity_test ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.UltimatePositivityDecisionOn = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.computable_eventual_nonnegativity_test ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivityStableOrOscillating = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.computable_sign_or_combined ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivitySimpleDominant = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.computable_zero_rank_tests ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivityTame = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.computable_property_tests ∧
    @SkolemPositivity.Arithmetic.Roth.Positivity.PositivityOrderFive = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.computable_tests_bounded_length :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem smooth_curve_field_corr_2.T_r_determine_point :
    SkolemPositivity.Statement = ((type_of% @bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.result_one) ∧
      (type_of% @bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.result_two) ∧
      (type_of% @bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.result_three) ∧
      (type_of% @bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.result_four) ∧
      (type_of% @bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.result_six) ∧
      (type_of% @bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.result_five) ∧
      (type_of% @bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.result_seven) ∧
      (type_of% @bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.recurrence_sequence_properties) ∧
      (type_of% @bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.decidable_nonneg_recurrence_sequence) ∧
      (type_of% @bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.decidable_eventually_nonneg_recurrence_sequence)) :=
  rfl

theorem smooth_curve_field_corr_2.t_maps_to_aeval : SkolemPositivity.Statement :=
  ⟨@bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.result_one,
    @bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.result_two,
    @bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.result_three,
    @bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.result_four,
    @bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.result_six,
    @bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.result_five,
    @bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.result_seven,
    @bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.recurrence_sequence_properties,
    @bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.decidable_nonneg_recurrence_sequence,
    @bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property.decidable_eventually_nonneg_recurrence_sequence⟩

theorem smooth_curve_field_corr_2.row :
    SkolemPositivity.Arithmetic.Roth.Positivity.positivitySimple =
      (type_of% @bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.exists_computable_nonnegativity_checker) :=
  rfl

theorem smooth_curve_field_corr_2.implies (h : SkolemPositivity.Arithmetic.Roth.Positivity.PositivitySimpleDominant)
    (b : SkolemPositivity.Arithmetic.Roth.Positivity.simpleListDominant) :
    type_of% @bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.exists_computable_nonnegativity_checker :=
  smooth_curve_field_corr_2.row.mp (Exists.elim h.1 fun f hf =>
    ⟨f, hf.1, fun a init hs => hf.2 a init (b a init hs).1 (b a init hs).2⟩)
