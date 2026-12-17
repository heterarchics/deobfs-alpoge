module
public import Proofs.diophantine_height_bound_2
public import Proofs.orthogonal_height_bound
public import Proofs.array_transform_bound
public import Proofs.transformed_height_lattice
public import Proofs.ramsey_height_bound
public import Proofs.combinatorial_vanishing
public import Proofs.computable_curried_functions
public import Proofs.transformed_array_property
public import Proofs.number_field_embedding_bound
public import Proofs.place_max_norm_height
public import Proofs.mul_height_linear_bound
public import Proofs.place_product_height
public import Proofs.height_basic_inequalities
public import Proofs.height_deletion_bounds
public import Proofs.height_product_norm
public import Proofs.diophantine_approx_lower_bound
public import Proofs.orthogonality_log_height_bound
public import Proofs.height_power_supremum
public import Proofs.aeval_expansion_height
public import Proofs.trivial_height_bound
public import Proofs.place_norm_monotonicity
public import Proofs.sum_zero_vector_height
public import Proofs.height_coordinate_bound
public import Proofs.binary_vector_height_bound
public import Proofs.height_quotient_bounds
public import Proofs.valuation_submultiplicative
public import Proofs.mahler_measure_coefficient_bound
public import Proofs.mahler_measure_eval
public import Proofs.complex_polynomial_norm_bounds
public import Proofs.recurrence_degree_bound
public import Proofs.computable_curried_functions_2
public import Proofs.finset_sup_curry
public import Proofs.minimal_zero_sum_subset
public import Proofs.normalized_height_finite_places
public import Proofs.height_lattice_bounds
public import Proofs.poly_eval_height_bound
public import Proofs.sup_height_coordinate_bound
public import Proofs.log_sqrt_inequality
public import Proofs.log_height_submultiplicativity
public import Proofs.quartic_tuple_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

theorem quadruple_condition_implies_of_transform_height_and_lattice_definitions_2 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : integer_orthogonal_constant_function A) : lower_bound_explicit_function (recursive_degree_bound_height_and_lattice_definitions_2 A) :=
  height_bound_main_height_and_lattice_definitions hQ number_field_embedding_lower_bound_instance height_sum_upper_bound_conclusion height_reduction_orthogonal_instance
    linear_independence_product_bound_holds height_basic_inequalities_hold

theorem quadruple_condition_implies_height_and_lattice_definitions_2 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : integer_orthogonal_constant_function A) : lower_bound_with_function :=
  fun n d t => ⟨_, quadruple_condition_implies_of_transform_height_and_lattice_definitions_2 hQ n d t⟩

theorem implies_height_and_lattice_definitions_2 (h : computable_function_exists) : lower_bound_computable_existence := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, partial_application_preserves_computability A hA, quadruple_condition_implies_of_transform_height_and_lattice_definitions_2 hW⟩

theorem quadruple_condition_implies_of_transform_height_and_lattice_definitions_3 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : integer_orthogonal_constant_function A) :
    height_bound_property_height_and_lattice_definitions_2 (complexity_bound_formula_height_and_lattice_definitions A) :=
  height_bound_property_from_integer_orthogonal_function hQ main_result_72 norm_bound_via_exponential diophantine_approximation_lower_bound_height_and_lattice_definitions
    orthogonality_log_bound_main height_basic_inequalities_hold

theorem quadruple_condition_implies_height_and_lattice_definitions_3 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : integer_orthogonal_constant_function A) : schwarz_lemma_bound_existence :=
  fun n d t => ⟨_, quadruple_condition_implies_of_transform_height_and_lattice_definitions_3 hQ n d t⟩

theorem implies_height_and_lattice_definitions_3 (h : computable_function_exists) : computable_height_bound_exists_height_and_lattice_definitions_3 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, computable_4ary_to_3ary_curried A hA, quadruple_condition_implies_of_transform_height_and_lattice_definitions_3 hW⟩

theorem quadruple_condition_implies_of_double_transform {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : integer_orthogonal_constant_function A) :
    mahler_measure_bound_property (index_formula (recursive_degree_bound_height_and_lattice_definitions_2 A)) :=
  lower_bound_preserved_under_array_transform (quadruple_condition_implies_of_transform_height_and_lattice_definitions_2 hQ) product_formula_statement aeval_expansion_height_and_lattice_definitions_3
    mahler_measure_coefficient_bound_height_and_lattice_definitions_2 secondary_main_theorem_height_and_lattice_definitions trivial_prop_implies_height_exp_bound
    root_separation_bound_conjecture_holds height_basic_inequalities_hold

theorem quadruple_condition_implies_height_and_lattice_definitions_4 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : integer_orthogonal_constant_function A) : mahler_measure_bound_exists :=
  fun k d t => ⟨_, quadruple_condition_implies_of_double_transform hQ k d t⟩

theorem implies_height_and_lattice_definitions_4 (h : computable_function_exists) : computable_mahler_measure_bound_exists := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, computable_3ary_curried_variant_1 _ (partial_application_preserves_computability A hA), quadruple_condition_implies_of_double_transform hW⟩

theorem triple_condition_implies_of_transform {A : ℕ → ℕ → ℕ → ℕ} (hS : uniform_height_bound_height_and_lattice_definitions_3 A) :
    computable_bound_family (bound_A_shifted A) :=
  transformed_array_property hS sum_zero_vector_height_bound_height_and_lattice_definitions_2 height_drop_coordinate_bound_main discriminant_log_identity_main_result
    main_theorem_instance

theorem transformed_array_satisfies_upper_bound {A : ℕ → ℕ → ℕ → ℕ} (hS : uniform_height_bound_height_and_lattice_definitions_3 A)
    (hU : height_bound_statement_height_and_lattice_definitions) (h1 : unit_product_height_bound_height_and_lattice_definitions) : subspace_theorem_bound_property (auxiliary_bound_A_height_and_lattice_definitions (bound_A_shifted A)) :=
  theorem_of_transformed_A_height_and_lattice_definitions_2 (triple_condition_implies_of_transform hS) hU h1 height_basic_inequalities_hold
    main_theorem_instance

theorem transformed_array_satisfies_subspace_bound_exists {A : ℕ → ℕ → ℕ → ℕ} (hS : uniform_height_bound_height_and_lattice_definitions_3 A)
    (hU : height_bound_statement_height_and_lattice_definitions) (h1 : unit_product_height_bound_height_and_lattice_definitions) : subspace_theorem_bound_exists :=
  fun n d => ⟨_, transformed_array_satisfies_upper_bound hS hU h1 n d⟩

theorem computable_subspace_theorem_bound_exists_height_and_lattice_definitions_3 (h : computable_uniform_height_bound_exists) (hU : height_bound_statement_height_and_lattice_definitions) (h1 : unit_product_height_bound_height_and_lattice_definitions) :
    computable_subspace_theorem_bound_exists_height_and_lattice_definitions_2 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, (computable_3ary_pair_and_unary _ (computable_3ary_curried_variant_2 A hA)).1, transformed_array_satisfies_upper_bound hW hU h1⟩

theorem transformed_array_satisfies_lower_bound {A : ℕ → ℕ → ℕ → ℕ} (hS : uniform_height_bound_height_and_lattice_definitions_3 A)
    (morphism_evaluation_at_points : integer_coprime_height_bound) (h2 : degenerate_case_statement) : sum_zero_bound_property (auxiliary_bound_B_height_and_lattice_definitions (bound_A_shifted A)) :=
  theorem_of_transformed_A_height_and_lattice_definitions_3 (triple_condition_implies_of_transform hS) morphism_evaluation_at_points h2

theorem transformed_array_satisfies_sum_zero_bound_exists {A : ℕ → ℕ → ℕ → ℕ} (hS : uniform_height_bound_height_and_lattice_definitions_3 A)
    (morphism_evaluation_at_points : integer_coprime_height_bound) (h2 : degenerate_case_statement) : sum_zero_bound_exists :=
  fun n => ⟨_, transformed_array_satisfies_lower_bound hS morphism_evaluation_at_points h2 n⟩

theorem computable_sum_zero_bound_exists_height_and_lattice_definitions_3 (h : computable_uniform_height_bound_exists) (morphism_evaluation_at_points : integer_coprime_height_bound) (h2 : degenerate_case_statement) :
    computable_sum_zero_bound_exists_height_and_lattice_definitions_2 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, (computable_3ary_pair_and_unary _ (computable_3ary_curried_variant_2 A hA)).2, transformed_array_satisfies_lower_bound hW morphism_evaluation_at_points h2⟩

theorem binomial_exp_bound_height_and_lattice_definitions {A : ℕ → ℕ → ℕ → ℕ} (hS : uniform_height_bound_height_and_lattice_definitions_3 A)
    (morphism_evaluation_at_points : integer_coprime_height_bound) (h2 : degenerate_case_statement) (n t : ℕ) (hn : 2 ≤ n) :
    valuation_height_bounds_3.bounded_coefficient_property_valuation_height_bounds_5 (n + 1) ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) (Real.exp (bound_A_shifted A n 1 t)) :=
  ramsey_property_upper_bound (triple_condition_implies_of_transform hS) morphism_evaluation_at_points h2 n t hn

theorem no_ramsey_for_kappa_lt_3_height_and_lattice_definitions_3 : no_ramsey_for_kappa_lt_3_height_and_lattice_definitions_2 := no_ramsey_for_kappa_below_three

theorem computable_property_of_doubled_count_shifted {A : ℕ → ℕ → ℕ → ℕ} (hS : uniform_height_bound_height_and_lattice_definitions_3 A) :
    vanishing_bound_uniform (explicit_constant_formula_height_and_lattice_definitions (bound_A_shifted A) doubled_count_formula) :=
  combinatorial_array_vanishing_bound (triple_array_linear_forms_log_bound (triple_condition_implies_of_transform hS)
      minimal_zero_sum_subset_instance height_function_properties_main) main_result_4
    polynomial_evaluation_height_bound_holds coordinate_height_le_total_height log_inequality_elementary_height_and_lattice_definitions_2 height_basic_inequalities_hold

theorem vanishing_bound_exists_from_structural {A : ℕ → ℕ → ℕ → ℕ} (hS : uniform_height_bound_height_and_lattice_definitions_3 A) : vanishing_bound_exists :=
  fun n e d => ⟨_, computable_property_of_doubled_count_shifted hS n e d⟩

private theorem pow_eq_nat_rec (x m : ℕ) :
    x ^ m = Nat.rec (motive := fun _ => ℕ) 1 (fun _ acc => acc * x) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih]

private theorem computable_nat_pow_of_computable {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a ^ g a := by
  have reduce_polynomial_identity_to_S : Computable fun x : α × ℕ × ℕ => x.2.2 * f x.1 :=
    Primrec.nat_mul.to_comp.comp (Computable.snd.comp Computable.snd) (hf.comp Computable.fst)
  exact (Computable.nat_rec hg (Computable.const 1) reduce_polynomial_identity_to_S.to₂).of_eq fun a => (pow_eq_nat_rec (f a) (g a)).symm

theorem doubled_count_formula_is_computable : Computable doubled_count_formula := by
  have reduction_coordinate_height_dichotomy : Computable fun d : ℕ => 6 ^ d := computable_nat_pow_of_computable (Computable.const 6) Computable.id
  have hb : Computable fun d : ℕ => 2 * 6 ^ d + 1 :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) reduction_coordinate_height_dichotomy) (Computable.const 1)
  have hp : Computable fun d : ℕ => (2 * 6 ^ d + 1) ^ (d + 1) := computable_nat_pow_of_computable hb Primrec.succ.to_comp
  have hc : Computable count_formula :=
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.id hp) (Computable.const 1)).of_eq
      fun d => rfl
  exact (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id) hc).of_eq
    fun d => rfl

theorem vanishing_bound_computable_from_uniform_height (h : computable_uniform_height_bound_exists) : vanishing_bound_computable := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, witt_vector_computability_instance _ doubled_count_formula (computable_3ary_curried_variant_2 A hA) doubled_count_formula_is_computable,
    computable_property_of_doubled_count_shifted hW⟩

theorem property_of_shifted_array_with_added_n {A : ℕ → ℕ → ℕ → ℕ} (hS : uniform_height_bound_height_and_lattice_definitions_3 A) :
    uniform_height_bound_height_and_lattice_definitions_4 (add_n_to_triple_arg (bound_A_shifted A)) :=
  add_n_preserves_property (triple_condition_implies_of_transform hS) valuation_submultiplicativity_holds height_basic_inequalities_hold

theorem height_bound_exists_from_structural {A : ℕ → ℕ → ℕ → ℕ} (hS : uniform_height_bound_height_and_lattice_definitions_3 A) : exists_height_bound_height_and_lattice_definitions_3 :=
  fun n d t hn => ⟨_, property_of_shifted_array_with_added_n hS n d t hn⟩

theorem computable_height_bound_from_uniform_existence (h : computable_uniform_height_bound_exists) : computable_height_bound_height_and_lattice_definitions_3 := by
  obtain ⟨A, hA, hW⟩ := h
  exact conclusion_under_hypotheses ⟨_, computable_3ary_curried_variant_2 A hA, triple_condition_implies_of_transform hW⟩
    valuation_submultiplicativity_holds height_basic_inequalities_hold

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
