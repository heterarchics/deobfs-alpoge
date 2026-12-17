import Proofs.binary_unary_bound_transfer
import Proofs.auxiliary_bound_functions
import Proofs.nat_computability

namespace bounded_height_framework.height_bound_implications.bounded_model_framework
open bounded_height_framework.E.witt_approximation_core bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization Loc Loc.filtration_structure_local_embedding_approximation Loc.field_extension_data Loc.discriminant_charpoly_lift derivation_on_polynomial_ring filtered_submodule_main_theorem filtered_submodule_main_theorem.matrix_construction_exists subalgebra_extension_existence diophantine_degree_bounds

section
variable {α : Type} [Primcodable α] {f g h : α → ℕ}

theorem computable_log2_of_computable (hf : Computable f) : Computable fun a => Nat.log 2 (f a) := by
  have pow : Primrec₂ fun (_ k : ℕ) => 2 ^ k :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp₂ (Primrec₂.const 2) Primrec₂.right
  refine ((Primrec.nat_findGreatest (p := fun n k => 2 ^ k ≤ n) Primrec.id
    (Primrec.nat_le.comp₂ pow Primrec₂.left)).to_comp.of_eq fun n => ?_).comp hf
  exact Nat.findGreatest_eq_iff.2 ⟨Nat.log_le_self 2 n, fun h => Nat.pow_log_le_self 2 fun e => h (by simp [e]),
    fun j hj _ => (Nat.lt_pow_of_log_lt one_lt_two hj).not_ge⟩

theorem computable_triple_composition (hf : Computable f) (hg : Computable g) (hh : Computable h) :
    Computable fun a => absolute_value_bound_for_integral_element (f a) (g a) (h a) := by
  have key : ∀ G c k : ℕ, Nat.rec (motive := fun _ => ℕ) c (fun _ IH => 2 * c + (G + 1) * IH) k = absolute_value_bound_for_integral_element G c k := by
    intro G c k
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (fun x => 2 * c + (G + 1) * x) ih
  have step : Computable fun q : α × ℕ × ℕ => 2 * g q.1 + (f q.1 + 1) * q.2.2 :=
    computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) (hg.comp Computable.fst))
      (computable_mul_bounded_height_framework (computable_add_bounded_height_framework (hf.comp Computable.fst) (computable_const_bound_expression_positivity 1)) (Computable.snd.comp Computable.snd))
  exact (Computable.nat_rec (h := fun a p => 2 * g a + (f a + 1) * p.2) hh hg step.to₂).of_eq fun _ => key _ _ _

end

theorem batch_computability_results : Computable (apply_to_g iterate_next_n) ∧ Computable₂ (scaled_bound_bounded_model_framework_3 iterate_next_n) ∧ Computable expanded_bound_g ∧
    Computable unary_bound_composition ∧ Computable (ghost_bound_expression def_binary_op) := by
  have step : ∀ {F F' : ℕ → ℕ} {P : Prop}, (∀ g, F g = F' g) → Computable F' → (Computable F → P) → P :=
    fun e h k => k (h.of_eq fun g => (e g).symm)
  refine step (aux_bound_one.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (aux_bound_two.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (bound_step_1.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (bound_step_2.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (bound_step_3.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (bound_step_4.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (bound_step_5.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (bound_step_6.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (bound_step_7.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (final_degree_bound_discriminant_charpoly_lift.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (auxiliary_bound_at_G.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (explicit_error_bound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (global_height_constant_def.eq_1 explicit_error_bound) ?_ fun _ => ?_
  rotate_left
  refine step (global_degree_constant_def.eq_1 explicit_error_bound) ?_ fun _ => ?_
  rotate_left
  refine step (auxiliary_count_formula.eq_1 explicit_bound_formula_teichmuller_lift_bounds) ?_ fun _ => ?_
  rotate_left
  refine step (ceiling_bound_formula.eq_1 explicit_bound_formula_teichmuller_lift_bounds final_degree_bound_discriminant_charpoly_lift) ?_ fun _ => ?_
  rotate_left
  refine step (composite_step_bound.eq_1 explicit_bound_formula_teichmuller_lift_bounds (global_height_constant_def explicit_error_bound) (global_degree_constant_def explicit_error_bound) final_degree_bound_discriminant_charpoly_lift) ?_ fun _ => ?_
  rotate_left
  refine step (total_bound_formula.eq_1 explicit_bound_formula_teichmuller_lift_bounds (global_height_constant_def explicit_error_bound) (global_degree_constant_def explicit_error_bound) final_degree_bound_discriminant_charpoly_lift) ?_ fun _ => ?_
  rotate_left
  refine step (two_g_sq_plus_one.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (g_times_expansion.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (apply_to_g.eq_1 iterate_next_n) ?_ fun _ => ?_
  rotate_left
  refine step (def_total_weight.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (degree_bound_g.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (expanded_bound_g.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (degree_bound_formula_diophantine_degree_bounds_3.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (bit_length_double_factorial_bound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (auxiliary_polynomial_b.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (def_diophantine_degree_bounds_2.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (def_diophantine_degree_bounds_3.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (def_diophantine_degree_bounds_4.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (def_diophantine_degree_bounds_5.eq_1 def_binary_op) ?_ fun _ => ?_
  rotate_left
  refine step (error_term_def.eq_1 def_binary_op) ?_ fun _ => ?_
  rotate_left
  refine step (def_diophantine_degree_bounds_7.eq_1 def_binary_op) ?_ fun _ => ?_
  rotate_left
  refine step (ghost_bound_expression.eq_1 def_binary_op) ?_ fun _ => ?_
  rotate_left
  refine ⟨?_, Computable₂.mk ?_, ?_, ?_, ?_⟩
  all_goals
    try delta scaled_bound_bounded_model_framework_3 helper_bound_kappa_g_m composite_bound_kappa_g dimension_formula_filtered_submodule_main_theorem factorial_plus_M param_M_m_formula product_formula_nktheta squared_k_product_formula expanded_product_formula double_k_product_formula linear_theta_k_formula
    try delta unary_bound_composition house_exp_exponent_formula aux_degree_bound_delta_k degree_bound_formula_local_embedding_approximation degree_formula_local_embedding_approximation degree_bound_formula_filtered_submodule_main_theorem witt_frobenius_coefficient_filter.bound bit_length_bound degree_bound_formula_diophantine_degree_bounds_2
    repeat' first
      | with_reducible assumption
      | with_reducible exact comp_same_degree_id
      | with_reducible exact Computable.fst
      | with_reducible exact Computable.snd
      | with_reducible exact computable_const_bound_expression_positivity _
      | with_reducible apply computable_add_bounded_height_framework
      | with_reducible apply computable_mul_bounded_height_framework
      | with_reducible apply computable_pow_bounded_height_framework
      | with_reducible apply computable_factorial_of_computable
      | with_reducible apply computable_log2_of_computable
      | with_reducible apply computable_triple_composition
      | with_reducible apply computable_iterate_composition next_n_formula_computable
      | with_reducible refine Computable.comp (by with_reducible assumption) ?_
      | delta def_binary_op degree_param_formula explicit_bound_formula_teichmuller_lift_bounds iterate_next_n

theorem computable_pair_from_size_and_weight {size : ℕ → ℕ} {geometric_bound_sequence : ℕ → ℕ → ℕ} (hs : Computable size) (ht : Computable₂ geometric_bound_sequence) :
    Computable₂ (scaled_bound_bounded_model_framework_2 size geometric_bound_sequence) :=
  Computable₂.mk (computable_mul_bounded_height_framework (computable_add_bounded_height_framework (ht.comp (hs.comp Computable.fst) Computable.snd) (computable_const_bound_expression_positivity 1)) (hs.comp Computable.fst))

theorem computable_comp_bounded_model_framework {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable (f ∘ g) := hf.comp hg

theorem computable_bound_expression_bounded_model_framework {B : ℕ → ℕ} {size : ℕ → ℕ → ℕ} (hB : Computable B) (hs : Computable₂ size) :
    Computable₂ fun g m => (B (size g m) + 1) * size g m := Computable₂.mk (computable_mul_bounded_height_framework (computable_add_bounded_height_framework (hB.comp hs) (computable_const_bound_expression_positivity 1)) hs)

end bounded_height_framework.height_bound_implications.bounded_model_framework

namespace bounded_height_framework.height_bound_implications
open bounded_model_framework

def combined_bound_function_height_bound_implications : ℕ → ℕ → ℕ := combined_bound_function_bounded_model_framework E.e_base_sequence def_binary_op unary_bound_composition

theorem height_bound_property_holds_for_combined_bound (d n : ℕ) : diophantine_approximation_height_bounds.height_bound_property_diophantine_approximation_height_bounds d (1 / (n + 1)) (combined_bound_function_height_bound_implications d n) := height_bound_property_for_specific_base_bound binary_unary_relation_transfer d n

theorem computable_height_bound_implications : Computable₂ combined_bound_function_height_bound_implications := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := batch_computability_results
  delta combined_bound_function_height_bound_implications combined_bound_function_bounded_model_framework auxiliary_unary_composition_bound auxiliary_binary_bound_function
  exact computable_binary_recursion_variant (computable_comp_bounded_model_framework (computable_comp_bounded_model_framework (computable_comp_bounded_model_framework h₀ h₂) h₃) h₄)
    (computable_pair_from_size_and_weight h₄ (computable_pair_from_size_and_weight h₃ (computable_pair_from_size_and_weight h₂ (computable_bound_expression_bounded_model_framework
      (E.weak_weight_structure.alias_computability_combined_function.2 E.pair_correlation_complexity.diagonal_complexity E.tower_double_exp_approximation_framework E.pair_correlation_complexity.computability_diagonal_complexity E.weak_weight_structure.alias_computability_combined_function.1) h₁))))

theorem exists_computable_height_bound_height_bound_implications : diophantine_approximation_height_bounds.exists_computable_bound_diophantine_approximation_height_bounds := ⟨combined_bound_function_height_bound_implications, computable_height_bound_implications, height_bound_property_holds_for_combined_bound⟩

end bounded_height_framework.height_bound_implications
