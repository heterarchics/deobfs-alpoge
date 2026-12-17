module
public import Proofs.perturbation_height_bound
public import Proofs.computable_height_framework

@[expose] public section

namespace bounded_height_framework.height_bound_implications.bounded_model_framework
open bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.bounding_functions_and_cardinality

section Calculus
variable {α : Type} [Primcodable α]

theorem comp_same_degree_id : Computable fun a : ℕ => a := Computable.id

theorem computable_factorial_of_computable {f : α → ℕ} (hf : Computable f) : Computable fun a => (f a).factorial := by
  have key : ∀ k : ℕ, Nat.rec (motive := fun _ => ℕ) 1 (fun y IH => (y + 1) * IH) k = k.factorial := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (fun x => (k + 1) * x) ih
  have step : Computable fun q : α × ℕ × ℕ => (q.2.1 + 1) * q.2.2 :=
    computable_mul_bounded_height_framework (computable_add_bounded_height_framework (Computable.fst.comp Computable.snd) (computable_const_bound_expression_positivity 1)) (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec (h := fun _ p => (p.1 + 1) * p.2) hf (computable_const_bound_expression_positivity 1) step.to₂).of_eq fun _ => key _

theorem computable_iterate_composition {G : ℕ → ℕ} {m n : α → ℕ} (hG : Computable G) (hm : Computable m) (hn : Computable n) :
    Computable fun a => G^[m a] (n a) := by
  have key : ∀ k a : ℕ, Nat.rec (motive := fun _ => ℕ) a (fun _ IH => G IH) k = G^[k] a := by
    intro k a
    induction k with
    | zero => rfl
    | succ k ih => exact (congrArg G ih).trans (Function.iterate_succ_apply' G k a).symm
  exact (Computable.nat_rec (h := fun _ p => G p.2) hm hn
    (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun _ => key _ _

theorem computable_partial_sum_bounded_model_framework {f : ℕ → ℕ} (hf : Computable f) : Computable fun b => ∑ i ∈ Finset.range (b + 1), f i := by
  have key : ∀ k : ℕ, Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + f y) k = ∑ i ∈ Finset.range k, f i := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact (congrArg (fun x => x + f k) ih).trans (Finset.sum_range_succ f k).symm
  have step : Computable fun q : ℕ × ℕ × ℕ => q.2.2 + f q.2.1 :=
    computable_add_bounded_height_framework (Computable.snd.comp Computable.snd) (hf.comp (Computable.fst.comp Computable.snd))
  exact (Computable.nat_rec (h := fun _ p => p.2 + f p.1) (computable_add_bounded_height_framework comp_same_degree_id (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 0) step.to₂).of_eq
    fun b => key (b + 1)

end Calculus

theorem computable_binary_recursion {G : ℕ → ℕ} {geometric_bound_sequence : ℕ → ℕ → ℕ} (hG : Computable G) (ht : Computable₂ geometric_bound_sequence) :
    Computable₂ (iterated_growth_function_algebraic_height_bounds_5 G geometric_bound_sequence) := by
  have key : ∀ s b j : ℕ, j ≤ s → Nat.rec (motive := fun _ => ℕ) (G (G^[4 * s] b))
      (fun y IH => geometric_bound_sequence (G (G^[4 * (s - (y + 1))] b)) (2 * IH) + 4 * IH + 2 * G (G (G^[4 * (s - (y + 1))] b))) j =
      iterated_growth_function_algebraic_height_bounds_5 G geometric_bound_sequence j (G^[4 * (s - j)] b) := by
    intro s b j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro h
      have e : 4 + 4 * (s - (j + 1)) = 4 * (s - j) := by omega
      have e' : G^[4] (G^[4 * (s - (j + 1))] b) = G^[4 * (s - j)] b := by rw [← Function.iterate_add_apply, e]
      rw [iterated_growth_function_algebraic_height_bounds_5, e']
      exact congrArg (fun x => geometric_bound_sequence (G (G^[4 * (s - (j + 1))] b)) (2 * x) + 4 * x +
        2 * G (G (G^[4 * (s - (j + 1))] b))) (ih (by omega))
  have hs : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.1.1 := Computable.fst.comp Computable.fst
  have hb : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.1.2 := Computable.snd.comp Computable.fst
  have hy : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.2.1 := Computable.fst.comp Computable.snd
  have hq : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.2.2 := Computable.snd.comp Computable.snd
  have hsub : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.1.1 - (q.2.1 + 1) :=
    Primrec.nat_sub.to_comp.comp hs (computable_add_bounded_height_framework hy (computable_const_bound_expression_positivity 1))
  have hβ : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => G (G^[4 * (q.1.1 - (q.2.1 + 1))] q.1.2) :=
    hG.comp (computable_iterate_composition hG (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 4) hsub) hb)
  have step : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => geometric_bound_sequence (G (G^[4 * (q.1.1 - (q.2.1 + 1))] q.1.2)) (2 * q.2.2) +
      4 * q.2.2 + 2 * G (G (G^[4 * (q.1.1 - (q.2.1 + 1))] q.1.2)) :=
    computable_add_bounded_height_framework (computable_add_bounded_height_framework (ht.comp hβ (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) hq)) (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 4) hq)) (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) (hG.comp hβ))
  have base : Computable fun a : ℕ × ℕ => G (G^[4 * a.1] a.2) :=
    hG.comp (computable_iterate_composition hG (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 4) Computable.fst) Computable.snd)
  refine Computable₂.mk ((Computable.nat_rec (h := fun (a : ℕ × ℕ) (p : ℕ × ℕ) =>
    geometric_bound_sequence (G (G^[4 * (a.1 - (p.1 + 1))] a.2)) (2 * p.2) + 4 * p.2 + 2 * G (G (G^[4 * (a.1 - (p.1 + 1))] a.2)))
    Computable.fst base step.to₂).of_eq fun a => (key a.1 a.2 a.1 le_rfl).trans ?_)
  rw [Nat.sub_self, Nat.mul_zero, Function.iterate_zero_apply]

theorem eleven_functions_computability_conjunction : Computable b_times_b_plus_six_plus_one ∧ Computable logheight_one_bound.quadratic_growth_bound_height_bounds_and_growth_estimates ∧
    Computable dual_extension_main_theorem.large_bound_expr ∧ Computable bound_function_b_algebraic_height_bounds_5 ∧ Computable root_adjoining_and_growth_bounds.bound_function_b_root_adjoining_and_growth_bounds ∧
    Computable partial_derivatives_and_valuation_bounds.def_b_total_sq ∧ Computable minpoly_divisibility_and_trace_expansion.aux_total_bound_b ∧
    Computable bounded_growth_and_height_estimates.integral_bound_combined ∧ Computable four_times_factorial_cubed ∧ Computable bound_b_plus ∧ Computable cardinality_upper_bound_formula := by
  delta b_times_b_plus_six_plus_one logheight_one_bound.quadratic_growth_bound_height_bounds_and_growth_estimates dual_extension_main_theorem.large_bound_expr dual_extension_main_theorem.f_times_b_plus_g dual_extension_main_theorem.f_sq_plus_one_term
    dual_extension_main_theorem.f_plus_one_term dual_extension_main_theorem.f_double_plus_sq bound_function_b_algebraic_height_bounds_5 root_adjoining_and_growth_bounds.bound_function_b_root_adjoining_and_growth_bounds partial_derivatives_and_valuation_bounds.def_b_total_sq
    partial_derivatives_and_valuation_bounds.def_b_total partial_derivatives_and_valuation_bounds.def_b_plus partial_derivatives_and_valuation_bounds.def_b_squared
    partial_derivatives_and_valuation_bounds.b_param_definition minpoly_divisibility_and_trace_expansion.aux_total_bound_b minpoly_divisibility_and_trace_expansion.aux_double_poly_b
    minpoly_divisibility_and_trace_expansion.aux_poly_b bounded_growth_and_height_estimates.integral_bound_combined bounded_growth_and_height_estimates.integral_bound_det bounded_growth_and_height_estimates.integral_bound_aeval bounded_growth_and_height_estimates.integral_bound_deriv2
    bounded_growth_and_height_estimates.integral_bound_deriv four_times_factorial_cubed cardinality_upper_bound_formula bound_b_plus bound_b_bounding_functions_and_cardinality
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  repeat' first
    | with_reducible exact comp_same_degree_id
    | with_reducible exact computable_const_bound_expression_positivity _
    | with_reducible apply computable_add_bounded_height_framework
    | with_reducible apply computable_mul_bounded_height_framework
    | with_reducible apply computable_pow_bounded_height_framework
    | with_reducible apply computable_factorial_of_computable

theorem opaque_nat_sequence_computability : Computable composed_growth_bound_function := by
  obtain ⟨-, -, -, hP, hI, hE, hC, hF, hS, hN, -⟩ := eleven_functions_computability_conjunction
  have field : Computable (root_adjoining_and_growth_bounds.composed_bound_function_root_adjoining_and_growth_bounds bound_function_b_algebraic_height_bounds_5) := computable_add_bounded_height_framework ((computable_partial_sum_bounded_model_framework hP).comp hI) hI
  have values : Computable base_sequence_definition := hF.comp (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) comp_same_degree_id) (computable_const_bound_expression_positivity 1)) hS)
  have u₁ : Computable fun b => base_sequence_definition b + 2 * b + 2 := computable_add_bounded_height_framework (computable_add_bounded_height_framework values (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) comp_same_degree_id)) (computable_const_bound_expression_positivity 2)
  have sum_problem_instance_parameters := computable_add_bounded_height_framework (hF.comp u₁) u₁
  have family : Computable (partial_sums_and_smoothness_properties.nested_function_composition bounded_growth_and_height_estimates.integral_bound_combined base_sequence_definition) := computable_add_bounded_height_framework (hF.comp sum_problem_instance_parameters) sum_problem_instance_parameters
  have v₀ : Computable fun b : ℕ => 2 * (b * b + b) := computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) (computable_add_bounded_height_framework (computable_mul_bounded_height_framework comp_same_degree_id comp_same_degree_id) comp_same_degree_id)
  have v₁ := computable_add_bounded_height_framework (computable_add_bounded_height_framework comp_same_degree_id v₀) (computable_mul_bounded_height_framework comp_same_degree_id v₀)
  have v₂ := computable_add_bounded_height_framework (hC.comp v₁) v₁
  have v₃ : Computable fun b : ℕ => b + 1 := computable_add_bounded_height_framework comp_same_degree_id (computable_const_bound_expression_positivity 1)
  have rep : Computable (growth_bound_composition_algebraic_height_bounds_5 minpoly_divisibility_and_trace_expansion.aux_total_bound_b) :=
    computable_mul_bounded_height_framework v₃ (computable_mul_bounded_height_framework v₃ (computable_add_bounded_height_framework v₂ (computable_mul_bounded_height_framework comp_same_degree_id (hC.comp v₂))))
  have parts : Computable (total_cost_function (root_adjoining_and_growth_bounds.composed_bound_function_root_adjoining_and_growth_bounds bound_function_b_algebraic_height_bounds_5) partial_derivatives_and_valuation_bounds.def_b_total_sq
      minpoly_divisibility_and_trace_expansion.aux_total_bound_b) := computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework field hE) rep) values) family
  delta composed_growth_bound_function
  generalize total_cost_function (root_adjoining_and_growth_bounds.composed_bound_function_root_adjoining_and_growth_bounds bound_function_b_algebraic_height_bounds_5) partial_derivatives_and_valuation_bounds.def_b_total_sq
    minpoly_divisibility_and_trace_expansion.aux_total_bound_b = G at parts ⊢
  have step : Computable (shift_by_G G) := computable_add_bounded_height_framework comp_same_degree_id parts
  exact computable_add_bounded_height_framework (step.comp (computable_add_bounded_height_framework (step.comp (step.comp (step.comp step))) hN)) (computable_factorial_of_computable (computable_add_bounded_height_framework parts comp_same_degree_id))

theorem computable_binary_recursion_variant {sum_lo_sq_times : ℕ → ℕ} {geometric_bound_sequence : ℕ → ℕ → ℕ} (hk : Computable sum_lo_sq_times) (ht : Computable₂ geometric_bound_sequence) :
    Computable₂ (parametric_nat_function_with_doubled_step sum_lo_sq_times geometric_bound_sequence) := by
  obtain ⟨morphism_evaluation_at_points, hH, hD, -, -, -, -, -, -, -, hF⟩ := eleven_functions_computability_conjunction
  have hG : Computable (cumulative_sum_with_penalty dual_extension_main_theorem.large_bound_expr logheight_one_bound.quadratic_growth_bound_height_bounds_and_growth_estimates composed_growth_bound_function
      fun b => sum_lo_sq_times (cardinality_upper_bound_formula b)) :=
    computable_partial_sum_bounded_model_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework hD morphism_evaluation_at_points) hH) opaque_nat_sequence_computability) (hk.comp hF))
      (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 100) (computable_pow_bounded_height_framework (computable_add_bounded_height_framework comp_same_degree_id (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 5))))
  have hF₁ : Computable fun p : ℕ × ℕ => cardinality_upper_bound_formula p.1 := hF.comp Computable.fst
  have hT : Computable₂ fun b m => 2 * scaled_bound_bounded_model_framework_2 cardinality_upper_bound_formula geometric_bound_sequence b m :=
    Computable₂.mk (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) (computable_mul_bounded_height_framework (computable_add_bounded_height_framework (ht.comp hF₁ Computable.snd) (computable_const_bound_expression_positivity 1)) hF₁))
  have hb : Computable fun p : ℕ × ℕ => p.1 + 2 * p.2 + 5 :=
    computable_add_bounded_height_framework (computable_add_bounded_height_framework Computable.fst (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) Computable.snd)) (computable_const_bound_expression_positivity 5)
  exact Computable₂.mk ((computable_binary_recursion hG hT).comp Computable.fst hb)

theorem recursive_function_well_defined {sum_lo_sq_times : ℕ → ℕ} {geometric_bound_sequence : ℕ → ℕ → ℕ} (hV : minimal_structure_bound_holds sum_lo_sq_times geometric_bound_sequence) (hk : Computable sum_lo_sq_times)
    (ht : Computable₂ geometric_bound_sequence) : diophantine_approximation_height_bounds.exists_computable_bound_diophantine_approximation_height_bounds :=
  ⟨parametric_nat_function_with_doubled_step sum_lo_sq_times geometric_bound_sequence, computable_binary_recursion_variant hk ht, height_bound_via_parametric_nat_function hV⟩

end bounded_height_framework.height_bound_implications.bounded_model_framework
