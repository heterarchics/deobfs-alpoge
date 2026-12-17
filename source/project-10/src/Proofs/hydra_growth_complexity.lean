import Proofs.computable_height_bounds
import Proofs.diophantine_height_bound_2

namespace bounded_height_framework.height_bound_implications.hydra_growth_complexity_bounds
open diophantine_approximation_height_bounds bounded_height_framework.E.hydra_growth_complexity_bounds bounded_height_framework.E.witt_approximation_core bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization

theorem succ_le_tower_bound (S N : ℕ) : iterate_next_n S N + 1 ≤ (N + 1) ^ 2 ^ S := by
  induction S generalizing N with
  | zero => simp [iterate_next_n]
  | succ S ih =>
    rw [pow_succ' 2, pow_mul]
    exact (ih (next_n_formula N)).trans (Nat.pow_le_pow_left (by rw [next_n_formula]; nlinarith) _)

theorem group_bound (G c n : ℕ) : absolute_value_bound_for_integral_element G c n ≤ 2 * c * (G + 2) ^ n := by
  induction n with
  | zero => simp only [absolute_value_bound_for_integral_element, pow_zero]; omega
  | succ n ih =>
    rw [absolute_value_bound_for_integral_element, pow_succ]
    nlinarith [Nat.mul_le_mul_left (G + 1) ih, Nat.le_mul_of_pos_right (2 * c) (show 0 < (G + 2) ^ n by positivity)]

theorem hydra_succ_step (h y : ℕ) : sub_fin_succ (h + 1) y = sub_fin_succ h (2 ^ y) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [sub_fin_succ, ih, sub_fin_succ]

theorem hydra_monotone (h y c : ℕ) : sub_fin_succ h (y + c) ≤ sub_fin_succ (h + c) y := by
  induction c generalizing h with
  | zero => exact le_rfl
  | succ c ih =>
    rw [← add_assoc, ← add_assoc, add_right_comm h]
    exact ((tower_function_monotone_in_second_arg h Nat.lt_two_pow_self).trans (hydra_succ_step h _).ge).trans (ih _)

def hydra_step_property {α : Type} (s : α → ℕ) (j c : ℕ) (f : α → ℕ) : Prop :=
  ∀ h y x, 20 ≤ y → equiv_structure h y 0 (s x) → equiv_structure (h + j) y c (f x)

namespace hydra_step_property
variable {α : Type} {s f g : α → ℕ} {j j' c c' J C : ℕ}

theorem mono (h : hydra_step_property s j c f) (hj : j ≤ j') (hc : c ≤ c') : hydra_step_property s j' c' f := fun k y x hy hx => by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction i with
  | zero => exact (h k y x hy hx).mono hc
  | succ i ih => exact (ih (Nat.le_add_right _ _)).up
theorem weight_dominate (h : hydra_step_property s j c f) (hg : ∀ x, g x ≤ f x) : hydra_step_property s j c g := fun k y x hy hx =>
  (h k y x hy hx).weight_dominate (hg x)
theorem self : hydra_step_property s 0 0 s := fun _ _ _ _ hx => hx
theorem const (n : ℕ) : hydra_step_property s 0 n fun _ => n := fun _ _ _ _ _ =>
  tower_bound_of_single_exp ((Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le)
theorem add (hf : hydra_step_property s j c f) (hg : hydra_step_property s j' c' g) : hydra_step_property s (max j j') (max c c' + 2) fun x => f x + g x :=
  fun k y x hy hx => (hf.mono (le_max_left _ _) le_rfl k y x hy hx).add (hg.mono (le_max_right _ _) le_rfl k y x hy hx)
theorem mul (hf : hydra_step_property s j c f) (hg : hydra_step_property s j' c' g) : hydra_step_property s (max j j') (max c c' + 2) fun x => f x * g x :=
  fun k y x hy hx => (hf.mono (le_max_left _ _) le_rfl k y x hy hx).mul (hg.mono (le_max_right _ _) le_rfl k y x hy hx)
theorem iterate_closure {e : ℕ} (hf : hydra_step_property s j c f) : hydra_step_property s j (c + e) fun x => f x ^ e :=
  fun k y x hy hx => (hf k y x hy hx).pow e
theorem pow (hf : hydra_step_property s j c f) (hg : hydra_step_property s j' c' g) :
    hydra_step_property s (max (j - 1) j' + 1) (max c c' + 2) fun x => f x ^ g x := fun k y x hy hx =>
  equiv_structure.pow_step (hf.mono (j' := max (j - 1) j' + 1) (by omega) le_rfl k y x hy hx)
    (hg.mono (le_max_right _ _) le_rfl k y x hy hx)
theorem bound_factorial (hf : hydra_step_property s j c f) : hydra_step_property s (j + 1) (c + 2) fun x => (f x).factorial :=
  ((hf.pow hf).weight_dominate fun _ => Nat.factorial_le_pow _).mono (by omega) (by omega)
theorem sub_2 (hf : hydra_step_property s j c f) : hydra_step_property s j c fun x => f x - g x := hf.weight_dominate fun _ => Nat.sub_le _ _
theorem comp {β : Type} {t F : β → ℕ} {u : α → β} (hF : hydra_step_property t J C F) (hu : hydra_step_property s j c fun x => t (u x)) :
    hydra_step_property s (j + J) (c + C) fun x => F (u x) := fun k y x hy hx => by
  rw [← add_assoc]
  exact (hF _ _ _ (le_add_right hy) (hu k y x hy hx).shift_y).shift_y_back
theorem finsum_x {F : ℕ → ℕ} (hF : hydra_step_property (fun b => b) j c F) :
    hydra_step_property (fun b => b) j (max 3 c + 2) fun b => ∑ i ∈ Finset.range (b + 1), F i := fun k y b hy hb => by
  refine ((((self (s := fun b => b)).add (const 1)).mono j.zero_le le_rfl k y b hy hb).mul
    (b := 2 ^ 2 ^ sub_fin_succ (k + j) (y + c)) le_rfl).weight_dominate ?_
  exact (Finset.sum_le_card_nsmul _ _ _ fun i hi =>
    hF k y i hy (hb.weight_dominate (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))).trans (by rw [Finset.card_range, smul_eq_mul])
theorem bounded_absorb (hf : hydra_step_property s j c f) (hc : c ≤ 10 ^ 6) : hydra_step_property s (j + 1) 0 f := fun k y x hy hx => by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hy
  have : 20 + z + c ≤ 2 ^ (20 + z) := by
    have : z < 2 ^ z := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  exact (hf k _ x hy hx).trans ((tower_function_monotone_in_second_arg (k + j + 2) this).trans (hydra_succ_step (k + j + 2) _).ge)
theorem comp_id_closure {F : ℕ → ℕ} (hF : hydra_step_property (fun b => b) J C F) (hf : hydra_step_property s j c f) :
    hydra_step_property s (j + J) (c + C) fun x => F (f x) := hF.comp hf
theorem log2_closure (hf : hydra_step_property s j c f) : hydra_step_property s (j - 1) c fun x => Nat.log 2 (f x) := fun k y x hy hx =>
  (Nat.log_mono_right (hf.mono (j' := j - 1 + 1) (by omega) le_rfl k y x hy hx)).trans_eq (Nat.log_pow one_lt_two _)
theorem elim (hf : hydra_step_property s j c f) (hg : hydra_step_property s j' c' g) :
    hydra_step_property s (max j' (j + 2)) (max c c' + 10) fun x => iterate_next_n (f x) (g x) :=
  (((hg.add (const 1)).pow ((const 2).pow hf)).weight_dominate fun _ => (Nat.le_succ _).trans (succ_le_tower_bound _ _)).mono (by omega) (by omega)
theorem tensor_decomposition_full {u : α → ℕ} (hf : hydra_step_property s j c f) (hg : hydra_step_property s j' c' g) (hu : hydra_step_property s J C u) :
    hydra_step_property s (max (max j j') (J + 1)) (max (max c c') C + 10) fun x => absolute_value_bound_for_integral_element (f x) (g x) (u x) :=
  ((((const 2).mul hg).mul ((hf.add (const 2)).pow hu)).weight_dominate fun _ => group_bound _ _ _).mono (by omega) (by omega)
end hydra_step_property

section
open algebraic_height_bounds_4 algebraic_height_bounds_4.bounding_functions_and_cardinality bounded_model_framework

theorem base_functions_bounded_conjunction : hydra_step_property (fun b => b) 0 60 b_times_b_plus_six_plus_one ∧ hydra_step_property (fun b => b) 0 60 logheight_one_bound.quadratic_growth_bound_height_bounds_and_growth_estimates ∧
    hydra_step_property (fun b => b) 0 60 dual_extension_main_theorem.large_bound_expr ∧ hydra_step_property (fun b => b) 0 60 bound_function_b_algebraic_height_bounds_5 ∧
    hydra_step_property (fun b => b) 1 60 root_adjoining_and_growth_bounds.bound_function_b_root_adjoining_and_growth_bounds ∧ hydra_step_property (fun b => b) 1 60 partial_derivatives_and_valuation_bounds.def_b_total_sq ∧
    hydra_step_property (fun b => b) 0 60 minpoly_divisibility_and_trace_expansion.aux_total_bound_b ∧ hydra_step_property (fun b => b) 1 60 bounded_growth_and_height_estimates.integral_bound_combined ∧
    hydra_step_property (fun b => b) 1 60 four_times_factorial_cubed ∧ hydra_step_property (fun b => b) 1 60 bound_b_plus ∧ hydra_step_property (fun b => b) 1 60 cardinality_upper_bound_formula := by
  delta b_times_b_plus_six_plus_one logheight_one_bound.quadratic_growth_bound_height_bounds_and_growth_estimates dual_extension_main_theorem.large_bound_expr dual_extension_main_theorem.f_times_b_plus_g dual_extension_main_theorem.f_sq_plus_one_term
    dual_extension_main_theorem.f_plus_one_term dual_extension_main_theorem.f_double_plus_sq bound_function_b_algebraic_height_bounds_5 root_adjoining_and_growth_bounds.bound_function_b_root_adjoining_and_growth_bounds partial_derivatives_and_valuation_bounds.def_b_total_sq
    partial_derivatives_and_valuation_bounds.def_b_total partial_derivatives_and_valuation_bounds.def_b_plus partial_derivatives_and_valuation_bounds.def_b_squared
    partial_derivatives_and_valuation_bounds.b_param_definition minpoly_divisibility_and_trace_expansion.aux_total_bound_b minpoly_divisibility_and_trace_expansion.aux_double_poly_b
    minpoly_divisibility_and_trace_expansion.aux_poly_b bounded_growth_and_height_estimates.integral_bound_combined bounded_growth_and_height_estimates.integral_bound_det bounded_growth_and_height_estimates.integral_bound_aeval bounded_growth_and_height_estimates.integral_bound_deriv2
    bounded_growth_and_height_estimates.integral_bound_deriv four_times_factorial_cubed cardinality_upper_bound_formula bound_b_plus bound_b_bounding_functions_and_cardinality
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply hydra_step_property.mono
    case h =>
      repeat' with_reducible first
        | assumption | exact hydra_step_property.self | exact hydra_step_property.const _ | apply hydra_step_property.add | apply hydra_step_property.mul
        | apply hydra_step_property.iterate_closure | apply hydra_step_property.pow | apply hydra_step_property.bound_factorial | apply hydra_step_property.sub_2
    all_goals decide

open hydra_step_property in
theorem specific_function_complexity_bound : hydra_step_property (fun b => b) 20 2000 composed_growth_bound_function := by
  obtain ⟨-, -, -, hP, hI, hE, hC, hF, hS, hN, -⟩ := base_functions_bounded_conjunction
  have field : hydra_step_property (fun b => b) 1 200 (root_adjoining_and_growth_bounds.composed_bound_function_root_adjoining_and_growth_bounds bound_function_b_algebraic_height_bounds_5) :=
    ((hP.finsum_x.comp hI).add hI).mono (by decide) (by decide)
  have values : hydra_step_property (fun b => b) 2 130 base_sequence_definition :=
    (hF.comp ((((const 2).mul self).add (const 1)).add hS)).mono (by decide) (by decide)
  have u₁ := (values.add ((const 2).mul self)).add (const 2)
  have sum_problem_instance_parameters := (hF.comp u₁).add u₁
  have family : hydra_step_property (fun b => b) 4 300 (partial_sums_and_smoothness_properties.nested_function_composition bounded_growth_and_height_estimates.integral_bound_combined base_sequence_definition) :=
    ((hF.comp sum_problem_instance_parameters).add sum_problem_instance_parameters).mono (by decide) (by decide)
  have v₀ := (const (s := fun b : ℕ => b) 2).mul ((self.mul self).add self)
  have v₁ := (self.add v₀).add (self.mul v₀)
  have v₂ := (hC.comp v₁).add v₁
  have v₃ := (self (s := fun b : ℕ => b)).add (const 1)
  have rep : hydra_step_property (fun b => b) 0 200 (growth_bound_composition_algebraic_height_bounds_5 minpoly_divisibility_and_trace_expansion.aux_total_bound_b) :=
    (v₃.mul (v₃.mul (v₂.add (self.mul (hC.comp v₂))))).mono (by decide) (by decide)
  have parts : hydra_step_property (fun b => b) 4 310 (total_cost_function (root_adjoining_and_growth_bounds.composed_bound_function_root_adjoining_and_growth_bounds bound_function_b_algebraic_height_bounds_5)
      partial_derivatives_and_valuation_bounds.def_b_total_sq minpoly_divisibility_and_trace_expansion.aux_total_bound_b) :=
    ((((field.add hE).add rep).add values).add family).mono (by decide) (by decide)
  delta composed_growth_bound_function
  generalize total_cost_function (root_adjoining_and_growth_bounds.composed_bound_function_root_adjoining_and_growth_bounds bound_function_b_algebraic_height_bounds_5) partial_derivatives_and_valuation_bounds.def_b_total_sq
    minpoly_divisibility_and_trace_expansion.aux_total_bound_b = G at parts ⊢
  have step : hydra_step_property (fun b => b) 4 312 (shift_by_G G) := self.add parts
  exact ((step.comp ((step.comp (step.comp (step.comp step))).add hN)).add (parts.add self).bound_factorial).mono
    (by decide) (by decide)

open hydra_step_property in
theorem iterated_bound_hydra_growth_complexity_bounds {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (hG : hydra_step_property (fun b => b) 20 3000 G)
    (hT : hydra_step_property (fun p : ℕ × ℕ => p.1 + p.2) 15 3000 fun p => T p.1 p.2) (s : ℕ) :
    hydra_step_property (fun b => b) (96 * s + 21) 0 (iterated_growth_function_algebraic_height_bounds_5 G T s) := by
  induction s with
  | zero => exact hG.bounded_absorb (by norm_num)
  | succ s ih =>
    have r : hydra_step_property (fun b => b) _ _ fun b => iterated_growth_function_algebraic_height_bounds_5 G T s (G^[4] b) :=
      ih.comp (hG.comp (hG.comp (hG.comp hG)))
    have t := hT.comp (u := fun b => (G b, 2 * iterated_growth_function_algebraic_height_bounds_5 G T s (G^[4] b))) (hG.add ((const 2).mul r))
    exact (((t.add ((const 4).mul r)).add ((const 2).mul (hG.comp hG))).bounded_absorb (by norm_num)).mono (by omega) le_rfl
end

open bounded_model_framework Loc Loc.filtration_structure_local_embedding_approximation Loc.field_extension_data Loc.discriminant_charpoly_lift derivation_on_polynomial_ring filtered_submodule_main_theorem filtered_submodule_main_theorem.matrix_construction_exists subalgebra_extension_existence diophantine_degree_bounds in
theorem concrete_instances : hydra_step_property (fun b => b) 2 50 (apply_to_g iterate_next_n) ∧
    (hydra_step_property (fun p : ℕ × ℕ => p.1 + p.2) 3 120 fun p => scaled_bound_bounded_model_framework_3 iterate_next_n p.1 p.2) ∧ hydra_step_property (fun b => b) 0 55 expanded_bound_g ∧
    hydra_step_property (fun b => b) 2 255 unary_bound_composition ∧ hydra_step_property (fun b => b) 2 2150 (ghost_bound_expression def_binary_op) := by
  have step : ∀ (j c : ℕ) {F F' : ℕ → ℕ} {P : Prop}, (∀ g, F g = F' g) → hydra_step_property (fun b => b) j c F' →
      (hydra_step_property (fun b => b) j c F → P) → P := fun _ _ _ _ _ e h k => k (h.weight_dominate fun g => (e g).le)
  have f : hydra_step_property (fun p : ℕ × ℕ => p.1 + p.2) 0 0 fun p => p.1 := hydra_step_property.self.weight_dominate fun _ => Nat.le_add_right _ _
  have g : hydra_step_property (fun p : ℕ × ℕ => p.1 + p.2) 0 0 fun p => p.2 := hydra_step_property.self.weight_dominate fun _ => Nat.le_add_left _ _
  refine step 0 10 (aux_bound_one.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 20 (aux_bound_two.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 40 (bound_step_1.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 70 (bound_step_2.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 75 (bound_step_3.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 70 (bound_step_4.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 90 (bound_step_5.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 100 (bound_step_6.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 135 (bound_step_7.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 160 (final_degree_bound_discriminant_charpoly_lift.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 30 (auxiliary_bound_at_G.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 50 (explicit_error_bound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 60 (global_height_constant_def.eq_1 explicit_error_bound) ?_ fun _ => ?_
  rotate_left
  refine step 1 65 (global_degree_constant_def.eq_1 explicit_error_bound) ?_ fun _ => ?_
  rotate_left
  refine step 1 50 (auxiliary_count_formula.eq_1 explicit_bound_formula_teichmuller_lift_bounds) ?_ fun _ => ?_
  rotate_left
  refine step 2 225 (ceiling_bound_formula.eq_1 explicit_bound_formula_teichmuller_lift_bounds final_degree_bound_discriminant_charpoly_lift) ?_ fun _ => ?_
  rotate_left
  refine step 2 235 (composite_step_bound.eq_1 explicit_bound_formula_teichmuller_lift_bounds (global_height_constant_def explicit_error_bound) (global_degree_constant_def explicit_error_bound) final_degree_bound_discriminant_charpoly_lift) ?_ fun _ => ?_
  rotate_left
  refine step 2 255 (total_bound_formula.eq_1 explicit_bound_formula_teichmuller_lift_bounds (global_height_constant_def explicit_error_bound) (global_degree_constant_def explicit_error_bound) final_degree_bound_discriminant_charpoly_lift) ?_ fun _ => ?_
  rotate_left
  refine step 0 10 (two_g_sq_plus_one.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 25 (g_times_expansion.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 2 50 (apply_to_g.eq_1 iterate_next_n) ?_ fun _ => ?_
  rotate_left
  refine step 0 45 (def_total_weight.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 40 (degree_bound_g.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 55 (expanded_bound_g.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 15 (degree_bound_formula_diophantine_degree_bounds_3.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 2020 (bit_length_double_factorial_bound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 20 (auxiliary_polynomial_b.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 2030 (def_diophantine_degree_bounds_2.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 2050 (def_diophantine_degree_bounds_3.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 2065 (def_diophantine_degree_bounds_4.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 2 2100 (def_diophantine_degree_bounds_5.eq_1 def_binary_op) ?_ fun _ => ?_
  rotate_left
  refine step 2 2115 (error_term_def.eq_1 def_binary_op) ?_ fun _ => ?_
  rotate_left
  refine step 2 2115 (def_diophantine_degree_bounds_7.eq_1 def_binary_op) ?_ fun _ => ?_
  rotate_left
  refine step 2 2150 (ghost_bound_expression.eq_1 def_binary_op) ?_ fun _ => ?_
  rotate_left
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try delta scaled_bound_bounded_model_framework_3 helper_bound_kappa_g_m composite_bound_kappa_g dimension_formula_filtered_submodule_main_theorem factorial_plus_M param_M_m_formula product_formula_nktheta squared_k_product_formula expanded_product_formula double_k_product_formula linear_theta_k_formula
    try delta unary_bound_composition house_exp_exponent_formula aux_degree_bound_delta_k degree_bound_formula_local_embedding_approximation degree_formula_local_embedding_approximation degree_bound_formula_filtered_submodule_main_theorem witt_frobenius_coefficient_filter.bound bit_length_bound degree_bound_formula_diophantine_degree_bounds_2
    apply hydra_step_property.mono
    case h =>
      repeat' with_reducible first
        | assumption | exact hydra_step_property.self | exact hydra_step_property.const _ | apply hydra_step_property.add | apply hydra_step_property.mul
        | apply hydra_step_property.iterate_closure | apply hydra_step_property.pow | apply hydra_step_property.bound_factorial | apply hydra_step_property.log2_closure | apply hydra_step_property.elim
        | apply hydra_step_property.tensor_decomposition_full | (apply hydra_step_property.comp_id_closure; assumption) | delta def_binary_op degree_param_formula explicit_bound_formula_teichmuller_lift_bounds
    all_goals decide

open hydra_step_property in
theorem additive_combination_hydra_growth_complexity_bounds {z : ℕ → ℕ} {T : ℕ → ℕ → ℕ} {j c J C : ℕ} (hz : hydra_step_property (fun b => b) j c z)
    (hT : hydra_step_property (fun p : ℕ × ℕ => p.1 + p.2) J C fun p => T p.1 p.2) :
    hydra_step_property (fun p : ℕ × ℕ => p.1 + p.2) (j + J) (c + C + 6) fun p => bounded_model_framework.scaled_bound_bounded_model_framework_2 z T p.1 p.2 := by
  have f := hz.comp (self.weight_dominate fun p : ℕ × ℕ => Nat.le_add_right p.1 p.2)
  have t := hT.comp (u := fun p : ℕ × ℕ => (z p.1, p.2)) (f.add (self.weight_dominate fun p => Nat.le_add_left p.2 p.1))
  exact ((t.add (const 1)).mul f).mono (by omega) (by omega)

open hydra_step_property bounded_model_framework in
theorem upper_bound_hydra_growth_complexity_bounds (d n : ℕ) : combined_bound_function_height_bound_implications d n ≤ sub_fin_succ (100 * (d + 1)) (d + n) := by
  obtain ⟨morphism_evaluation_at_points, hH, hD, -, -, -, -, -, -, -, hF⟩ := base_functions_bounded_conjunction
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := concrete_instances
  have hB : hydra_step_property (fun b => b) 6 130 E.e_base_sequence := fun _ _ _ hy hx => bound_tower_function_bounds_4 hy hx
  have hK : hydra_step_property (fun b => b) 6 2510 (auxiliary_unary_composition_bound def_binary_op unary_bound_composition) := by
    delta auxiliary_unary_composition_bound Function.comp
    exact h₀.comp_id_closure (h₂.comp_id_closure (h₃.comp_id_closure h₄))
  have hG := (((((hD.add morphism_evaluation_at_points).add hH).add specific_function_complexity_bound).add (hK.comp hF)).add
    ((const 100).mul (iterate_closure (e := 5) (self.add (const 1))))).finsum_x
  have hT := (const 2).mul (additive_combination_hydra_growth_complexity_bounds hF (additive_combination_hydra_growth_complexity_bounds h₄ (additive_combination_hydra_growth_complexity_bounds h₃ (additive_combination_hydra_growth_complexity_bounds h₂
    (T := fun g m => (E.e_base_sequence (scaled_bound_bounded_model_framework_3 iterate_next_n g m) + 1) * scaled_bound_bounded_model_framework_3 iterate_next_n g m) (((hB.comp_id_closure h₁).add (const 1)).mul h₁)))))
  have h := iterated_bound_hydra_growth_complexity_bounds (T := fun b m => 2 * scaled_bound_bounded_model_framework_2 cardinality_upper_bound_formula (auxiliary_binary_bound_function E.e_base_sequence def_binary_op unary_bound_composition) b m)
    (hG.mono (by decide) (by decide)) (hT.mono (by decide) (by decide)) d 0 (d + n + 20) (d + 2 * n + 5) (by omega)
    (tower_bound_of_single_exp (a := d + 2 * n + 5) (by
      have : d + n < 2 ^ (d + n) := Nat.lt_two_pow_self
      rw [add_zero, pow_add]
      omega))
  have e : 100 * (d + 1) = 0 + (96 * d + 21) + 2 + (4 * d + 77) := by ring
  rw [e]
  exact (le_trans h (tower_function_monotone_in_second_arg (0 + (96 * d + 21) + 2) (by omega))).trans (hydra_monotone _ _ _)

end bounded_height_framework.height_bound_implications.hydra_growth_complexity_bounds

theorem bounded_height_framework.height_bound_implications.from_3 : diophantine_approximation_height_bounds.diophantine_approximation_height_bound_diophantine_approximation_height_bounds := fun d n F _ _ hF x h0 h1 =>
  (height_bound_property_holds_for_combined_bound d n F hF x h0 h1).trans (add_le_add le_rfl (Nat.cast_le.2 (hydra_growth_complexity_bounds.upper_bound_hydra_growth_complexity_bounds d n)))
