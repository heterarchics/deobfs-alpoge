module
public import Proofs.bounded_integral_presentation
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

namespace bounded_height_framework.bounded_integral_presentation
open bounded_height_framework.V.algebraic_independence_bounding

def tower_double_exp_bounded_integral_presentation : ℕ → ℕ := fun b => (b + 2) ^ (b + 2)

theorem tower_double_exp_satisfies_derivation_bound : good_function_structure_probabilistic_independence_bounds tower_double_exp_bounded_integral_presentation :=
  ⟨fun a b h => (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)),
    fun _ => le_rfl⟩

theorem tower_double_exp_computable : Computable tower_double_exp_bounded_integral_presentation := by
  have house_pow_le_pow_house : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have bound_add_diophantine_approximation_bounds_7 : Primrec fun b : ℕ => b + 2 := Primrec.nat_add.comp Primrec.id (Primrec.const 2)
  exact (house_pow_le_pow_house.comp bound_add_diophantine_approximation_bounds_7 bound_add_diophantine_approximation_bounds_7).to_comp

theorem iterated_exp_growth_computable (h : computability_preservation_algebraic_independence_bounding) : Computable iterated_exp_growth := by
  have hi : ∀ i, Computable (iterated_99_composition^[i] tower_double_exp_bounded_integral_presentation) := fun i => by
    induction i with
    | zero => exact tower_double_exp_computable
    | succ i ih => rw [Function.iterate_succ_apply']; exact h _ ih
  exact hi 6

theorem iterated_exp_growth_decomposition : iterated_exp_growth = iterated_99_composition (iterated_99_composition (iterated_99_composition^[4] tower_double_exp_bounded_integral_presentation)) := by
  change iterated_99_composition^[4 + 1 + 1] tower_double_exp_bounded_integral_presentation = _
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']

theorem iterate_ack_bound_algebraic_independence_bounding (m n b : ℕ) : (ack m)^[n] b ≤ ack (m + 1) (n + b) := by
  induction n with
  | zero => simpa using (lt_ack_right _ _).le
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.add_right_comm, ack_succ_succ]
    exact ack_mono_right m ih

theorem ack_lower_bound_exp {m : ℕ} (hm : 3 ≤ m) (x : ℕ) : 8 * 2 ^ x ≤ ack m x + 3 := by
  have h := ack_mono_left x hm
  have h₀ : 0 < 2 ^ x := Nat.two_pow_pos x
  simp only [ack_three, pow_add] at h
  omega

theorem iterate_bound_for_dominated_function {G : ℕ → ℕ} {m : ℕ} (hm : 4 ≤ m) (hG : ∀ b, G b ≤ (ack m)^[5] b) (b : ℕ) :
    iterated_99_composition G b ≤ (ack (m + 1))^[5] b := by
  have iter : ∀ n, G^[n] b ≤ ack (m + 1) (5 * n + b) := fun n => by
    refine le_trans (((ack_mono_right m).iterate 5).le_iterate_of_le hG n b) ?_
    rw [← Function.iterate_mul]
    exact iterate_ack_bound_algebraic_independence_bounding m _ b
  have mono := ack_mono_right (m + 1)
  have h₁ : b + 6 ≤ ack (m + 1) b := by have := add_add_one_le_ack (m + 1) b; omega
  have h₂ : 5 * 99 + b ≤ ack (m + 1) (ack (m + 1) b) := by
    have h₃ := ack_lower_bound_exp (m := m + 1) (by omega) (b + 6)
    have h₄ : b < 2 ^ b := Nat.lt_two_pow_self
    have h₅ := mono h₁
    rw [pow_add] at h₃
    omega
  have h₆ := (iter 99).trans (mono h₂)
  have h₇ : b ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) b)) :=
    le_trans (by omega) (lt_ack_right (m + 1) (ack (m + 1) (ack (m + 1) b))).le
  refine (iter _).trans (mono ?_)
  change _ ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) (ack (m + 1) b)))
  generalize ack (m + 1) (ack (m + 1) (ack (m + 1) b)) = M at h₆ h₇ ⊢
  have h₈ := ack_lower_bound_exp (m := m + 1) (by omega) M
  have h₉ : M < 2 ^ M := Nat.lt_two_pow_self
  omega

theorem iterate_iterate_ack_bound {G : ℕ → ℕ} (hG : ∀ b, G b ≤ (ack 4)^[5] b) (i b : ℕ) : iterated_99_composition^[i] G b ≤ (ack (4 + i))^[5] b := by
  induction i generalizing b with
  | zero => exact hG b
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact iterate_bound_for_dominated_function (by omega) ih b

theorem ackermann_3_closed_form (n : ℕ) : ack 3 n + 3 = 2 ^ (n + 3) := by
  have h : 2 ^ 3 ≤ 2 ^ (n + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [ack_three]
  norm_num at h
  omega

theorem tower_double_exp_ackermann_4_bound (b : ℕ) : tower_double_exp_bounded_integral_presentation b ≤ (ack 4)^[5] b := by
  have hx : b + 2 < 2 ^ (b + 2) := Nat.lt_two_pow_self
  have h₁ : tower_double_exp_bounded_integral_presentation b ≤ 2 ^ 2 ^ (2 * b + 4) :=
    calc (b + 2) ^ (b + 2) ≤ (2 ^ (b + 2)) ^ (b + 2) := Nat.pow_le_pow_left hx.le _
      _ = 2 ^ ((b + 2) * (b + 2)) := by rw [← pow_mul]
      _ ≤ 2 ^ 2 ^ (2 * b + 4) := Nat.pow_le_pow_right (by norm_num) <|
        calc (b + 2) * (b + 2) ≤ 2 ^ (b + 2) * 2 ^ (b + 2) := Nat.mul_le_mul hx.le hx.le
          _ = 2 ^ (2 * b + 4) := by rw [← pow_add]; ring_nf
  have h₂ : 2 ^ 2 ^ (2 * b + 4) = ack 3 (ack 3 (2 * b + 1)) + 3 := by
    rw [ackermann_3_closed_form, ackermann_3_closed_form]
  have h₃ : ack 3 (ack 3 (2 * b + 1)) ≤ ack 4 (2 * b + 3) := by
    have h := iterate_ack_bound_algebraic_independence_bounding 3 2 (2 * b + 1)
    rw [show 2 + (2 * b + 1) = 2 * b + 3 by ring] at h
    exact h
  have h₄ : ack 4 (2 * b + 3) + 3 ≤ ack 4 (2 * b + 4) := by
    have h : ack 4 (2 * b + 4) = ack 3 (ack 4 (2 * b + 3)) := ack_succ_succ 3 (2 * b + 3)
    have h' := add_add_one_le_ack 3 (ack 4 (2 * b + 3))
    omega
  have h₅ : 2 * b + 4 ≤ ack 4 b := by
    have h := ackermann_3_closed_form b
    have h' : ack 3 b ≤ ack 4 b := ack_mono_left b (by norm_num)
    have hb : b < 2 ^ b := Nat.lt_two_pow_self
    have e : 2 ^ (b + 3) = 2 ^ b * 8 := by rw [pow_add]; norm_num
    omega
  have h₆ : ack 4 (ack 4 b) ≤ (ack 4)^[5] b :=
    calc ack 4 (ack 4 b) = (ack 4)^[2] b := rfl
      _ ≤ (ack 4)^[2] ((ack 4)^[3] b) :=
        (ack_mono_right 4).iterate 2 (Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 4 x).le) 3 b)
      _ = (ack 4)^[5] b := by rw [← Function.iterate_add_apply]
  have h₇ := ack_mono_right 4 h₅
  omega

theorem iterated_exp_growth_ackermann_bound (g : ℕ) : iterated_exp_growth g ≤ ack 11 (g + 5) := by
  rw [Nat.add_comm]
  exact (iterate_iterate_ack_bound tower_double_exp_ackermann_4_bound 6 g).trans (iterate_ack_bound_algebraic_independence_bounding 10 5 g)

theorem hypotheses_imply_conclusion (degree_preserving_coord_change_instance : degree_preserving_coord_change) (polynomial_division_by_leading_coefficient : mv_poly_division_remainder) (adjoint_diagonalization_restatement : adjoint_diagonalization)
    (trivial_implication_chain_of_four_props : four_hypotheses_imply_degree_bound_step) (single_implication_prop : degree_step_implies_field_nullstellensatz) (forall_lift_implies_property_result : level_relation_implies_bound_monotonicity)
    (lift_preserves_field_property_bounded_integral_presentation : nullstellensatz_lift_preserves_field_property) (lift_preserves_opaque_field_property : lift_preserves_field_to_opaque) (lift_preserves_opaque_property_bounded_integral_presentation_2 : lift_preserves_field_and_opaque_to)
    (lift_preserves_opaque_property_bounded_integral_presentation_4 : lift_preserves_to_under_hypothesis_bounded_integral_presentation_2) (opaque_property_lift_transfer : lift_preserves_to_bounded_integral_presentation_2) (derivation_adjustment_main_result : implies_derivation_adjustment) (lift_preserves_opaque_property_main : lift_preserves_to_bounded_integral_presentation_3)
    (prop_h_instance_bounded_integral_presentation : lift_preserves_and_to) (lift_preserves_opaque_property_bounded_integral_presentation_3 : lift_preserves_to_under_hypothesis_bounded_integral_presentation_4) (trivial_instance_height_bound_to_roth : height_bound_to_roth)
    (lift_preserves_main_result_trivially : prop_forall_n_implies) (main_result_65 : lift_preserves_bounded_integral_presentation_2) (main_lift_preservation_result_bounded_integral_presentation : lift_preserves_bounded_integral_presentation_3)
    (lift_preserves_bounded_linear_property_bounded_integral_presentation : lift_preserves_bounded_integral_presentation_4) (main_result_78 : localization_and_integral_closure) (lift_preserves_smoothness_transfer_instance : lift_preserves_bounded_integral_presentation_6)
    (lift_preserves_irreducibility_transfer_instance : lift_preserves_bounded_integral_presentation_7) (lift_preserves_structural_properties : lift_preserves_bounded_integral_presentation_8) (trace_divisibility_criterion_bounded_integral_presentation_2 : trace_divisibility_criterion_bounded_integral_presentation_3)
    (integral_closure_extension_exists : integral_closure_extension_bounded_integral_presentation) (descending_module_chain_holds : descending_module_chain) (lift_preserves_integral_bound : lift_preserves_conditional)
    (triple_preserves_conditional_holds : triple_preserves_conditional) (trivial_main_statement : lift_preserves_independence_bounded_integral_presentation) (lift_preserves_adjoin_property_public : lift_preserves_adjoin_property)
    (lift_preserves_polynomial_height_bound : lift_preserves_polynomial_bound_bounded_integral_presentation) (size : ∀ G G', level_relation 3 G G' → size_bound_class.entropy_admissibility G')
    (main_result_instance_algebraic_independence_bounding : size_bound_class.lift_preserves_prop_o) (computability_preservation_under_iteration_ring_localization_derivation : computability_preservation_algebraic_independence_bounding) : combined_conclusion_height_bound_roth_theorem := by
  have h_nullstellensatz_bound : field_matrix_nullstellensatz_bound := single_implication_prop (trivial_implication_chain_of_four_props degree_preserving_coord_change_instance polynomial_division_by_leading_coefficient adjoint_diagonalization_restatement)
  have h₀ : good_function_structure_probabilistic_independence_bounds tower_double_exp_bounded_integral_presentation := tower_double_exp_satisfies_derivation_bound
  have key : ∀ S, good_function_structure_probabilistic_independence_bounds S → lift_chain_structure S approximation_condition_weighted_triple_approximation → lift_chain_structure S subst_degree_bounds → lift_chain_structure S bounded_integer_combination_independence →
      lift_chain_structure (iterated_99_composition (iterated_99_composition S)) fun G => approximation_condition_weighted_triple_approximation G ∧ diophantine_height_bounds G ∧ conjunction_of_six_properties_bounded_integral_presentation G := by
    intro S hS sizes degrees h_extra_12
    have step : ∀ {Q : (ℕ → ℕ) → Prop} (i : ℕ), (∀ G', Lift (S^[99 ^ i]) G' → Q G') →
        lift_chain_structure (S^[99 ^ (i + 1)]) Q := fun i h G' hG' => h G' (hS.lift_from_iterate_dominates i hG')
    have mk_valuation_data_entropy_decomposition_determinant : ∀ {A : (ℕ → ℕ) → Prop} {j : ℕ} (i : ℕ), lift_chain_structure (S^[99 ^ j]) A → j ≤ i → A (S^[99 ^ i]) :=
      fun i h hji => h _ fun b => hS.iterate_monotone_exponent hji b
    have up : ∀ {A : (ℕ → ℕ) → Prop} {j : ℕ} (i : ℕ), lift_chain_structure (S^[99 ^ j]) A → j ≤ i → lift_chain_structure (S^[99 ^ i]) A :=
      fun i h hji G hG => h G fun b => (hS.iterate_monotone_exponent hji b).trans (hG b)
    have lift_chain_prop : lift_chain_structure (S^[99 ^ 0]) approximation_condition_weighted_triple_approximation := fun G hG => sizes G fun b => by simpa using hG b
    have lift_chain_degrees : lift_chain_structure (S^[99 ^ 0]) subst_degree_bounds := fun G hG => degrees G fun b => by simpa using hG b
    have lift_chain_struct : lift_chain_structure (S^[99 ^ 0]) bounded_integer_combination_independence := fun G hG =>
      h_extra_12 G fun b => by simpa using hG b
    have h_lift_chain : lift_chain_structure (S^[99 ^ 1]) fun G => nullstellensatz_with_parametric_property G fun Λ _ => IsField Λ :=
      step 0 fun G' h => lift_preserves_field_property_bounded_integral_presentation h_nullstellensatz_bound _ G' h (mk_valuation_data_entropy_decomposition_determinant 0 lift_chain_degrees le_rfl)
    have solve : lift_chain_structure (S^[99 ^ 1]) rational_solvability_integral_bound :=
      step 0 fun G' h => lift_preserves_opaque_property_bounded_integral_presentation_4 h_nullstellensatz_bound _ G' h (mk_valuation_data_entropy_decomposition_determinant 0 lift_chain_degrees le_rfl)
    have saturation : lift_chain_structure (S^[99 ^ 1]) bounded_ideal_membership_degree :=
      step 0 fun G' h => derivation_adjustment_main_result h_nullstellensatz_bound _ G' h (mk_valuation_data_entropy_decomposition_determinant 0 lift_chain_degrees le_rfl)
    have lift_chain_instance : lift_chain_structure (S^[99 ^ 1]) bounded_integer_coefficient_reduction :=
      step 0 fun G' h => lift_preserves_opaque_property_bounded_integral_presentation_3 h_nullstellensatz_bound _ G' h (mk_valuation_data_entropy_decomposition_determinant 0 lift_chain_degrees le_rfl)
    have lift_chain_step_2 : lift_chain_structure (S^[99 ^ 1]) bounded_integer_combination_adjoin := step 0 fun G' h =>
      lift_preserves_adjoin_property_public _ G' h (mk_valuation_data_entropy_decomposition_determinant 0 lift_chain_prop le_rfl).1.2.1 (mk_valuation_data_entropy_decomposition_determinant 0 lift_chain_prop le_rfl).1.2.2.2.1
    have h_lift_chain_2 : lift_chain_structure (S^[99 ^ 1]) polynomial_height_bound_bounded_integral_presentation := step 0 fun G' h => lift_preserves_polynomial_height_bound _ G' h
    have base_case_theorem_holds : lift_chain_structure (S^[99 ^ 2]) existence_of_special_polynomials := step 1 fun G' h =>
      lift_preserves_main_result_trivially _ G' h (mk_valuation_data_entropy_decomposition_determinant 1 lift_chain_prop (by norm_num)) (mk_valuation_data_entropy_decomposition_determinant 1 lift_chain_struct (by norm_num))
        (mk_valuation_data_entropy_decomposition_determinant 1 lift_chain_step_2 le_rfl) (mk_valuation_data_entropy_decomposition_determinant 1 h_lift_chain_2 le_rfl)
    have variable_inclusion_map_substitution_polynomial_construction : lift_chain_structure (S^[99 ^ 1]) matrix_equivalence :=
      step 0 fun G' h => main_lift_preservation_result_bounded_integral_presentation _ G' h (mk_valuation_data_entropy_decomposition_determinant 0 lift_chain_prop le_rfl)
    have field_extension_is_torsion_free : lift_chain_structure (S^[99 ^ 2]) matrix_solvability_power_of_factorial :=
      step 1 fun G' h => lift_preserves_opaque_field_property _ G' h (mk_valuation_data_entropy_decomposition_determinant 1 h_lift_chain le_rfl)
    have factorial_from_nonvanishing : lift_chain_structure (S^[99 ^ 2]) factorial_in_ideal_from_nonvanishing := step 1 fun G' h => opaque_property_lift_transfer _ G' h (mk_valuation_data_entropy_decomposition_determinant 1 solve le_rfl)
    have syzygies : lift_chain_structure (S^[99 ^ 3]) nullstellensatz_trivial_property :=
      step 2 fun G' h => lift_preserves_opaque_property_bounded_integral_presentation_2 _ G' h (mk_valuation_data_entropy_decomposition_determinant 2 h_lift_chain (by norm_num)) (mk_valuation_data_entropy_decomposition_determinant 2 field_extension_is_torsion_free le_rfl)
    have lift_chain_irreducible : lift_chain_structure (S^[99 ^ 3]) irreducibility_transfer :=
      step 2 fun G' h => lift_preserves_irreducibility_transfer_instance _ G' h (mk_valuation_data_entropy_decomposition_determinant 2 factorial_from_nonvanishing le_rfl)
    have h_lift_chain_5 : lift_chain_structure (S^[99 ^ 4]) matrix_ideal_membership_lifting :=
      step 3 fun G' h => lift_preserves_opaque_property_main _ G' h (mk_valuation_data_entropy_decomposition_determinant 3 syzygies le_rfl)
    have regular : lift_chain_structure (S^[99 ^ 5]) place_good_condition :=
      step 4 fun G' h => prop_h_instance_bounded_integral_presentation _ G' h (mk_valuation_data_entropy_decomposition_determinant 4 h_lift_chain_5 le_rfl) (mk_valuation_data_entropy_decomposition_determinant 4 solve (by norm_num))
    have mk_coordinate_ring_data : lift_chain_structure (S^[99 ^ 5]) affine_cover_data_matrix_quadratic_forms := step 4 fun G' h => trivial_instance_height_bound_to_roth _ G' h (mk_valuation_data_entropy_decomposition_determinant 4 h_lift_chain_5 le_rfl)
    have linear : lift_chain_structure (S^[99 ^ 5]) diophantine_height_bounds := fun G hG =>
      ⟨up 5 syzygies (by norm_num) G hG, up 5 field_extension_is_torsion_free (by norm_num) G hG, up 5 solve (by norm_num) G hG,
        up 5 factorial_from_nonvanishing (by norm_num) G hG, up 5 saturation (by norm_num) G hG, up 5 h_lift_chain_5 (by norm_num) G hG,
        regular G hG, up 5 lift_chain_instance (by norm_num) G hG, mk_coordinate_ring_data G hG⟩
    have relations : lift_chain_structure (S^[99 ^ 6]) additive_pair_structure :=
      step 5 fun G' h => main_result_65 _ G' h (mk_valuation_data_entropy_decomposition_determinant 5 linear le_rfl) (mk_valuation_data_entropy_decomposition_determinant 5 base_case_theorem_holds (by norm_num))
    have good_pair_to_element : lift_chain_structure (S^[99 ^ 7]) full_equivalence_data := step 6 fun G' h =>
      lift_preserves_bounded_linear_property_bounded_integral_presentation _ G' h (mk_valuation_data_entropy_decomposition_determinant 6 linear (by norm_num)) (mk_valuation_data_entropy_decomposition_determinant 6 relations le_rfl) (mk_valuation_data_entropy_decomposition_determinant 6 variable_inclusion_map_substitution_polynomial_construction (by norm_num))
    have kernel : lift_chain_structure (S^[99 ^ 7]) module_generation := step 6 fun G' h =>
      main_result_78 _ G' h (mk_valuation_data_entropy_decomposition_determinant 6 linear (by norm_num)) (mk_valuation_data_entropy_decomposition_determinant 6 relations le_rfl) (mk_valuation_data_entropy_decomposition_determinant 6 variable_inclusion_map_substitution_polynomial_construction (by norm_num))
    have h_lift_chain_4 : lift_chain_structure (S^[99 ^ 7]) smoothness_transfer_bounded_integral_presentation := step 6 fun G' h =>
      lift_preserves_smoothness_transfer_instance _ G' h (mk_valuation_data_entropy_decomposition_determinant 6 linear (by norm_num)) (mk_valuation_data_entropy_decomposition_determinant 6 relations le_rfl)
    have h_lift_chain_3 : lift_chain_structure (S^[99 ^ 8]) prime_ideal_transfer_bounded_integral_presentation := step 7 fun G' h =>
      lift_preserves_structural_properties _ G' h (mk_valuation_data_entropy_decomposition_determinant 7 lift_chain_prop (by norm_num)) (mk_valuation_data_entropy_decomposition_determinant 7 linear (by norm_num))
        (mk_valuation_data_entropy_decomposition_determinant 7 base_case_theorem_holds (by norm_num)) (mk_valuation_data_entropy_decomposition_determinant 7 relations (by norm_num)) (mk_valuation_data_entropy_decomposition_determinant 7 good_pair_to_element le_rfl)
        (mk_valuation_data_entropy_decomposition_determinant 7 lift_chain_irreducible (by norm_num))
    have lift_chain_step : lift_chain_structure (S^[99 ^ 8]) integral_basis_extension := step 7 fun G' h =>
      lift_preserves_integral_bound trace_divisibility_criterion_bounded_integral_presentation_2 _ G' h (mk_valuation_data_entropy_decomposition_determinant 7 lift_chain_prop (by norm_num)) (mk_valuation_data_entropy_decomposition_determinant 7 kernel le_rfl)
    have below : ∀ {A : (ℕ → ℕ) → Prop} {j : ℕ}, lift_chain_structure (S^[99 ^ j]) A → j ≤ 99 → A (iterated_99_composition S) :=
      fun h hj => h _ fun b => hS.pow_99_iterate_bounded_by_f_omega hj b
    have closure : lift_chain_structure (iterated_99_composition (iterated_99_composition S)) integral_span := fun G hG =>
      triple_preserves_conditional_holds integral_closure_extension_exists descending_module_chain_holds (iterated_99_composition S) G ⟨hS.iterated_99_composition, hG⟩ (below lift_chain_prop (by norm_num))
        (below base_case_theorem_holds (by norm_num)) (below lift_chain_step (by norm_num))
    have top : ∀ {A : (ℕ → ℕ) → Prop} {j : ℕ}, lift_chain_structure (S^[99 ^ j]) A → j ≤ 99 → lift_chain_structure (iterated_99_composition (iterated_99_composition S)) A :=
      fun h hj G hG => h G fun b => ((hS.pow_99_iterate_bounded_by_f_omega hj b).trans (hS.iterated_99_composition.G_le_f_omega b)).trans (hG b)
    exact fun G hG => ⟨top lift_chain_prop (by norm_num) G hG, top linear (by norm_num) G hG,
      ⟨top relations (by norm_num) G hG, top good_pair_to_element (by norm_num) G hG, top kernel (by norm_num) G hG,
        top h_lift_chain_4 (by norm_num) G hG, top h_lift_chain_3 (by norm_num) G hG, closure G hG⟩⟩
  have h_size_bound_6 := size tower_double_exp_bounded_integral_presentation (iterated_99_composition^[3] tower_double_exp_bounded_integral_presentation) ⟨h₀, fun _ => le_rfl⟩
  have sizes : lift_chain_structure (iterated_99_composition^[4] tower_double_exp_bounded_integral_presentation) approximation_condition_weighted_triple_approximation := fun G hG => by
    refine ⟨size tower_double_exp_bounded_integral_presentation G ⟨h₀, fun b => (h₀.iterate_f_omega_monotone 3 1 b).trans (hG b)⟩,
      main_result_instance_algebraic_independence_bounding (iterated_99_composition^[3] tower_double_exp_bounded_integral_presentation) G ⟨h₀.iterate_f_omega_is_fast_growing 3, fun b => ?_⟩ h_size_bound_6.1 h_size_bound_6.2.2.2.1⟩
    rw [Function.iterate_one, ← Function.iterate_succ_apply' iterated_99_composition 3 tower_double_exp_bounded_integral_presentation]
    exact hG b
  have degrees : lift_chain_structure (iterated_99_composition^[4] tower_double_exp_bounded_integral_presentation) subst_degree_bounds := fun G hG =>
    forall_lift_implies_property_result (iterated_99_composition^[3] tower_double_exp_bounded_integral_presentation) G ⟨h₀.iterate_f_omega_is_fast_growing 3, fun b => by
      rw [Function.iterate_one, ← Function.iterate_succ_apply' iterated_99_composition 3 tower_double_exp_bounded_integral_presentation]
      exact hG b⟩
  have h_extra_12 : lift_chain_structure (iterated_99_composition^[4] tower_double_exp_bounded_integral_presentation) bounded_integer_combination_independence := fun G hG =>
    trivial_main_statement (iterated_99_composition^[3] tower_double_exp_bounded_integral_presentation) G ⟨h₀.iterate_f_omega_is_fast_growing 3, fun b => by
      rw [Function.iterate_one, ← Function.iterate_succ_apply' iterated_99_composition 3 tower_double_exp_bounded_integral_presentation]
      exact hG b⟩ h_size_bound_6.1 h_size_bound_6.2.2.2.1
  refine ⟨h_nullstellensatz_bound, ?_, iterated_exp_growth_computable computability_preservation_under_iteration_ring_localization_derivation, iterated_exp_growth_ackermann_bound, ?_⟩ <;> rw [iterated_exp_growth_decomposition]
  · exact (h₀.iterate_f_omega_is_fast_growing 4).iterated_99_composition.iterated_99_composition
  · exact key _ (h₀.iterate_f_omega_is_fast_growing 4) sizes degrees h_extra_12

end bounded_height_framework.bounded_integral_presentation
