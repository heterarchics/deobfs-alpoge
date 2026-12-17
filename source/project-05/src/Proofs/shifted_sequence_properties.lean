module
public import Proofs.power_values_separable_poly
public import Proofs.orbit_prime_divisors
public import Proofs.sextic_lift_chain

@[expose] public section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField Module bounded_height_framework.V.algebraic_independence_bounding

def eventually_shifted (G : ℕ → ℕ) (k : ℕ) (P : (ℕ → ℕ) → Prop) : Prop :=
  ∀ j, k ≤ j → P (iterate_power G j)

variable {G : ℕ → ℕ}

theorem lift_monotone_in_index (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i < j) :
    Lift (iterate_power G i) (iterate_power G j) :=
  hG.lift_from_iterate_dominates i (hG.iterate_monotone_exponent hij)

theorem element_le_sum_abs (hG : good_function_structure_probabilistic_independence_bounds G) (j b : ℕ) : G b ≤ iterate_power G j b :=
  hG.iterate_monotone_exponent (Nat.zero_le j) b

theorem eventually_shifted.borel_step (hG : good_function_structure_probabilistic_independence_bounds G) (k : ℕ) {P : (ℕ → ℕ) → Prop}
    (h : ∀ G', Lift (iterate_power G k) G' → P G') : eventually_shifted G (k + 1) P :=
  fun _ hj => h _ (lift_monotone_in_index hG hj)

theorem eventually_shifted_main_result (h₁ : implication_chain_1_algebraic_height_bounds_2) (h₂ : implication_chain_2_algebraic_height_bounds_2) (h₃ : implication_chain_3_algebraic_height_bounds_2)
    (h₄ : implication_chain_4_algebraic_height_bounds_2) {C : ℕ → ℕ → ℕ → ℕ → ℕ} (hC : additive_height_bound C) :
    eventually_shifted (four_arg_sum_bound C) 4 nonvanishing_condition_algebraic_height_bounds_2 := by
  have hG := four_arg_sum_is C
  have a₀ := height_bound_from_four_var_bound hC (element_le_sum_abs hG 0)
  have a₁ := h₁ _ _ (lift_monotone_in_index hG (by norm_num : 0 < 1)) a₀
  have a₂ := h₂ _ _ (lift_monotone_in_index hG (by norm_num : 1 < 2)) a₁
  have a₃ := h₃ _ _ (lift_monotone_in_index hG (by norm_num : 2 < 3)) a₂
  exact eventually_shifted.borel_step hG 3 fun _ h => h₄ _ _ h a₃

theorem base_case_properties_of_transformed_C (h₁ : implication_chain_1_algebraic_height_bounds_2) (h₂ : implication_chain_2_algebraic_height_bounds_2) (h₃ : implication_chain_3_algebraic_height_bounds_2)
    (h₄ : implication_chain_4_algebraic_height_bounds_2) (h₅ : consequence_pair_1) (h₆ : consequence_pair_2)
    (h₇ : consequence_pair_3) {C : ℕ → ℕ → ℕ → ℕ → ℕ} (hC : additive_height_bound C) :
    (no_perfect_power_values_mod_M_algebraic_height_bounds_2 (defined_natural_function_composition C) ∧ second_difference_two_implies_shifted_squares_algebraic_height_bounds_2 (defined_natural_function_composition C 2)) ∧
      perfect_rth_power_implies_shifted_rth_power_algebraic_height_bounds_2 (defined_natural_function_composition C) ∧
        no_rational_square_values_mod_M_algebraic_height_bounds_2 (defined_natural_function_composition C) ∧ no_square_values_on_arithmetic_progression (defined_natural_function_composition C 3) :=
  have h := eventually_shifted_main_result h₁ h₂ h₃ h₄ hC
  ⟨h₅ _ (h 5 (by norm_num)), h₆ _ (h 5 (by norm_num)),
    h₇ _ _ (lift_monotone_in_index (four_arg_sum_is C) (by norm_num : 4 < 5)) (h 4 le_rfl)⟩

def level2_property_bundle (G : ℕ → ℕ) : Prop :=
  height_bounded_bezout_coefficients G ∧ height_bounded_coprime_coefficients G ∧ height_bounded_quotient G ∧ height_bounded_factor G ∧ height_bounded_minpoly_integer_lift G ∧
    height_bounded_separable_integer_lift G ∧ bounded_log_height_encard G ∧ height_bounded_polynomial_substitution G

theorem level2_property_bundle_holds (h_height_bound_min : height_bound_from_minimal_polynomial) (h_linear_sys_sol : height_bound_linear_system_solution)
    (h_height_bound_poly : height_bound_polynomial_product_coefficients)
    (lift_height_bezout : lift_implies_height_bounded_bezout) (h_coprime_quotient : lift_implies_coprime_and_quotient_height)
    (lift_height_bound_2 : lift_implies_height_bounded_factor)
    (lift_height_bound : lift_implies_height_bounded_minpoly) (degree_bound_identities : degree_bound_algebraic_identities)
    (h_bounded_poly_height : bounded_polynomial_height)
    (h_height_bounded_sub : lift_implies_height_bounded_substitution) (hG : good_function_structure_probabilistic_independence_bounds G) : eventually_shifted G 2 level2_property_bundle := by
  have l := lift_monotone_in_index hG (by norm_num : 0 < 1)
  refine eventually_shifted.borel_step hG 1 fun G' h => ?_
  have hc := h_coprime_quotient _ _ h (lift_height_bezout _ _ l h_linear_sys_sol)
  exact ⟨lift_height_bezout _ _ h h_linear_sys_sol, hc.1, hc.2, lift_height_bound_2 _ _ h h_height_bound_min
    h_height_bound_poly, lift_height_bound _ _ h, degree_bound_identities _ _ h h_height_bound_min
      (lift_height_bound _ _ l),
    h_bounded_poly_height _ _ h (lift_height_bound _ _ l), h_height_bounded_sub _ _ h⟩

theorem level3_property_via_number_field (h_height_bound_poly_2 : height_bound_polynomial_evaluation_algebraic_height_bounds_2_2) (h_height_bound_min : height_bound_from_minimal_polynomial)
    (lift_preserves_bound_2 : lift_preserves_univariate_bound)
    (hG : good_function_structure_probabilistic_independence_bounds G) (hT : eventually_shifted G 2 level2_property_bundle) {F : Type} [Field F] [NumberField F] {g : ℕ}
    (hF : finrank ℚ F ≤ g) (hL : number_field_height_property F (iterate_power G 2) g) :
    eventually_shifted G 3 fun G' => univariate_bogomolny_bound F G' g :=
  have h := hT 2 le_rfl
  eventually_shifted.borel_step hG 2 fun _ l => lift_preserves_bound_2 _ _ l h_height_bound_poly_2 h_height_bound_min h.2.2.2.2.2.1
    h.2.2.1 F g hF hL

def level5_property_bundle (G : ℕ → ℕ) : Prop := height_sum_bound_algebraic_height_bounds_2_3 G ∧ valuation_bound_on_polynomial_eval G ∧ minimal_valuation_from_coprime_factor G

theorem level5_property_bundle_holds (finite_exceptional : finite_exceptional_set_for_heights_algebraic_height_bounds_2_3) (h_height_ineq_2 : mul_height_bound_log_inequality)
    (h_height_bounded_sub : lift_implies_height_bounded_substitution)
    (h_homog_height : homogeneous_height_bound) (h_lift_preserves_decomp : lift_preserves_decomposition) (lift_preserves_height : lift_preserves_height_bound_algebraic_height_bounds_2_4)
    (height_bound_2_2 : lift_preserves_sum_bound_algebraic_height_bounds_2_2)
    (resultant_nonvanishing_2 : resultant_nonvanishing) (term_yqzcnd : lift_preserves_height_bound_algebraic_height_bounds_2_5) (h_lift_valuation_bound : lift_preserves_valuation_bound_algebraic_height_bounds_2_2)
    (h_lift : lift_preserves_minimal_valuation_algebraic_height_bounds_2_3)
    (hG : good_function_structure_probabilistic_independence_bounds G) (hT : eventually_shifted (iterated_99_composition (iterated_99_composition G)) 2 level2_property_bundle) :
    eventually_shifted (iterated_99_composition (iterated_99_composition G)) 5 level5_property_bundle := by
  have left_kernel_of_one_minus_eps := hG.iterated_99_composition.iterated_99_composition
  have hc : height_bounded_polynomial_substitution (iterated_99_composition G) := h_height_bounded_sub G _ (level_relation.lift (i := 0) ⟨hG, fun _ => le_rfl⟩)
  have hi := term_yqzcnd (iterated_99_composition G) _ ⟨hG.iterated_99_composition, element_le_sum_abs left_kernel_of_one_minus_eps 4⟩ h_homog_height hc
  have a₃ := h_lift_preserves_decomp _ _ (lift_monotone_in_index left_kernel_of_one_minus_eps (by norm_num : 2 < 3)) h_homog_height
    (hT 2 le_rfl).1
  have a₄ := lift_preserves_height _ _ (lift_monotone_in_index left_kernel_of_one_minus_eps (by norm_num : 3 < 4)) h_height_ineq_2 a₃
  obtain ⟨-, hb, hq, hd, -, -, hp, -⟩ := hT 4 (by norm_num)
  exact eventually_shifted.borel_step left_kernel_of_one_minus_eps 4 fun _ l =>
    ⟨height_bound_2_2 _ _ l a₄ hp, h_lift_valuation_bound _ _ l finite_exceptional resultant_nonvanishing_2 hi hd hb hq,
      h_lift _ _ l finite_exceptional resultant_nonvanishing_2 hi hd hb hq⟩

theorem level2_and_level5_imply_conclusion (h_height_bound_poly_2 : height_bound_polynomial_evaluation_algebraic_height_bounds_2_2) (h_height_bound_min : height_bound_from_minimal_polynomial)
    (lift_preserves_bound_2 : lift_preserves_univariate_bound)
    (h_finite_exc_bound : finite_exceptional_set_bound) (h_nf_poly_factor_bound : number_field_polynomial_factor_bound)
    (h_large_fiber : large_fiber_in_algebraic_closure)
    (coprime_factorization : coprime_factorization_from_fiber) (h_height_ineq : lift_preserves_height_inequality_algebraic_height_bounds_2_3)
    (h_lift_height_bound_2 : lift_implies_algebraic_height_bounds_2_2)
    (h_height_bounds_2 : lift_implies_algebraic_height_bounds_2_3) {A : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hT : eventually_shifted (iterated_99_composition (iterated_99_composition (four_arg_sum_bound A))) 2 level2_property_bundle)
    (hO : eventually_shifted (iterated_99_composition (iterated_99_composition (four_arg_sum_bound A))) 5 level5_property_bundle)
    {F : Type} [Field F] [NumberField F] {g : ℕ} (hF : finrank ℚ F ≤ g)
    (hL : number_field_height_property F (iterate_power (iterated_99_composition (iterated_99_composition (four_arg_sum_bound A))) 2) g) :
    orbit_prime_divisor_existence F g (derived_bound_function_at_nine A g) ∧ orbit_prime_divisor_with_coprime F g (derived_bound_function_at_nine A g) := by
  have left_kernel_of_one_minus_eps := (four_arg_sum_is A).iterated_99_composition.iterated_99_composition
  have hr := h_height_ineq _ _ (lift_monotone_in_index left_kernel_of_one_minus_eps (by norm_num : 3 < 5)) h_height_bound_poly_2 F g
    (level3_property_via_number_field h_height_bound_poly_2 h_height_bound_min lift_preserves_bound_2 left_kernel_of_one_minus_eps hT hF hL 3 le_rfl)
  obtain ⟨he, hl, ho⟩ := hO 5 le_rfl
  have l := lift_monotone_in_index left_kernel_of_one_minus_eps (by norm_num : 5 < 9)
  exact ⟨h_lift_height_bound_2 _ _ l h_height_bound_min h_finite_exc_bound h_nf_poly_factor_bound he hl g F hF hr,
    h_height_bounds_2 _ _ l h_height_bound_min h_finite_exc_bound h_large_fiber coprime_factorization he
      hl ho g F hF hr⟩

theorem transform_bound_inequality (A : ℕ → ℕ → ℕ → ℕ → ℕ) (j b : ℕ) :
    four_arg_sum_bound A b ≤ iterate_power (iterated_99_composition (iterated_99_composition (four_arg_sum_bound A))) j b :=
  have hG := four_arg_sum_is A
  ((hG.G_le_f_omega b).trans (hG.iterated_99_composition.G_le_f_omega b)).trans (element_le_sum_abs hG.iterated_99_composition.iterated_99_composition j b)

theorem level4_property_bundle_holds (height_bounds_hypothesis : height_rational_characterization_algebraic_height_bounds_2_2) (h_height_bound_min : height_bound_from_minimal_polynomial)
    (h_collatz_hypotheses : sextic_lift_chain)
    (h_lift_chain_3 : nonreal_to_real_lift_chain) (distance_lift_prop_2 : distance_lift_prop)
    (h_lift_chain_2 : nonreal_to_curve_lift_chain)
    (h_lift_chain : sphere_lift_chain) (hG : good_function_structure_probabilistic_independence_bounds G) (hR : height_bound_property_algebraic_height_bounds_2 (iterate_power G 0)) :
    eventually_shifted G 4 fun G' => plane_curve_lift G' ∧ sphere_lift G' := by
  have a₁ := h_collatz_hypotheses _ _ (lift_monotone_in_index hG (by norm_num : 0 < 1)) h_height_bound_min
    height_bounds_hypothesis hR
  have a₂ := h_lift_chain_3 _ _ (lift_monotone_in_index hG (by norm_num : 1 < 2)) a₁
  have l := lift_monotone_in_index hG (by norm_num : 2 < 3)
  intro j hj
  exact ⟨h_lift_chain_2 _ _ (lift_monotone_in_index hG (by omega)) a₂,
    h_lift_chain _ _ (lift_monotone_in_index hG hj) (distance_lift_prop_2 _ _ l)
      (h_lift_chain_2 _ _ l a₂)⟩

theorem level8_property_bundle_holds (h_height_bound_poly_2 : height_bound_polynomial_evaluation_algebraic_height_bounds_2_2)
    (height_bounds_hypothesis : height_rational_characterization_algebraic_height_bounds_2_2)
    (h_height_bound_min : height_bound_from_minimal_polynomial) (finite_exceptional : finite_exceptional_set_for_heights_algebraic_height_bounds_2_3) (h_linear_sys_sol : height_bound_linear_system_solution)
    (h_height_bound_poly : height_bound_polynomial_product_coefficients)
    (h_height_ineq_2 : mul_height_bound_log_inequality) (lift_preserves_bound_2 : lift_preserves_univariate_bound) (univ_implies_set : univariate_implies_set_bound)
    (h_log_coeff_bound : log_height_sum_bound_algebraic_height_bounds_2)
    (galois_height_lift : galois_height_lift_chain) (h_resultant_lift_chain : resultant_height_lift_chain)
    (h_lift_interpolation : lift_implies_interpolation_bound_algebraic_height_bounds_2_3)
    (lift_vanishing : lift_implies_vanishing_polynomials) (h_main_implication_5 : lift_implies_coprime_evaluation_bound_algebraic_height_bounds_2_2)
    (h_bilinear_height_bound : lift_implies_bilinear_height_bound_algebraic_height_bounds_2_2)
    (h_lift_transfer : lift_implies_complex_transfer) (rational_distance : hypothesis_implies_rational_distance)
    (h_bilinear_finite : bilinear_form_zero_set_is_finite_algebraic_height_bounds_2_3)
    (h_lift_bound_4 : lift_implies_complex_interpolation_bound) (h_growth_height_bounds : lift_preserves_growth_property_algebraic_height_bounds_2)
    (hG : good_function_structure_probabilistic_independence_bounds G)
    (hT : eventually_shifted G 2 level2_property_bundle)
    (hL : ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], number_field_bounded_by g F →
      number_field_height_property F (iterate_power G 2) g) : eventually_shifted G 8 growth_function_implies_partition_property := by
  have l₃ := lift_monotone_in_index hG (by norm_num : 3 < 4)
  have l₄ := lift_monotone_in_index hG (by norm_num : 4 < 5)
  have l₅ := lift_monotone_in_index hG (by norm_num : 5 < 6)
  have a₄ : bounded_height_interpolation (iterate_power G 4) := fun g F _ _ hF =>
    univ_implies_set _ _ l₃ h_height_bound_poly F g
      (level3_property_via_number_field h_height_bound_poly_2 h_height_bound_min lift_preserves_bound_2 hG hT hF.1 (hL g F hF) 3 le_rfl)
  have a₅ := h_lift_interpolation _ _ l₄ a₄ (galois_height_lift _ _ l₃ finite_exceptional)
    (h_resultant_lift_chain _ _ l₃ h_log_coeff_bound h_height_ineq_2)
  obtain ⟨-, -, hq, hd, -⟩ := hT 5 (by norm_num)
  have a₆ := h_bilinear_height_bound _ _ l₅ h_height_bound_min (lift_vanishing _ _ l₄ h_linear_sys_sol) a₅
    (h_main_implication_5 _ _ l₄ h_height_ineq_2 (hT 4 (by norm_num)).1) hd hq
  have a₇ := h_lift_bound_4 _ _ (lift_monotone_in_index hG (by norm_num : 6 < 7))
    (rational_distance height_bounds_hypothesis) h_bilinear_finite
      (h_lift_transfer _ _ l₅ height_bounds_hypothesis) a₆
  exact eventually_shifted.borel_step hG 7 fun _ l => h_growth_height_bounds _ _ l a₇

theorem level12_transform_properties (distance_lift_prop_2 : distance_lift_prop)
    (h_lift_preserves : lift_preserves_property_b_algebraic_height_bounds_2_2)
    (h_growth_cond_2 : growth_conditions_imply_pair_2) (lift_height_bound_4 : lift_preserves_algebraic_height_bounds_2)
    (h_lift_preserves_3 : lift_preserves_to_algebraic_height_bounds_2_2)
    (h_lift_preserves_height : lift_preserves_to_algebraic_height_bounds_2_3) (hG : good_function_structure_probabilistic_independence_bounds G)
    (hF : eventually_shifted G 4 fun G' => plane_curve_lift G' ∧ sphere_lift G')
    (hC : eventually_shifted G 8 growth_function_implies_partition_property) :
    grid_covering_finite_exception (iterate_power G 12) ∧ grid_covering_or_cardinality_bound (iterate_power G 12) ∧
      vanishing_polynomial_degree_bound (iterate_power G 12) ∧ dense_complement_property (iterate_power G 12) := by
  have h₈ := hF 8 (by norm_num)
  have a₉ : eventually_shifted G 9 grid_covering_finite_exception := eventually_shifted.borel_step hG 8 fun _ l =>
    (h_growth_cond_2 _).2
    (h_lift_preserves _ _ l (distance_lift_prop_2 _ _ (lift_monotone_in_index hG (by norm_num : 7 < 8))) h₈.1
      h₈.2 (hC 8 le_rfl))
  have a₁₀ : eventually_shifted G 10 grid_covering_or_cardinality_bound :=
    eventually_shifted.borel_step hG 9 fun _ l => lift_height_bound_4 _ _ l (a₉ 9 le_rfl)
  have l := lift_monotone_in_index hG (by norm_num : 10 < 12)
  exact ⟨a₉ 12 (by norm_num), a₁₀ 12 (by norm_num), h_lift_preserves_3 _ _ l (a₁₀ 10 le_rfl),
    h_lift_preserves_height _ _ l (a₁₀ 10 le_rfl)⟩

end valuation_height_bounds_4.algebraic_height_bounds
