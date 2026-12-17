module
public import Proofs.radical_abc_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

theorem existence_K_with_abc (h_approx_monotone : monotone_in_K_valuation_height_bounds_5) (habc : abc_conjecture) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ abc_inequality ε K := by
  obtain ⟨K, hK⟩ := habc ε hε
  exact ⟨max K 1, le_max_right K 1, h_approx_monotone ε K (max K 1) (le_max_left K 1) hK⟩

theorem existence_K_valuation_height_bounds_5_2 (h_bound_47 : radical_submultiplicative_properties) (h_valuation_bounds_4 : implication_to_valuation_height_bounds_5_2)
    (habc : abc_conjecture) (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, abc_conjecture_for_triples ε K :=
  (habc ε hε).imp fun K hK => h_valuation_bounds_4 h_bound_47 ε K hε hK

theorem existence_K_valuation_height_bounds_5_3 (h_bound_47 : radical_submultiplicative_properties) (h_valuation_bounds_4 : implication_to_valuation_height_bounds_5_2)
    (h_main_implication_2 : implication_to_valuation_height_bounds_5_3) (habc : abc_conjecture) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, generalized_abc_powers ε K :=
  (existence_K_valuation_height_bounds_5_2 h_bound_47 h_valuation_bounds_4 habc ε hε).imp fun K hK => h_main_implication_2 h_bound_47 ε K hε hK

theorem existence_K_valuation_height_bounds_5_4 (h_bound_47 : radical_submultiplicative_properties) (h_normalization : perfect_power_bound)
    (h_valuation_bounds_4 : implication_to_valuation_height_bounds_5_2) (h_pullback_struct : implication_to_valuation_height_bounds_5_4) (habc : abc_conjecture) (ε : ℝ)
    (hε : 0 < ε) : ∃ K : ℝ, generalized_abc_linear ε K :=
  (existence_K_valuation_height_bounds_5_2 h_bound_47 h_valuation_bounds_4 habc ε hε).imp fun K hK => h_pullback_struct h_bound_47 h_normalization ε K hε hK

theorem implies_valuation_height_bounds_5_5 (h_bound_47 : radical_submultiplicative_properties) (h_valuation_bounds_4 : implication_to_valuation_height_bounds_5_2)
    (h_main_implication_2 : implication_to_valuation_height_bounds_5_3) (orthogonal_nilpotent_hyp : prop_uniform_existence_implies_conclusion_o) : abc_implies_baker_type_inequality := fun habc =>
  orthogonal_nilpotent_hyp (existence_K_valuation_height_bounds_5_3 h_bound_47 h_valuation_bounds_4 h_main_implication_2 habc)

theorem implies_valuation_height_bounds_5_6 (h_bound_47 : radical_submultiplicative_properties) (h_valuation_bounds_4 : implication_to_valuation_height_bounds_5_2)
    (h_main_implication_2 : implication_to_valuation_height_bounds_5_3) (h_main_implication_4 : prop_existence_at_one_eleventh_implies_conclusion_p) : abc_implies_finite_generalized_ramanujan_nagell := fun habc =>
  h_main_implication_4 (existence_K_valuation_height_bounds_5_3 h_bound_47 h_valuation_bounds_4 h_main_implication_2 habc (1 / 11) (by norm_num))

theorem implies_valuation_height_bounds_5_7 (h_bound_47 : radical_submultiplicative_properties)
    (h_valuation_bounds_4 : implication_to_valuation_height_bounds_5_2) (h_main_implication_2 : implication_to_valuation_height_bounds_5_3)
    (epsilon_gaps_implies : epsilon_bound_implies_gaps) : abc_implies_lower_bound_gaps_special_values := fun habc =>
  epsilon_gaps_implies (existence_K_valuation_height_bounds_5_3 h_bound_47 h_valuation_bounds_4 h_main_implication_2 habc)

theorem implies_valuation_height_bounds_5_8 (h_bound_47 : radical_submultiplicative_properties) (h_normalization : perfect_power_bound)
    (h_step_bound : egyptian_fraction_bound_valuation_height_bounds_5_2) (h_valuation_bounds_4 : implication_to_valuation_height_bounds_5_2) (h_pullback_struct : implication_to_valuation_height_bounds_5_4)
    (h_abc_finiteness : linear_abc_and_fermat_finiteness) : abc_implies_finite_generalized_fermat_cubic := fun habc =>
  h_abc_finiteness h_step_bound
    (existence_K_valuation_height_bounds_5_4 h_bound_47 h_normalization h_valuation_bounds_4 h_pullback_struct habc (1 / 83) (by norm_num))

theorem abc_seven_hypothesis_conclusion (h_bound_47 : radical_submultiplicative_properties) (h_normalization : perfect_power_bound)
    (h_step_bound : egyptian_fraction_bound_valuation_height_bounds_5_2) (h_valuation_bounds_4 : implication_to_valuation_height_bounds_5_2) (h_pullback_struct : implication_to_valuation_height_bounds_5_4)
    (h_abc_finiteness : linear_abc_and_fermat_finiteness) (h_fermat_cubic_implies : fermat_cubic_implies_fermat_ge3) :
    abc_implies_finite_coprime_fermat_triples_exponent_ge_3 := fun habc =>
  h_fermat_cubic_implies (implies_valuation_height_bounds_5_8 h_bound_47 h_normalization h_step_bound h_valuation_bounds_4 h_pullback_struct h_abc_finiteness habc)

theorem abc_five_hypothesis_conclusion (h_bound_47 : radical_submultiplicative_properties) (h_normalization : perfect_power_bound)
    (h_valuation_bounds_4 : implication_to_valuation_height_bounds_5_2) (h_pullback_struct : implication_to_valuation_height_bounds_5_4)
    (h_abc_implies_unit : abc_at_one_sixth_implies_eventual_unit) : abc_implies_eventually_unit_product_fermat_solutions := fun habc =>
  h_abc_implies_unit (existence_K_valuation_height_bounds_5_4 h_bound_47 h_normalization h_valuation_bounds_4 h_pullback_struct habc (1 / 6) (by norm_num))

theorem abc_three_hypothesis_conclusion (h_bound_47 : radical_submultiplicative_properties) (homog_poly_span_dim : prop_half_epsilon_implies_conclusion_a)
    (h_radical_coincidence : radical_coincidence_implies_distinguishing_power) : abc_implies_eventually_distinguishing_power := fun habc =>
  h_radical_coincidence ((habc (1 / 2) (by norm_num)).imp fun K hK => homog_poly_span_dim h_bound_47 K hK)

theorem abc_seven_hypothesis_extended_conclusion (h_bound_47 : radical_submultiplicative_properties) (prime_power_bound : radical_bound_by_prime_power_valuation_height_bounds_5_2)
    (h_poly_shift_decomp : polynomial_shift_decomposition) (h_factorial_bound : factorial_perfect_power_bound)
    (h_valuation_bounds_4 : implication_to_valuation_height_bounds_5_2) (homog_poly_span_dim : prop_positive_epsilon_implies_conclusion_c)
    (shift_bound_implies_finite : polynomial_shift_bound_implies_finite_polynomial_factorial_solutions) : abc_implies_finite_polynomial_factorial_solutions := fun habc =>
  shift_bound_implies_finite h_poly_shift_decomp h_factorial_bound fun ε hε =>
    (existence_K_valuation_height_bounds_5_2 h_bound_47 h_valuation_bounds_4 habc ε hε).imp fun K hK =>
      homog_poly_span_dim h_bound_47 prime_power_bound ε K hε hK

theorem abc_conjecture_implies_brook_mairville_finite_solutions (h_bound_47 : radical_submultiplicative_properties) (prime_power_bound : radical_bound_by_prime_power_valuation_height_bounds_5_2)
    (homog_poly_span_dim : prop_positive_epsilon_implies_conclusion_b) (h_eps_bound_implies : epsilon_K_bound_implies_brook_mairville_finiteness) : abc_implies_finite_brook_mairville_solutions_valuation_height_bounds_5_2 :=
  fun habc => h_eps_bound_implies ⟨1, (habc 1 one_pos).imp fun K hK => homog_poly_span_dim h_bound_47 prime_power_bound 1 K one_pos hK⟩

theorem abc_conjecture_implies_digit_sum_bound (h_bound_47 : radical_submultiplicative_properties) (h_normalization : perfect_power_bound)
    (h_approx_monotone : monotone_in_K_valuation_height_bounds_5) (h_degree_bound : wireless_conjecture_like) (homog_poly_span_dim : prop_unit_bound_epsilon_implies_conclusion_d)
    (h_param_8 : epsilon_K_bound_implies_digit_sum_bound) (primitive_divisor_growth_implies_wieferowitz_primes_2 : primitive_divisor_growth_implies_wieferowitz_primes) : abc_implies_infinitely_many_non_wieferowitz_primes_valuation_height_bounds_5_2 :=
  fun habc => primitive_divisor_growth_implies_wieferowitz_primes_2 h_degree_bound <| h_param_8 fun ε hε =>
    (existence_K_with_abc h_approx_monotone habc ε hε).imp fun K hK => homog_poly_span_dim h_bound_47 h_normalization ε K hε hK.1 hK.2

theorem abc_conjecture_implies_consecutive_triple_bound (h_bound_47 : radical_submultiplicative_properties) (h_normalization : perfect_power_bound)
    (homog_poly_span_dim : prop_one_sixth_epsilon_implies_conclusion_e) (h_triple_to_finite : consecutive_triple_bound_implies_finiteness) : abc_implies_finite_consecutive_triple_squarefree :=
  fun habc => h_triple_to_finite ((habc (1 / 6) (by norm_num)).imp fun K hK => homog_poly_span_dim h_bound_47 h_normalization K hK)

theorem abc_conjecture_implies_largest_prime_factor_exponential_bound (h_bound_47 : radical_submultiplicative_properties) (h_valuation_bounds_4 : implication_to_valuation_height_bounds_5_2)
    (homog_poly_span_dim : prop_positive_epsilon_implies_conclusion_f) (h_epsilon_bound_implies : epsilon_K_bound_implies_largest_prime_factor_lower_bound) : abc_implies_lower_bound_largest_prime_factor :=
  fun habc => h_epsilon_bound_implies fun ε hε =>
    (existence_K_valuation_height_bounds_5_2 h_bound_47 h_valuation_bounds_4 habc ε hε).imp fun K hK => homog_poly_span_dim h_bound_47 ε K hε hK

theorem abc_conjecture_implies_exponential_plus_constant_bound (h_bound_47 : radical_submultiplicative_properties) (h_normalization : perfect_power_bound)
    (h_valuation_bounds_4 : implication_to_valuation_height_bounds_5_2) (homog_poly_span_dim : prop_positive_epsilon_implies_conclusion_f)
    (h_epsilon_bound_implies : epsilon_K_bound_implies_largest_prime_factor_lower_bound) (h_triple_to_finite : perfect_power_bound_and_prime_factor_implies_finiteness) :
    abc_implies_finite_special_property_exponential_plus_constant_valuation_height_bounds_5_2 := fun habc =>
  h_triple_to_finite h_normalization (abc_conjecture_implies_largest_prime_factor_exponential_bound h_bound_47 h_valuation_bounds_4 homog_poly_span_dim h_epsilon_bound_implies habc)

theorem abc_conjecture_implies_factorial_plus_constant_bound (h_bound_47 : radical_submultiplicative_properties) (h_normalization : perfect_power_bound)
    (prime_power_bound : radical_bound_by_prime_power_valuation_height_bounds_5_2) (h_valuation_bounds_4 : implication_to_valuation_height_bounds_5_2)
    (homog_poly_span_dim : prop_positive_epsilon_implies_conclusion_g) (h_triple_to_finite : quarter_bound_implies_factorial_result) :
    abc_implies_finite_special_property_factorial_plus_constant_valuation_height_bounds_5_2 := fun habc =>
  h_triple_to_finite h_normalization <| (existence_K_valuation_height_bounds_5_2 h_bound_47 h_valuation_bounds_4 habc (1 / 4) (by norm_num)).imp
    fun K hK => homog_poly_span_dim h_bound_47 prime_power_bound (1 / 4) K (by norm_num) hK

theorem abc_conjecture_implies_fibonacci_square_bound (h_bound_47 : radical_submultiplicative_properties) (h_fib_lucas_height : fibonacci_lucas_identity_valuation_height_bounds_5_2)
    (h_valuation_bounds_4 : implication_to_valuation_height_bounds_5_2) (homog_poly_span_dim : prop_positive_epsilon_implies_conclusion_h)
    (h_fibonacci_impl : epsilon_bound_implies_fibonacci_result) : abc_implies_lower_bound_radical_of_fibonacci := fun habc =>
  h_fibonacci_impl fun ε hε =>
    (existence_K_valuation_height_bounds_5_2 h_bound_47 h_valuation_bounds_4 habc ε hε).imp fun K hK => homog_poly_span_dim h_bound_47 h_fib_lucas_height ε K hε hK

theorem abc_conjecture_implies_opaque_fibonacci_function_bound (h_bound_47 : radical_submultiplicative_properties) (h_normalization : perfect_power_bound)
    (h_fib_lucas_height : fibonacci_lucas_identity_valuation_height_bounds_5_2) (h_valuation_bounds_4 : implication_to_valuation_height_bounds_5_2) (homog_poly_span_dim : prop_positive_epsilon_implies_conclusion_h)
    (h_fibonacci_impl : epsilon_bound_implies_fibonacci_result) (h_triple_to_finite : hypothesis_and_fibonacci_conclusion_implies_target) :
    abc_implies_finite_squarefree_fibonacci := fun habc =>
  h_triple_to_finite h_normalization (abc_conjecture_implies_fibonacci_square_bound h_bound_47 h_fib_lucas_height h_valuation_bounds_4 homog_poly_span_dim h_fibonacci_impl habc)

theorem seven_hypotheses_imply_opaque_conclusion (h_bound_47 : radical_submultiplicative_properties) (h_normalization : perfect_power_bound)
    (h_fib_lucas_height : fibonacci_lucas_identity_valuation_height_bounds_5_2) (h_valuation_bounds_4 : implication_to_valuation_height_bounds_5_2) (homog_poly_span_dim : prop_positive_epsilon_implies_conclusion_h)
    (h_fibonacci_impl : epsilon_bound_implies_fibonacci_result) (h_degree_bound : hypothesis_and_fibonacci_conclusion_implies_alternative) :
    abc_implies_infinite_fibonacci_primes_not_square_divisors_valuation_height_bounds_5_2 := fun habc =>
  h_degree_bound h_normalization (abc_conjecture_implies_fibonacci_square_bound h_bound_47 h_fib_lucas_height h_valuation_bounds_4 homog_poly_span_dim h_fibonacci_impl habc)

theorem three_hypotheses_imply_opaque_conclusion (h_bound_47 : radical_submultiplicative_properties) (homog_poly_span_dim : prop_one_seventeenth_epsilon_implies_conclusion_i)
    (h_series_implies_goormahoney : geometric_series_bound_implies_goormahoney) : abc_implies_goormahoney_finiteness := fun habc =>
  h_series_implies_goormahoney ((habc (1 / 17) (by norm_num)).imp fun K hK => homog_poly_span_dim h_bound_47 K hK)

theorem five_hypotheses_imply_opaque_conclusion (h_bound_47 : radical_submultiplicative_properties) (h_approx_monotone : monotone_in_K_valuation_height_bounds_5)
    (h_valuation_bounds_4 : implication_to_valuation_height_bounds_5_2) (homog_poly_span_dim : mahler_measure_bound_implication)
    (h_three_halves : positive_K_irrational_approx_implies_three_halves_bound) : abc_implies_three_halves_k_approximation := fun habc => by
  obtain ⟨K, hK1, hK⟩ := existence_K_with_abc h_approx_monotone habc (1 / 4) (by norm_num)
  exact h_three_halves ⟨K, by linarith,
    homog_poly_span_dim h_bound_47 (1 / 4) K (by norm_num) hK1 (h_valuation_bounds_4 h_bound_47 (1 / 4) K (by norm_num) hK)⟩

theorem six_hypotheses_imply_opaque_conclusion (h_bound_47 : radical_submultiplicative_properties) (h_approx_monotone : monotone_in_K_valuation_height_bounds_5)
    (h_valuation_bounds_4 : implication_to_valuation_height_bounds_5_2) (homog_poly_span_dim : mahler_measure_bound_implication)
    (h_three_halves : positive_K_irrational_approx_implies_three_halves_bound) (h_three_pow_bound : three_halves_bound_implies_three_pow_mod_bound) :
    abc_implies_three_pow_mod_two_pow_bound_valuation_height_bounds_5_2 := fun habc =>
  h_three_pow_bound (five_hypotheses_imply_opaque_conclusion h_bound_47 h_approx_monotone h_valuation_bounds_4 homog_poly_span_dim h_three_halves habc)

theorem three_hypotheses_imply_opaque_conclusion_ii (h_bound_47 : radical_submultiplicative_properties) (homog_poly_span_dim : prop_positive_epsilon_implies_conclusion_k)
    (radical_period_bound : equal_radical_bound_implies_period_lower_bound) : abc_implies_opaque_function_period_lower_bound_valuation_height_bounds_5_2 := fun habc =>
  radical_period_bound fun ε hε => (habc ε hε).imp fun K hK => homog_poly_span_dim h_bound_47 ε K hε hK

theorem three_hypotheses_imply_opaque_conclusion_iii (prime_power_bound : radical_bound_by_prime_power_valuation_height_bounds_5_2)
    (homog_poly_span_dim : prop_positive_epsilon_implies_conclusion_l) (h_tau_5 : smooth_sum_bound_implies_exponential_bound) : abc_implies_smooth_triple_exponential_bound_valuation_height_bounds_5_2 :=
  fun habc => h_tau_5 <| (habc 1 one_pos).elim fun K hK =>
    ⟨1, K, one_pos, homog_poly_span_dim prime_power_bound 1 K one_pos hK⟩

theorem six_hypotheses_imply_opaque_conclusion_ii (h_bound_47 : radical_submultiplicative_properties) (h_divisor_bound_3 : divisor_count_polynomial_bound_valuation_height_bounds_5_2)
    (h_valuation_bounds_4 : implication_to_valuation_height_bounds_5_2) (homog_poly_span_dim : prop_positive_epsilon_implies_conclusion_f)
    (h_epsilon_bound_implies : epsilon_K_bound_implies_largest_prime_factor_lower_bound) (h_divisor_zsyg : divisor_count_and_zsygmondt_implication) : abc_implies_zsygmondt_prime_divisor :=
  fun habc =>
    h_divisor_zsyg h_divisor_bound_3 (abc_conjecture_implies_largest_prime_factor_exponential_bound h_bound_47 h_valuation_bounds_4 homog_poly_span_dim h_epsilon_bound_implies habc)

theorem two_hypotheses_imply_opaque_conclusion_valuation_height_bounds_5 (h_radical_eq : radical_equals) (h_aux_bound : radical_uniqueness_implies_equivalence) :
    abc_conjecture_equivalence_form :=
  h_aux_bound h_radical_eq

end valuation_height_bounds_4
