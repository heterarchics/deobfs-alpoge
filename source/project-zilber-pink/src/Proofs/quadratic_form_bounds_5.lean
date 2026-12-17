module
public import Proofs.field_galois_weight_data
public import Proofs.sieve_data_structure
public import Proofs.sieve_sqrt_bound
public import Proofs.scalar_matrix_quadratic_bound
public import Proofs.projection_module_properties
public import Proofs.discriminant_quadratic_bound
public import Proofs.parametric_polynomial_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.approximation_construction_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
  {N : ℕ} [NeZero N] {algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]

open Classical in
theorem cone_distance_bound_cone_evaluation_decomposition_2 {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (sieve_card_bound : w.full_approximation_property_field_sieve_construction c sc g)
    (signed_divisors : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k} {R B : ℝ}
    (hI : sieve_data_structure_field_galois_approximation w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B signed_divisors.j signed_divisors.τ signed_divisors.b k signed_divisors.V cN D) :
    (∀ v, (k : ℝ) ^ 2 * p_adic_norm_formula (D.z v) ^ 2 ≤ (k : ℝ) ^ 2 * signed_divisors.bounded_integer_matrix_independent_structure + g.β ^ 2 * sc.T ^ 30) ∧
    (k : ℝ) ^ 2 * signed_divisors.bounded_integer_matrix_independent_structure - 2 * k * signed_divisors.D₁ - g.β ^ 2 * sc.T ^ 30 ≤ p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ^ 2 ∧
    D.prime_power_vanishing.digit_weighted_with_piecewise_gamma ≤ k * signed_divisors.D₁ + g.β ^ 2 * sc.T ^ 30 ∧
    3 * p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ≤ g.β ^ 2 * sc.T ^ 30 ∧
    Real.sqrt signed_divisors.bounded_integer_matrix_independent_structure ≤ g.β * sc.T ^ 3 ∧
    error_bound_expression_additive_combinatorics_sieve (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤ g.β ^ 2 * sc.T ^ 30 := by
  classical
  obtain ⟨⟨-, hW⟩, -⟩ := sieve_card_bound
  have h_bound_114 : sc.T ^ c ≤ g.β := hW.2.2.1
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith only [hT]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith only [hT]
  have h_pow_le_beta_2 : sc.T ^ 1000 ≤ g.β := le_trans (pow_le_pow_right₀ analytic_approx_3 (by omega)) h_bound_114
  have one_le_exp_beta : 1 ≤ g.β := le_trans (one_le_pow₀ analytic_approx_3) h_pow_le_beta_2
  have beta_ne_zero : 0 < g.β := by linarith only [one_le_exp_beta]
  have h_t_squared : 1 ≤ sc.T ^ 60 := one_le_pow₀ analytic_approx_3
  have h_k_exists_2 : (k : ℝ) < sc.T ^ 60 + 1 := hk ▸ Nat.ceil_lt_add_one (by positivity)
  have h_lower_bound_29 : sc.T ^ 60 ≤ (k : ℝ) := hk ▸ Nat.le_ceil _
  have h_ceil_t_pow_bound : (k : ℝ) ≤ sc.T ^ 61 := by
    have h_q_pow_le_t_2 : sc.T ^ 61 = sc.T * sc.T ^ 60 := by ring
    nlinarith only [h_k_exists_2, h_q_pow_le_t_2, hT, h_t_squared]
  have transition_matrix_existence : (1 : ℝ) ≤ k := h_t_squared.trans h_lower_bound_29
  have h_extra_46 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank (F := ℚ) (E := L), main_construction_data_additive_combinatorics_sieve.card_D_eq_finrank]
  have hcard : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
    rw [Fintype.card_prod, h_extra_46, Nat.cast_mul, mul_comm]
    exact signed_divisors.card
  obtain ⟨tail_sum_lower_bound, -⟩ := polynomial_exponential_bounds.error_bound_expression_two_bounds (card := Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) (k := k)
    hT h_pow_le_beta_2 h_ceil_t_pow_bound hcard (by positivity) le_rfl
  obtain ⟨h_norm_pos_6, sqrt_bound_result, h_z_eq_neg_sum⟩ := sqrt_bound_and_approximation hI
  have h_hom_bound := quadratic_form_inequality_field_galois_approximation hI
  have h_descent_approx : signed_divisors.bounded_integer_matrix_independent_structure = sum_additive_combinatorics_sieve_2 sc.n signed_divisors.b := rfl
  have obtain_extra_2 : signed_divisors.D₁ = integrated_difference_real sc.n (signed_divisors.b (none, signed_divisors.τ)) (signed_divisors.b (some (.inr signed_divisors.j), signed_divisors.τ)) := rfl
  rw [h_descent_approx, obtain_extra_2]
  have h_error_term_nonneg : 0 ≤ error_term_bound_additive_combinatorics_sieve (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold error_term_bound_additive_combinatorics_sieve mutual_info_fano_fintype
    positivity
  have h_sum_bound_4 : 100 * (k : ℝ) ^ 2 * (g.β * (sc.T ^ 190)⁻¹ + 3) * (g.β * sc.T ^ 2) * sc.T +
      10 * (g.β * sc.T ^ 2) ^ 2 * sc.T + 1 ≤
      error_bound_expression_additive_combinatorics_sieve (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
        (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold error_bound_expression_additive_combinatorics_sieve
    linarith only [h_error_term_nonneg]
  set E := error_bound_expression_additive_combinatorics_sieve (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
    (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k with hE
  set bounded_integer_matrix_independent_structure := sum_additive_combinatorics_sieve_2 sc.n signed_divisors.b with h_sum_eq
  set D₁ := integrated_difference_real sc.n (signed_divisors.b (none, signed_divisors.τ)) (signed_divisors.b (some (.inr signed_divisors.j), signed_divisors.τ)) with def_d1
  set e₁ := g.β * (sc.T ^ 190)⁻¹ with he_def
  set poly_bounded_at := g.β * sc.T ^ 2 with h_homogeneous_approx
  set s := √bounded_integer_matrix_independent_structure with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = bounded_integer_matrix_independent_structure := Real.sq_sqrt h_norm_pos_6
  have h_e1_nonneg : 0 ≤ e₁ := by positivity
  have one_le_pow_9 : 1 ≤ sc.T ^ 190 := one_le_pow₀ analytic_approx_3
  have h_e1_le_beta : e₁ ≤ g.β := by
    rw [he_def]
    calc g.β * (sc.T ^ 190)⁻¹ ≤ g.β * 1 := by gcongr; exact inv_le_one_of_one_le₀ one_le_pow_9
      _ = g.β := mul_one _
  have iterated_tower_bounds_3 : 1 ≤ sc.T ^ 2 := one_le_pow₀ analytic_approx_3
  have h_approx_nonneg : 0 ≤ poly_bounded_at := by positivity
  have h_approx_le : e₁ ≤ poly_bounded_at := by
    rw [h_homogeneous_approx]; nlinarith only [h_e1_le_beta, iterated_tower_bounds_3, beta_ne_zero]
  have h_lower_bound_12 : 1 ≤ poly_bounded_at * sc.T := by
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le one_le_exp_beta iterated_tower_bounds_3) analytic_approx_3
  have transfer_prop_a : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
  have degree_le_x : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [transition_matrix_existence]
  have h_nonneg_12 : 0 ≤ (k : ℝ) ^ 2 * poly_bounded_at * sc.T := by positivity
  have choose_last : (s + e₁) ^ 2 ≤ bounded_integer_matrix_independent_structure + 3 * poly_bounded_at * sc.T * e₁ := by
    have h3 : s * e₁ ≤ poly_bounded_at * sc.T * e₁ := mul_le_mul_of_nonneg_right sqrt_bound_result h_e1_nonneg
    have h4 : e₁ * e₁ ≤ poly_bounded_at * e₁ := mul_le_mul_of_nonneg_right h_approx_le h_e1_nonneg
    have h5 : poly_bounded_at * e₁ * 1 ≤ poly_bounded_at * e₁ * sc.T := mul_le_mul_of_nonneg_left analytic_approx_3 (mul_nonneg h_approx_nonneg h_e1_nonneg)
    nlinarith only [hsq, h3, h4, h5]
  have k_at_least_three : (k : ℝ) ^ 2 * (3 * poly_bounded_at * sc.T * e₁) ≤ E := by
    have h1 : (k : ℝ) ^ 2 * (3 * poly_bounded_at * sc.T * e₁) ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * poly_bounded_at * sc.T := by
      nlinarith only [h_nonneg_12, h_e1_nonneg]
    have h2 : 0 ≤ 10 * poly_bounded_at ^ 2 * sc.T + 1 := by positivity
    linarith only [h1, h2, h_sum_bound_4]
  have h_e_eq_zero : 0 ≤ E := by
    have h1 : 0 ≤ (k : ℝ) ^ 2 * (3 * poly_bounded_at * sc.T * e₁) := by positivity
    linarith only [h1, k_at_least_three]
  have h_e_bounded : E ≤ g.β ^ 2 * sc.T ^ 30 := tail_sum_lower_bound
  have hz2 : ∀ v, p_adic_norm_formula (D.z v) ^ 2 ≤ (s + e₁) ^ 2 := fun v =>
    pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) (h_z_eq_neg_sum v) 2
  have eigenvalue_equation_for_P_e := discriminant_bound_quarter_sq D (ζ := s + e₁) h_z_eq_neg_sum (p := (0, 1)) (by simp)
  have h_digit_weighted_nonneg : 0 ≤ D.prime_power_vanishing.digit_weighted_with_piecewise_gamma := D.prime_power_vanishing.digit_extraction_is_nonnegative
  have sq_mul_bound : (k : ℝ) ^ 2 * (s + e₁) ^ 2 ≤ (k : ℝ) ^ 2 * bounded_integer_matrix_independent_structure + E := by
    have := mul_le_mul_of_nonneg_left choose_last transfer_prop_a
    linarith only [this, k_at_least_three]
  have height_bound_with_discriminant_height_and_lattice_definitions := norm_nonneg_normed_cone_structure_3 (D.prime_power_vanishing.box_sum_over_finite_set (0, 1))
  have nonneg_k_times_sum : 0 ≤ (k : ℝ) * (s + e₁) := by positivity
  have third_component : p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ≤ (k : ℝ) * (s + e₁) := by
    by_contra hc
    push_neg at hc
    have h1 := mul_self_lt_mul_self nonneg_k_times_sum hc
    nlinarith only [h1, eigenvalue_equation_for_P_e, h_digit_weighted_nonneg]
  have h_norm_bound_27 : 3 * p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ≤ E := by
    have h_ker_pullback : (k : ℝ) * (s + e₁) ≤ (k : ℝ) * (poly_bounded_at * sc.T + e₁) := by
      have : s + e₁ ≤ poly_bounded_at * sc.T + e₁ := by linarith only [sqrt_bound_result]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h1 : 3 * ((k : ℝ) * (poly_bounded_at * sc.T)) ≤ 300 * ((k : ℝ) ^ 2 * poly_bounded_at * sc.T) := by
      nlinarith only [mul_le_mul_of_nonneg_right degree_le_x (by positivity : (0 : ℝ) ≤ poly_bounded_at * sc.T), h_nonneg_12]
    have h2 : 3 * ((k : ℝ) * e₁) ≤ 100 * ((k : ℝ) ^ 2 * poly_bounded_at * sc.T) * e₁ := by
      have h3 : (k : ℝ) * e₁ ≤ (k : ℝ) ^ 2 * e₁ := mul_le_mul_of_nonneg_right degree_le_x h_e1_nonneg
      have h4 : (k : ℝ) ^ 2 * e₁ ≤ (k : ℝ) ^ 2 * (poly_bounded_at * sc.T) * e₁ := by
        have h5 : 0 ≤ (k : ℝ) ^ 2 * e₁ := by positivity
        nlinarith only [h5, h_lower_bound_12]
      nlinarith only [h3, h4, h_e1_nonneg, h_nonneg_12]
    have reduction_coordinate_height_dichotomy : 100 * ((k : ℝ) ^ 2 * poly_bounded_at * sc.T) * e₁ + 300 * ((k : ℝ) ^ 2 * poly_bounded_at * sc.T) =
        100 * (k : ℝ) ^ 2 * (e₁ + 3) * poly_bounded_at * sc.T := by ring
    have h7 : 0 ≤ 10 * poly_bounded_at ^ 2 * sc.T + 1 := by positivity
    nlinarith only [third_component, h_ker_pullback, h1, h2, reduction_coordinate_height_dichotomy, h7, h_sum_bound_4]
  refine ⟨fun v => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (hz2 v) transfer_prop_a
    linarith only [this, sq_mul_bound, h_e_bounded]
  · linarith only [h_hom_bound, h_e_bounded]
  · linarith only [eigenvalue_equation_for_P_e, sq_mul_bound, h_hom_bound, h_e_bounded, h_e_eq_zero]
  · linarith only [h_norm_bound_27, h_e_bounded]
  · have : poly_bounded_at * sc.T = g.β * sc.T ^ 3 := by rw [h_homogeneous_approx]; ring
    linarith only [sqrt_bound_result, this]
  · exact h_e_bounded

end additive_combinatorics_sieve.Field.field_galois_approximation.approximation_construction_bounds
