module

public import Proofs.approximation_map_existence_3
public import Proofs.cone_approximation_sieve
public import Proofs.crt_encoding_injective
public import Proofs.cone_sum_modular_identity
public import Proofs.independent_evaluation_vanishing
public import Proofs.independent_family_mod_pn
public import Proofs.inner_product_quadratic_bounds
public import Proofs.jacobian_transfer_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.pairing_divisor_approximation_2
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.sieve_data_structure_spectral_character_approximation additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
  entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {c : ℕ} {B : ℝ}
  (R : sieve_data_structure_spectral_character_approximation w sc c B)

theorem ratio_bound_eight {m Q : ℕ} [NeZero Q] {a : bounded_measurable_function L} (hc : 1 ≤ c) (ha : chain_and_tails_property w sc c B m a) (hq : is_admissible_packing w sc m Q) (P : Nat.Primes)
    (hP : P ∈ sc.ω.S) :
    (Fintype.card w.D : ℝ) * (((P : ℕ) ^ m : ℕ) : ℝ) / Q ≤ sc.τ / 4 ∧ (P : ℕ) ^ m ≤ Q := by
  obtain ⟨h_case, hIn, -⟩ := approximation_map_existence.std_consequences ha
  obtain ⟨-, -, g, ⟨⟨⟨-, term_dkpmwk⟩, ⟨-, -, h_bound_122, hlo, -⟩⟩, -, -, supported_by_k_3⟩, -, -⟩ := ha
  have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hT := sc.sc_T_lower_bound
  have hτ := sc.tau_positive_2
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := (one_le_pow₀ analytic_approx).trans h_bound_122
  have beta_in_t : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have h_beta_t_le_lo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ beta_in_t (by omega)).trans hlo
  have h_lo_nonneg_2 : 0 < sc.lo := by linarith
  have log_height_nonneg : 0 ≤ sc.Y := hP0.trans h_diag
  have p_eq_maximal_ideal : (P : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ hP0 h_diag m
  have h_pow_bound_8 : ((P : ℕ) ^ m : ℕ) ≤ Q := by
    have h1 : (P : ℝ) ^ m ≤ Q := by
      have : sc.Y ^ m ≤ sc.Y ^ m * sc.lo := by
        have h_lo_le_one : 1 ≤ sc.lo := by linarith
        nlinarith [pow_nonneg log_height_nonneg m]
      linarith [hq.1]
    exact_mod_cast h1
  refine ⟨?_, h_pow_bound_8⟩
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  have four_le_pow_d : 4 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    rcases le_or_gt w.supported_by_K_only 25 with h | h
    · linarith
    · have h2 : w.supported_by_K_only ^ 2 ≤ w.supported_by_K_only ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
  have zero_character_bounded_denominator : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_interp_bound : sc.Y ^ m * sc.lo ≤ Q := hq.1
  push_cast
  rw [div_le_iff₀ zero_character_bounded_denominator]
  have h_witt_vector : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right term_dkpmwk (by linarith : (0 : ℝ) ≤ g.β)
    rwa [inv_mul_cancel₀ (by linarith)] at this
  have v_le_bound_expr : 4 * (Fintype.card w.D : ℝ) ≤ sc.τ * sc.lo := by
    have : sc.T ≤ sc.τ * (g.β * sc.T) := by nlinarith
    nlinarith
  have pow_nonneg_y : 0 ≤ sc.Y ^ m := pow_nonneg log_height_nonneg m
  calc (Fintype.card w.D : ℝ) * (P : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
        mul_le_mul_of_nonneg_left p_eq_maximal_ideal (by linarith)
    _ ≤ sc.τ / 4 * (sc.Y ^ m * sc.lo) := by nlinarith
    _ ≤ sc.τ / 4 * Q := mul_le_mul_of_nonneg_left h_interp_bound (by linarith)

theorem bilinear_form_approximation_2 {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} (hc : 1 ≤ c) (norm_inv_two_complex_le_one : 2 ≤ c) (ha : chain_and_tails_property w sc c B m a)
    (hq : is_admissible_packing w sc m q) {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) :
    |inner_product_form (R.sieve_map_definition a q X) (kernel_quotient_path_construction w.W X) - automorphism_family_weight m a| ≤ sc.e * sc.T ^ 2 := by
  obtain ⟨h_case, hIn, hn⟩ := approximation_map_existence.std_consequences ha
  obtain ⟨h_gamma_bound_3, hsupp, -⟩ := cone_approximation_bounds_3.coefficient_support_and_bound norm_inv_two_complex_le_one ha
  have four_le_pow_d := cone_approximation_bounds_3.discriminant_lower_bound_from_T ha
  have h_norm_sq_bound_5 := cone_approximation_bounds_3.norm_sq_bound_single R hc norm_inv_two_complex_le_one ha hq hX
  obtain ⟨-, h_approx_6, valuation_bound_submodule_2⟩ := approximation_map_existence.main_approximation_existence_approximation_map_existence_2 R ha hq hX
  set x := R.sieve_map_definition a q X with h_x_def
  have a_sq_le_j : w.approximation_sequence x sc.G sc.G sc.e := h_approx_6
  have hN : sc.ω.weight_exception_sum_bound (1 / 10) fun P => ∀ E : Unit × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ (sieve_parameter_context.depth sc m).n),
      w.evasion_condition_field_sieve_construction_2 P (sieve_parameter_context.depth sc m).n sc.τ E (fun _ => w.twisted_module_map 1 X) →
        dist (w.residual_map P x) (w.omega_is_good.cone_module_from_family P (sieve_parameter_context.depth sc m).n (fun i => a i.2) E) ≤ sc.e := valuation_bound_submodule_2
  have hA : ∀ i : Unit × (L ≃ₐ[ℚ] L), decreasing_truncated_sequence_prop (sieve_parameter_context.depth sc m).n (a i.2) := fun i => by
    rw [hn]; exact h_gamma_bound_3 i.2
  have h_prime_cond : ∀ P ∈ sc.ω.S, ∀ [Fact (P : ℕ).Prime],
      ∑ i : Unit × (L ≃ₐ[ℚ] L), additive_combinatorics_sieve.Cone.top_val (P : ℕ) (sieve_parameter_context.depth sc m).n (a i.2) = automorphism_family_weight m a := by
    intro P hP _
    rw [cone_approximation_bounds_3.unit_product_sum_simplify (fun τ => additive_combinatorics_sieve.Cone.top_val (P : ℕ) (sieve_parameter_context.depth sc m).n (a τ))]
    unfold automorphism_family_weight
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hn]
    exact cone_integral_equals_full_integral w.rational_linear_map_integrality P (h_gamma_bound_3 τ).1 (hsupp τ) (sc.scaled_component_has P hP).1
  have hT := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have he := sc.chain_edge_lengths_positive
  have he1 := sc.linear_log_cubic_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_ramification_tower : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ valuation_subring_integral] at he1
  have h_sc_le : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ valuation_subring_integral (by norm_num)]; linarith)
  have one_lt_e : sc.e ≤ 1 := by linarith
  have hτ := sc.tau_positive_2
  have h_loc_component := sc.tau_le_bound_2
  have h_bound_scaled : sc.e / sc.T ≤ 1 / 100 := by rw [div_le_iff₀ valuation_subring_integral]; linarith
  have h_r_le_r_pow4 : (sc.e / sc.T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ (by positivity) h_bound_scaled 4
  have h_log_inverse_eq : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T := hq.2
  have hcard : Real.log (Fintype.card (vec_mod_q w.D q)) ≤ sc.T := by
    rw [w.card_finite_type_eq_q_pow]; push_cast; rw [Real.log_pow]; exact h_log_inverse_eq
  have h_finite_type : ∀ P ∈ sc.ω.S, (∀ E : Unit × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ (sieve_parameter_context.depth sc m).n),
      w.evasion_condition_field_sieve_construction_2 P (sieve_parameter_context.depth sc m).n sc.τ E (fun _ => w.twisted_module_map 1 X) →
        dist (w.residual_map P x) (w.omega_is_good.cone_module_from_family P (sieve_parameter_context.depth sc m).n (fun i => a i.2) E) ≤ sc.e) →
      ∃ E : Unit × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ (sieve_parameter_context.depth sc m).n),
        dist (w.residual_map P x) (w.omega_is_good.cone_module_from_family P (sieve_parameter_context.depth sc m).n (fun i => a i.2) E) ≤ sc.e ∧
        |inner_product_form (kernel_quotient_path_construction (w.A.res P) X) (w.omega_is_good.cone_module_from_family P (sieve_parameter_context.depth sc m).n (fun i => a i.2) E) - automorphism_family_weight m a| ≤
          (norm_from_origin x + sc.e) * (4 * sc.e / sc.T) := by
    intro P hP hQ
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    haveI : NeZero ((P : ℕ) ^ (sieve_parameter_context.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hSp : P ∈ w.multiplicative_submultiplicative := hIn hP
    have h_approx_cond_14 := ratio_bound_eight hc ha hq P hP
    have hm' : (P : ℕ) ^ (sieve_parameter_context.depth sc m).n ≤ q := by rw [hn]; exact h_approx_cond_14.2
    have hε : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (sieve_parameter_context.depth sc m).n : ℕ) : ℝ) / q ≤ sc.τ / 4 := by
      rw [hn]; exact h_approx_cond_14.1
    obtain ⟨Θ, _, _, E, shifted_polynomial_power, dec, hinj, h_adjoin_le_q, span_eps_eq_span_h, h_crt_encoding⟩ := crt_encoding_and_basis.injective_encoding_mod_prime_power w hSp hX hm'
    have h1 := hQ E (additive_combinatorics_sieve.Field.field_galois_approximation.cone_decomposition_bounds.condition_monotone_in_epsilon w span_eps_eq_span_h (hε.trans (by linarith)))
    refine ⟨E, h1, ?_⟩
    classical
    have sub_unit_val_eq_one := cone_sum_modular_identity.cone_sum_identity_modular w P (sc.ω.prime_lower_bound_2 P hP) hA h_adjoin_le_q
    rw [h_prime_cond P hP, ← decoding_composition_invariance (w.A.res P) dec hinj (fun o i => E i o) shifted_polynomial_power] at sub_unit_val_eq_one
    have term_xdirnk : Loc (fun o => dec ((fun i => E i o), shifted_polynomial_power o)) := h_adjoin_le_q.1.comp dec
    have hε0 : 0 ≤ (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (sieve_parameter_context.depth sc m).n : ℕ) : ℝ) / q := by positivity
    have h_epsilon_property : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (sieve_parameter_context.depth sc m).n : ℕ) : ℝ) / q ≤ (sc.e / sc.T) ^ 4 := by
      linarith
    have hε2 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (sieve_parameter_context.depth sc m).n : ℕ) : ℝ) / q ≤ 1 / 2 := by
      have : ((1 : ℝ) / 100) ^ 4 ≤ 1 / 2 := by norm_num
      linarith
    have bound_exists := local_zeta_distance_bound (w.A.res P) hX.1 term_xdirnk h_crt_encoding hε2 hcard
    have bilinear_form_sub_left := small_parameter_bound hT he he1 hε0 h_epsilon_property
    obtain ⟨cc, hcc⟩ : ∃ cc : (w.A.res P).M.F, cc = w.omega_is_good.cone_module_from_family P (sieve_parameter_context.depth sc m).n (fun i => a i.2) E :=
      ⟨_, rfl⟩
    rw [← hcc]
    rw [← hcc] at sub_unit_val_eq_one h1
    have hnc : norm_from_origin cc ≤ norm_from_origin x + sc.e := by
      have distance_triangle_ineq := dist_triangle cc (w.residual_map P x) 0
      have h_coeff_eq_5 : dist cc (w.residual_map P x) ≤ sc.e := (dist_comm _ _).le.trans h1
      have hr : dist (w.residual_map P x) 0 = norm_from_origin x := (w.projection_preserves_norm_and_component hSp x).2
      calc norm_from_origin cc = dist cc 0 := rfl
        _ ≤ dist cc (w.residual_map P x) + dist (w.residual_map P x) 0 := distance_triangle_ineq
        _ ≤ sc.e + norm_from_origin x := add_le_add h_coeff_eq_5 hr.le
        _ = norm_from_origin x + sc.e := add_comm _ _
    have habs := entropy_decomposition_determinant.normed_smul_metric_space.cross_inner_product_approx cc (kernel_quotient_path_construction (w.A.res P) X) (kernel_quotient_path_construction (w.A.res P) fun o => dec ((fun i => E i o), shifted_polynomial_power o))
    rw [inner_symm_normed_cone_structure cc, inner_symm_normed_cone_structure cc, sub_unit_val_eq_one] at habs
    have hdist : dist (kernel_quotient_path_construction (w.A.res P) X) (kernel_quotient_path_construction (w.A.res P) fun o => dec ((fun i => E i o), shifted_polynomial_power o)) ≤
        4 * sc.e / sc.T := by
      calc _ ≤ _ := bound_exists
        _ ≤ 2 * (2 * sc.e / sc.T) := by linarith
        _ = 4 * sc.e / sc.T := by ring
    have submatrix_from_rows : 0 ≤ norm_from_origin x + sc.e := by have := norm_nonneg_normed_cone_structure_3 x; linarith
    calc _ ≤ norm_from_origin cc * dist (kernel_quotient_path_construction (w.A.res P) X) (kernel_quotient_path_construction (w.A.res P) fun o => dec ((fun i => E i o), shifted_polynomial_power o)) := habs
      _ ≤ (norm_from_origin x + sc.e) * (4 * sc.e / sc.T) := mul_le_mul hnc hdist dist_nonneg submatrix_from_rows
  have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt valuation_subring_integral.le
  have h_nonzero_action : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have h_mul_le_26 : 1 ≤ √sc.T := by linarith
  have sqrt_bound_8 : √sc.T ≤ sc.T / 10 := by nlinarith only [hsq, h_nonzero_action]
  have hH : H X = (Fintype.card w.D : ℝ) * Real.log q := by
    rw [uniform_random_variable.H hX, w.card_finite_type_eq_q_pow, Nat.cast_pow, Real.log_pow]
  have zmod_two_2 : norm_from_origin (kernel_quotient_path_construction w.W X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [norm_sq_W_eq_H hX.1, hH]
  have h_log_le_q : 0 ≤ (Fintype.card w.D : ℝ) * Real.log q := by rw [← zmod_two_2]; positivity
  have h_poly_coeff_nonneg : 0 ≤ norm_from_origin x := norm_nonneg_normed_cone_structure_3 _
  have hA : norm_from_origin x ≤ sc.T := by
    by_contra hlt
    push_neg at hlt
    nlinarith only [h_norm_sq_bound_5, mul_le_mul_of_nonneg_right four_le_pow_d valuation_subring_integral.le, mul_self_lt_mul_self valuation_subring_integral.le hlt]
  have omega1_relation : 0 ≤ automorphism_family_weight m a := by
    unfold automorphism_family_weight single_weight_integral_sum
    refine Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun k _ =>
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    have : (0 : ℝ) < μ := hμ
    positivity
  have h_bound_product_3 : (norm_from_origin x + sc.e) * (4 * sc.e / sc.T) ≤ 5 * sc.e := by
    have h1 : (norm_from_origin x + sc.e) * (4 * sc.e / sc.T) ≤ (sc.T + 1) * (4 * sc.e / sc.T) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (sc.T + 1) * (4 * sc.e / sc.T) ≤ 5 * sc.e := by
      rw [mul_div_assoc', div_le_iff₀ valuation_subring_integral]; nlinarith only [he, hT]
    linarith
  obtain ⟨P, hP, hQ⟩ := prime_weight_structure.weight_exception_sum_bound.exists _ hN (by norm_num)
  have hSp : P ∈ w.multiplicative_submultiplicative := hIn hP
  obtain ⟨E, h1, hE⟩ := h_finite_type P hP hQ
  have norm_sq_eq_card_log_q : norm_from_origin (kernel_quotient_path_construction (w.A.res P) X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [norm_sq_W_eq_H hX.1, hH]
  have h_norm_bound_23 : norm_from_origin (kernel_quotient_path_construction (w.A.res P) X) ≤ √sc.T :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [norm_sq_eq_card_log_q]; exact h_log_inverse_eq))
  have h_main_bound_3 : inner_product_form x (kernel_quotient_path_construction w.W X) ≤ inner_product_form (w.residual_map P x) (w.residual_map P (kernel_quotient_path_construction w.W X)) := by
    rw [w.prime_indexed_map_coincides hSp, w.prime_indexed_map_coincides hSp]; exact additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois.integral_monotone_in_distance _ _ _
  rw [w.projection_commutes_with_limit hSp hX.1, inner_symm_normed_cone_structure (w.residual_map P x)] at h_main_bound_3
  have homogeneous_component_preserved_under_move := entropy_decomposition_determinant.normed_smul_metric_space.inner_lipschitz_in_second_arg (kernel_quotient_path_construction (w.A.res P) X) (w.residual_map P x)
    (w.omega_is_good.cone_module_from_family P (sieve_parameter_context.depth sc m).n (fun i => a i.2) E)
  have H_product_rule : norm_from_origin (kernel_quotient_path_construction (w.A.res P) X) * dist (w.residual_map P x) (w.omega_is_good.cone_module_from_family P (sieve_parameter_context.depth sc m).n (fun i => a i.2) E) ≤
      √sc.T * sc.e := mul_le_mul h_norm_bound_23 h1 dist_nonneg (by positivity)
  have h_abs_le_11 := abs_le.mp hE
  have w_lower_bound : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right sqrt_bound_8 he.le
  have h_indep_family_2 : 40 * sc.T ≤ sc.T ^ 2 := by nlinarith only [hT]
  have hfin : 40 * sc.e * sc.T ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left h_indep_family_2 he.le
    linarith
  have h_last_component_35 : sc.e ≤ sc.e * sc.T := by nlinarith only [he, hT]
  have h_vanishes : inner_product_form x (kernel_quotient_path_construction w.W X) ≤ automorphism_family_weight m a + sc.e * sc.T ^ 2 := by
    linarith only [h_main_bound_3, homogeneous_component_preserved_under_move, H_product_rule, h_abs_le_11.2, h_bound_product_3, w_lower_bound, h_last_component_35, hfin, he]
  have hcone : ∀ P ∈ sc.ω.S, (∀ E : Unit × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ (sieve_parameter_context.depth sc m).n),
      w.evasion_condition_field_sieve_construction_2 P (sieve_parameter_context.depth sc m).n sc.τ E (fun _ => w.twisted_module_map 1 X) →
        dist (w.residual_map P x) (w.omega_is_good.cone_module_from_family P (sieve_parameter_context.depth sc m).n (fun i => a i.2) E) ≤ sc.e) →
      dist (w.residual_map P x) (w.residual_map P (kernel_quotient_path_construction w.W X)) ≤ sc.e +
        √((norm_from_origin x + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * automorphism_family_weight m a +
          2 * ((norm_from_origin x + sc.e) * (4 * sc.e / sc.T))) ∧
      0 ≤ (norm_from_origin x + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * automorphism_family_weight m a +
          2 * ((norm_from_origin x + sc.e) * (4 * sc.e / sc.T)) := by
    intro P hP hQ
    have hSp : P ∈ w.multiplicative_submultiplicative := hIn hP
    obtain ⟨E, h1, hE⟩ := h_finite_type P hP hQ
    rw [w.projection_commutes_with_limit hSp hX.1]
    set cc := w.omega_is_good.cone_module_from_family P (sieve_parameter_context.depth sc m).n (fun i => a i.2) E with hcc
    have h_height_sum_framework : norm_from_origin (kernel_quotient_path_construction (w.A.res P) X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [norm_sq_W_eq_H hX.1, hH]
    have hnc : norm_from_origin cc ≤ norm_from_origin x + sc.e := by
      have distance_triangle_ineq := dist_triangle cc (w.residual_map P x) 0
      have hr : norm_from_origin (w.residual_map P x) = norm_from_origin x := (w.projection_preserves_norm_and_component hSp x).2
      have h2 : dist cc (w.residual_map P x) + dist (w.residual_map P x) 0 ≤ sc.e + norm_from_origin x :=
        add_le_add ((dist_comm _ _).trans_le h1) hr.le
      have h3 : norm_from_origin cc ≤ sc.e + norm_from_origin x := distance_triangle_ineq.trans h2
      linarith
    have hc0 := norm_nonneg_normed_cone_structure_3 cc
    have h_abs_le_11 := abs_le.mp hE
    have hcomm : inner_product_form cc (kernel_quotient_path_construction (w.A.res P) X) = inner_product_form (kernel_quotient_path_construction (w.A.res P) X) cc := inner_symm_normed_cone_structure _ _
    have h_q_in_omega_set : dist cc (kernel_quotient_path_construction (w.A.res P) X) ^ 2 = norm_from_origin cc ^ 2 + norm_from_origin (kernel_quotient_path_construction (w.A.res P) X) ^ 2 -
        2 * inner_product_form cc (kernel_quotient_path_construction (w.A.res P) X) := dist_sq_expansion_normed_cone_structure _ _
    have h_sq_le_mq_bound : dist cc (kernel_quotient_path_construction (w.A.res P) X) ^ 2 ≤ (norm_from_origin x + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q -
        2 * automorphism_family_weight m a + 2 * ((norm_from_origin x + sc.e) * (4 * sc.e / sc.T)) := by
      rw [h_q_in_omega_set, h_height_sum_framework, hcomm]
      have := pow_le_pow_left₀ hc0 hnc 2
      linarith [h_abs_le_11.1]
    refine ⟨?_, le_trans (sq_nonneg _) h_sq_le_mq_bound⟩
    calc dist (w.residual_map P x) (kernel_quotient_path_construction (w.A.res P) X)
        ≤ dist (w.residual_map P x) cc + dist cc (kernel_quotient_path_construction (w.A.res P) X) := dist_triangle _ _ _
      _ ≤ _ := add_le_add h1 (Real.le_sqrt_of_sq_le h_sq_le_mq_bound)
  have hM := prime_weight_structure.weight_exception_sum_bound.mono _ hN le_rfl fun P hP hQ => (hcone P hP hQ).1
  have r_nonneg := (hcone P hP hQ).2
  have h_coeff_vanishes_2 : H X ≤ √sc.T ^ 2 := by rw [hsq, hH]; exact h_log_inverse_eq
  have hFa := local_field_predicate_bound w hX.1 h_mul_le_26 he one_lt_e h_coeff_vanishes_2
  rw [hsq] at hFa
  have h_r_ne_zero : 0 ≤ 10 * sc.T / sc.e := by positivity
  have h_r_le_four_n : 10 * sc.T / sc.e ≤ 10 * sc.T ^ 2 / sc.e := by
    apply div_le_div_of_nonneg_right _ he.le; nlinarith only [hT]
  have h_moller : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.card_D_le_bound h_case
  have moller_character_formula : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ w.supported_by_K_only := le_trans moller_character_formula w.card_D_le_bound
  have h_log_cubed_eq_2 := additive_combinatorics_sieve.Field.field_galois_approximation.fractional_and_quadratic_lower_bounds.fractional_bound_lt_one (S := sc.G + 10 * sc.T / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) (N := √sc.T) hT h_ideal_gen_prop he he1 sc.scale_bound h_r_ne_zero h_r_le_four_n
    (Real.sqrt_nonneg _) (by linarith only [sqrt_bound_8, hT]) hc0 h_case moller_character_formula h_moller rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [h_r_ne_zero, one_lt_e]
  have hS2 : 10 * sc.T / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [one_lt_e, h_ideal_gen_prop, hT]
  have h_u_pos : 0 < sc.G + 10 * sc.T / sc.e + 2 := by linarith only [h_r_ne_zero, h_ideal_gen_prop, hT]
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) := by positivity
  have key := w.pairing_lower_bound_via_distance a_sq_le_j hFa he hS1 hS2 hK0 sc.ω hIn hM h_log_cubed_eq_2
  have z_sub_x_ne_zero : √(8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)))) = sc.e := by
    have valuation_subring_integrality_6 : 8 * (sc.G + 10 * sc.T / sc.e + 2) ≠ 0 := by positivity
    rw [show 8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ valuation_subring_integrality_6]]
    exact Real.sqrt_sq he.le
  rw [z_sub_x_ne_zero, zmod_two_2] at key
  set ρ := (norm_from_origin x + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * automorphism_family_weight m a +
    2 * ((norm_from_origin x + sc.e) * (4 * sc.e / sc.T)) with hρ
  have pfaffian_as_determinant_of_submatrix := Real.sq_sqrt r_nonneg
  have hs0 := Real.sqrt_nonneg ρ
  have norm_sq_bound_4 : (norm_from_origin x + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h_sub_ne_zero : ρ ≤ (2 * sc.T) ^ 2 := by
    rw [hρ]; nlinarith only [norm_sq_bound_4, h_log_inverse_eq, omega1_relation, h_bound_product_3, one_lt_e, hT]
  have h_unit_valuation : √ρ ≤ 2 * sc.T := by
    rw [show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt h_sub_ne_zero
  have exp_nilpotent_intertiner : (sc.e + √ρ + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 =
      √ρ ^ 2 + 28 * (√ρ * sc.e) + 196 * (sc.e * sc.e) := by ring
  have h_respects_complexes : √ρ ^ 2 = norm_from_origin x ^ 2 + 2 * (norm_from_origin x * sc.e) + sc.e * sc.e + (Fintype.card w.D : ℝ) * Real.log q -
      2 * automorphism_family_weight m a + 2 * ((norm_from_origin x + sc.e) * (4 * sc.e / sc.T)) := by rw [pfaffian_as_determinant_of_submatrix, hρ]; ring
  have hb1 : norm_from_origin x * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have hb2 : √ρ * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right h_unit_valuation he.le
  have h_vanishing_lift : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right h_sc_le he.le
  have h_psi_sub_deriv : automorphism_family_weight m a - sc.e * sc.T ^ 2 ≤ inner_product_form x (kernel_quotient_path_construction w.W X) := by
    linarith only [key, exp_nilpotent_intertiner, h_respects_complexes, hb1, hb2, h_vanishing_lift, h_bound_product_3, hfin, h_last_component_35, he]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem pairing_divisor_approximation {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} (hc : 1 ≤ c) (ha : chain_and_tails_property w sc c B m a) (hq : is_admissible_packing w sc m q)
    {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) {Ω v : ℕ} (h_mem_omega_2 : q = Ω * v) (sym_implies : is_admissible_packing w sc m Ω) :
    inner_product_form (R.sieve_map_definition a q X) (kernel_quotient_path_construction w.W fun o => quotient_by_omega Ω (X o)) ≤ sc.e * sc.T ^ 2 := by
  subst h_mem_omega_2
  haveI : NeZero Ω := ⟨left_ne_zero_of_mul (NeZero.ne (Ω * v))⟩
  haveI : NeZero v := ⟨right_ne_zero_of_mul (NeZero.ne (Ω * v))⟩
  obtain ⟨h_case, hIn, hn⟩ := approximation_map_existence.std_consequences ha
  have h_gamma_bound_3 : ∀ τ, decreasing_truncated_sequence_prop m (a τ) := by
    obtain ⟨-, -, g, -, -, h_main_implication_2⟩ := ha
    exact fun τ => (h_main_implication_2 τ).1
  have hx := approximation_map_existence.main_approximation_existence_approximation_map_existence_2 R ha hq hX
  obtain ⟨-, -, hM⟩ := hx
  have hT := sc.sc_T_lower_bound
  have he := sc.chain_edge_lengths_positive
  have valuation_subring_integral : 0 < sc.T := by linarith
  obtain ⟨P, hP, hQ⟩ := prime_weight_structure.weight_exception_sum_bound.exists _ hM (by norm_num)
  have hSp : P ∈ w.multiplicative_submultiplicative := hIn hP
  have h_card_bound_8 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
  haveI : NeZero ((P : ℕ) ^ (sieve_parameter_context.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h_approx_cond_14 := ratio_bound_eight hc ha sym_implies P hP
  obtain ⟨E, hE, h_proper_analytic_38⟩ := independent_family_mod_pn.existence_of_independent_family_mod_pn w hSp (n := (sieve_parameter_context.depth sc m).n) hX
    (by rw [hn]; exact h_approx_cond_14.2)
  have root_field_bound : w.evasion_condition_field_sieve_construction_2 P (sieve_parameter_context.depth sc m).n (sieve_parameter_context.depth sc m).τ E (fun _ => w.twisted_module_map 1 X) :=
    additive_combinatorics_sieve.Field.field_galois_approximation.cone_decomposition_bounds.condition_monotone_in_epsilon w hE (by
      show _ ≤ sc.τ
      rw [hn]
      linarith [h_approx_cond_14.1, sc.tau_positive_2])
  have h1 : dist (w.residual_map P (R.sieve_map_definition a (Ω * v) X)) (w.omega_is_good.cone_module_from_family P (sieve_parameter_context.depth sc m).n
      (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) E) ≤ sc.e := hQ E root_field_bound
  have hA : ∀ i : Unit × (L ≃ₐ[ℚ] L), decreasing_truncated_sequence_prop (sieve_parameter_context.depth sc m).n (a i.2) := fun i => by
    rw [hn]; exact h_gamma_bound_3 i.2
  letI : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  have house_zero_eq_zero_house_function_and_theta_polynomials := independent_evaluation_vanishing.independent_evaluation_vanishes w P h_card_bound_8 hA hE.1 h_proper_analytic_38
  have jacobian_eq : kernel_quotient_path_construction w.W (fun o => quotient_by_omega Ω (X o)) =
      kernel_quotient_path_construction w.W (fun ω => (omega_v_equiv_split w.D Ω v (X ω)).2) :=
    W_eq_of_mutual_equiv (fun ω ω' h => funext fun j => by
        rw [← omega_v_split_snd_val, ← omega_v_split_snd_val, h])
      (fun ω ω' h => funext fun j => Fin.ext (by
        rw [omega_v_split_snd_val, omega_v_split_snd_val]; exact congrFun h j))
  rw [jacobian_eq]
  obtain ⟨-, hV, hUV⟩ := omega_v_split_independence hX
  have h_local_analytic_frac : Loc fun ω => (omega_v_equiv_split w.D Ω v (X ω)).2 := hUV.2.1
  have zmod_two_2 : norm_from_origin (kernel_quotient_path_construction (w.A.res P) fun ω => (omega_v_equiv_split w.D Ω v (X ω)).2) ^ 2 =
      (Fintype.card w.D : ℝ) * Real.log v := by
    rw [norm_sq_W_eq_H h_local_analytic_frac, uniform_random_variable.H hV, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have log_place_lower_bound : (Fintype.card w.D : ℝ) * Real.log v ≤ sc.T := by
    have hv1 : (1 : ℝ) ≤ Ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Ω)
    have cons_le_sum_pairs : (0 : ℝ) < v := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne v)
    have h_val_pos : (v : ℝ) ≤ ((Ω * v : ℕ) : ℝ) := by push_cast; nlinarith
    exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log cons_le_sum_pairs h_val_pos) (Nat.cast_nonneg _)) hq.2
  have h_in_weight_submodule_2 : norm_from_origin (kernel_quotient_path_construction (w.A.res P) fun ω => (omega_v_equiv_split w.D Ω v (X ω)).2) ≤ √sc.T :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [zmod_two_2]; exact log_place_lower_bound))
  have h_mul_le_26 : √sc.T ≤ sc.T := by
    have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt valuation_subring_integral.le
    have : 1 ≤ √sc.T := by rw [Real.one_le_sqrt]; linarith
    nlinarith
  have homogeneous_component_preserved_under_move := entropy_decomposition_determinant.normed_smul_metric_space.inner_lipschitz_in_second_arg (kernel_quotient_path_construction (w.A.res P) fun ω => (omega_v_equiv_split w.D Ω v (X ω)).2)
    (w.residual_map P (R.sieve_map_definition a (Ω * v) X)) (w.omega_is_good.cone_module_from_family P (sieve_parameter_context.depth sc m).n (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) E)
  have h_main_bound_3 : inner_product_form (R.sieve_map_definition a (Ω * v) X) (kernel_quotient_path_construction w.W fun ω => (omega_v_equiv_split w.D Ω v (X ω)).2) ≤
      inner_product_form (w.residual_map P (R.sieve_map_definition a (Ω * v) X)) (w.residual_map P (kernel_quotient_path_construction w.W fun ω => (omega_v_equiv_split w.D Ω v (X ω)).2)) := by
    rw [w.prime_indexed_map_coincides hSp, w.prime_indexed_map_coincides hSp]
    exact additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois.integral_monotone_in_distance _ _ _
  rw [w.projection_commutes_with_limit hSp h_local_analytic_frac, inner_symm_normed_cone_structure (w.residual_map P (R.sieve_map_definition a (Ω * v) X))] at h_main_bound_3
  have moller_character_formula := dist_nonneg (x := w.residual_map P (R.sieve_map_definition a (Ω * v) X))
    (y := w.omega_is_good.cone_module_from_family P (sieve_parameter_context.depth sc m).n (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) E)
  have H_product_rule : norm_from_origin (kernel_quotient_path_construction (w.A.res P) fun ω => (omega_v_equiv_split w.D Ω v (X ω)).2) *
      dist (w.residual_map P (R.sieve_map_definition a (Ω * v) X)) (w.omega_is_good.cone_module_from_family P (sieve_parameter_context.depth sc m).n (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) E) ≤
        √sc.T * sc.e := mul_le_mul h_in_weight_submodule_2 h1 moller_character_formula (by positivity)
  have h_indep_family_2 : sc.T ≤ sc.T ^ 2 := by nlinarith
  have hfin : √sc.T * sc.e ≤ sc.e * sc.T ^ 2 := by nlinarith
  linarith

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.pairing_divisor_approximation_2
