module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.predicate_height_bounds
public import Proofs.box_covering_update
public import Proofs.embedding_height_approximation
public import Proofs.sparse_sum_distance_bound
public import Proofs.box_packing_bound
public import Proofs.cone_divergence_independence
public import Proofs.signed_support_pairing_inverse
public import Proofs.large_t_inequalities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.tower_approximation

open spectral_character_approximation.main_sieve_estimate

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.path_x

section Aux

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

private theorem monotonicity_of_tower_approximation {Γ : Type} [Fintype Γ] {y y' : approximation_data_field_sieve_construction w Γ} {R R' o o' : ℝ} (h : approximable_by_ball y R o)
    (hy : ∀ X, y.Y X = y'.Y X) (hR : R ≤ R') (ho : o ≤ o') : approximable_by_ball y' R' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.mono hR, by rw [← hy X]; exact hd.trans ho⟩

private theorem product_of_tower_conditions {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {st : σ → ℕ → ℝ → ℝ≥0} (ζ : ∀ α, structure_with_cell_distance_bound w sc (q α) (st α)) (hζ : ∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) {S K : ℝ}
    (hS : 100 ≤ S) (hΛ : S ^ 10 ≤ sc.ω.Λ) (hK0 : 0 ≤ K)
    (hRS : (Fintype.card σ : ℝ) * (sc.G + 1) ≤ S) (hBS : (Fintype.card σ : ℝ) * (sc.G + K) ≤ S)
    (hK : 10 ^ 4 * ((Fintype.card σ : ℝ) * (sc.G + 1) + 1) * Real.log S ≤ K) :
    shift_invariance_bounds (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) (Fintype.card σ * (sc.G + 1))
      (Fintype.card σ * (sc.G + K)) (Fintype.card σ * ((1 / sc.T) + 1 / S)) := by
  intro X hX
  have proper_analytic_action_4 : ∀ α, uniform_random_variable fun o => X o α := additive_combinatorics_sieve.independent_projection_additive_combinatorics_sieve (X := fun α o => X o α) hX
  have hS0 : 0 < S := by linarith
  have h_min_spec : 0 ≤ sc.G := by linarith [sc.sc_T_lower_bound, sc.t_upper_bound]
  have he0 : 0 ≤ (1 / sc.T) := by have := sc.sc_T_lower_bound; positivity
  have hL : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hinv : ∀ n : ℝ, 0 ≤ n → n / S ≤ n := fun n hn => div_le_self hn (by linarith)
  let N := Fintype.card σ
  let rel : w.A.M.F → ℕ → Prop := fun x n => (n = 0 → x = 0) ∧ (1 ≤ n → n ≤ N →
    w.approximation_sequence x (n * sc.G + ((n : ℝ) - 1) / S) (n * sc.G + ((n : ℝ) - 1) * K) (n * (1 / sc.T) + ((n : ℝ) - 1) / S))
  have hbase : rel 0 0 := ⟨fun _ => rfl, fun h => absurd h (by norm_num)⟩
  have reduce_polynomial_identity_to_S : ∀ (x : w.A.M.F) (a : ℕ) (y : w.A.M.F) (b : ℕ), rel x a → rel y b → rel (box x y) (a + b) := by
    intro x a y b hx hy
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hy0, hy1⟩ := hy
    refine ⟨fun hab => ?_, fun h1 hN => ?_⟩
    · rw [hx0 (by omega), hy0 (by omega), midpoint_zero_left]
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      rw [hx0 rfl, midpoint_zero_left]
      simpa using hy1 (by omega) (by omega)
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      rw [hy0 rfl, op_zero_right]
      simpa using hx1 ha (by omega)
    have hxa := hx1 ha (by omega)
    have hyb := hy1 hb (by omega)
    have imaginary_part_inequality : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have a_add_b_le_n : (a : ℝ) + b ≤ N := by exact_mod_cast hN
    have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hra := hinv ((a : ℝ) - 1) (by linarith)
    have computable_bound_existence_established := hinv ((b : ℝ) - 1) (by linarith)
    have h_div_nonneg_3 : 0 ≤ ((a : ℝ) - 1) / S := div_nonneg (by linarith) hS0.le
    have h_div_nonneg_2 : 0 ≤ ((b : ℝ) - 1) / S := div_nonneg (by linarith) hS0.le
    have h_main_apply : (a : ℝ) * sc.G + ((a : ℝ) - 1) / S ≤ S := by nlinarith
    have hRb : (b : ℝ) * sc.G + ((b : ℝ) - 1) / S ≤ S := by nlinarith
    have h_sq_eq : (a : ℝ) * sc.G + ((a : ℝ) - 1) * K ≤ S := by nlinarith
    have h_extra_bound_3 : (b : ℝ) * sc.G + ((b : ℝ) - 1) * K ≤ S := by nlinarith
    have hA := spectral_character_approximation.canonical_submodule_pair.approximation_bounds.addition_of_bounded_elements (w := w) sc.ω hS h_main_apply hRb h_sq_eq h_extra_bound_3 hΛ hxa hyb
    refine additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono _ hA (le_of_eq ?_) ?_ (le_of_eq ?_)
    · push_cast; ring
    · have hsum : (a : ℝ) * sc.G + ((a : ℝ) - 1) / S + ((b : ℝ) * sc.G + ((b : ℝ) - 1) / S) + 1 ≤
          (N : ℝ) * (sc.G + 1) + 1 := by nlinarith
      have k_subset_k' : 10 ^ 4 * ((a : ℝ) * sc.G + ((a : ℝ) - 1) / S + ((b : ℝ) * sc.G + ((b : ℝ) - 1) / S) + 1) *
          Real.log S ≤ K := le_trans (by gcongr) hK
      push_cast
      nlinarith
    · push_cast; ring
  have hrel := finset_sum_relation (r := rel) hbase reduce_polynomial_identity_to_S (s := Finset.univ) (u := fun α => (ζ α).Y fun o => X o α)
    (c := fun _ => 1) (fun α _ => ⟨by simp, fun _ _ => by
      have := (hζ α).approx _ (proper_analytic_action_4 α)
      simpa using this⟩)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hrel
  show w.approximation_sequence (span_of_finset_pairwise Finset.univ fun α => (ζ α).Y fun o => X o α) _ _ _
  rcases Nat.eq_zero_or_pos N with hN | hN
  · rw [hrel.1 hN]
    have hN' : (Fintype.card σ : ℝ) = 0 := by exact_mod_cast hN
    rw [hN']
    exact ⟨0, by simpa using IsRat.zero_2 w.f_prime_additive, by simp⟩
  · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hr := hinv ((N : ℝ) - 1) (by linarith)
    refine additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono _ (hrel.2 hN le_rfl) ?_ ?_ ?_
    · show (N : ℝ) * sc.G + ((N : ℝ) - 1) / S ≤ N * (sc.G + 1)
      nlinarith
    · show (N : ℝ) * sc.G + ((N : ℝ) - 1) * K ≤ N * (sc.G + K)
      nlinarith
    · show (N : ℝ) * (1 / sc.T) + ((N : ℝ) - 1) / S ≤ N * ((1 / sc.T) + 1 / S)
      have : ((N : ℝ) - 1) / S ≤ N * (1 / S) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hS0.le
      linarith


end Aux

private theorem error_term_bound_tower_approximation {sc : sieve_parameter_context} {M : ℝ} (h_t_sq_ge_9 : (10 : ℝ) ^ 9 ≤ sc.T) (field_descent_to_valuation : 10 ^ 6 * sc.T ^ 3 ≤ sc.G)
    (h_ideal_gen_prop : sc.T ≤ sc.G) (h_mul_vec_zero : M ≤ sc.T ^ (1 / 1000 : ℝ)) (h_le_submodule : M ≤ sc.T) :
    M * (1 / sc.T + 1 / sc.G ^ 3) + 6 * (1 / sc.G ^ 2) ≤ 4 * zmod_equidistribution_main.sieve_decay_power sc 5 := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_t_sq_ge_9
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  obtain ⟨h_small_error, -⟩ := small_error_inequalities_zmod_approximation_bounds (M := M) (e := 0) h_t_sq_ge_9 field_descent_to_valuation h_ideal_gen_prop h_le_submodule le_rfl (by positivity)
  have tail_sum_lower_bound : 1 / sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have tail_sum_lower_bound_3 : M * (1 / sc.T) ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
    have h1 : M * (1 / sc.T) ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, ← one_div]
      exact mul_le_mul_of_nonneg_right h_mul_vec_zero (by positivity)
    have h2 : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ) = sc.T ^ ((1 / 1000 : ℝ) + -1) :=
      (Real.rpow_add valuation_subring_integral _ _).symm
    have h3 : sc.T ^ ((1 / 1000 : ℝ) + -1) ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
      unfold zmod_equidistribution_main.sieve_decay_power
      exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    linarith only [h1, h2, h3]
  have e : M * (1 / sc.T + 1 / sc.G ^ 3) + 6 * (1 / sc.G ^ 2) =
      M * (1 / sc.T) + (M * (0 + 1 / sc.G ^ 3) + 6 * (1 / sc.G ^ 2)) := by ring
  rw [e]
  linarith only [tail_sum_lower_bound_3, h_small_error, tail_sum_lower_bound]

set_option maxHeartbeats 800000 in
theorem existence_of_constant_for_main_result : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_real_value US zc : ℝ} {integral_fixed_point_structure Q q₁ select_dimension : ℕ} [NeZero integral_fixed_point_structure] [NeZero Q] [NeZero q₁]
    [NeZero select_dimension] {R₀ : ℕ},
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    Real.log integral_fixed_point_structure ≤ US → Real.log q₁ ≤ US → scaled_height h * total_step_count β r * sc.G ^ 2 + 2 ≤ R₀ →
    ∀ J : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η),
    ∀ ζ : ∀ x : integral_section_main Φ β r, structure_with_cell_distance_bound w sc q₁ ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η), (∀ x, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ x)) →
    ∀ i : Fin 3,
      approximable_by_ball (half_sum_def (β := β) (some (three_point_finset i)) Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
                           (R₀ / (Real.toNNReal (scaled_height h * total_step_count β r) : ℝ)) (4 * zmod_equidistribution_main.sieve_decay_power sc 5) ∧
        approximable_by_ball (half_sum_def (β := β) (some (three_point_finset i)) select_dimension (approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction))
          (R₀ / (Real.toNNReal (scaled_height h * total_step_count β r) : ℝ)) (4 * zmod_equidistribution_main.sieve_decay_power sc 5) := by
  refine ⟨4000, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc integral_fixed_point_structure Q q₁ select_dimension _ _ _ _ R₀ hN hR inverse_in_a_prime hl₁ hR₁ J ζ hζ
  have hE := hR.env
  have h_delta_bound_3 : 0 < total_step_count β r := by
    have := hN.h_r_ge_one_2
    unfold total_step_count
    omega
  set t : ℝ≥0 := Real.toNNReal (scaled_height h * total_step_count β r) with h_t_def_2
  obtain ⟨h_t_sq_ge_9, h_bound_chain, height_product_bound, field_descent_to_valuation⟩ := power_and_bound_chain hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1 hE.t_upper_bound hE.threshold_bound_5
  obtain ⟨hu0, coeff_zero_prod_2, hu_basis, h_u_le_pow13⟩ := fractional_power_properties_large_T hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  set u : ℝ := sc.T ^ (1 / 1000 : ℝ) with hu
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_t_sq_ge_9
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have h_ideal_gen_prop := sc.t_upper_bound
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := analytic_approx.trans h_ideal_gen_prop
  have h_min_spec : (0 : ℝ) < sc.G := lt_of_lt_of_le one_pos wronskian_valuation_bounds_2
  have sc_t_le_g_sq : sc.T ≤ sc.G ^ 2 := h_ideal_gen_prop.trans (le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num))
  set M : ℝ := (Fintype.card (integral_section_main Φ β r) : ℝ) with matrix_def_proof
  have h_mul_vec_zero : M ≤ u := hE.size_le_t_pow
  have h_le_submodule : M ≤ sc.T := h_mul_vec_zero.trans hu_basis
  have h_max_pos : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have h_log_le_u : Real.log integral_fixed_point_structure ≤ u := inverse_in_a_prime.trans hR.us_le_sc_bound
  have h_main_hypothesis : ∀ {L : ℝ}, L ≤ u → M * L ≤ u * u := fun hL =>
    (mul_le_mul_of_nonneg_left hL h_max_pos).trans (mul_le_mul_of_nonneg_right h_mul_vec_zero hu0)
  have h_sq_le_7 : u * u ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul hu_basis hu_basis hu0 valuation_subring_integral.le
  have H_product_rule : ∀ n : ℕ, Real.log (∏ _α : integral_section_main Φ β r, (n : ℝ)) = M * Real.log n := by
    intro n
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have hβ := hN.beta_pos_x
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.h_r_ge_one_2
  have r_le_ceiling : (r : ℝ) ≤ ceiling_step_count β r := by
    have h1 : 60 * (r : ℝ) / β ≤ ceiling_step_count β r := Nat.le_ceil _
    have h2 : (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      have := mul_le_mul_of_nonneg_left hN.beta_bound_4 hr0
      linarith only [this, hr0]
    linarith only [h1, h2]
  have h_theta_lower : (20 : ℝ) ≤ Θ := by
    have h1 := hR.inv_beta_le_theta
    have h2 : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ hβ]; linarith only [hN.beta_bound_4]
    linarith only [h1, h2]
  have h_scaled_bound_le_threshold : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ (by linarith only [h_theta_lower]) (by norm_num)) hE.theta_power_bound_5
  have h_rho_bound_7 : (total_step_count β r : ℝ) = ceiling_step_count β r + 2 * r := by simp [total_step_count]
  have h_nonneg_product_11 : (ceiling_step_count β r : ℝ) + 2 * r ≤ sc.T := by
    have h_right_ne_zero : (ceiling_step_count β r : ℝ) ≤ Θ := hR.ceiling_step_bound
    have h3 := mul_le_mul_of_nonneg_right h_theta_lower (by linarith only [h_theta_lower] : (0 : ℝ) ≤ Θ)
    have e : Θ * Θ = Θ ^ 2 := by ring
    linarith only [h_right_ne_zero, h3, e, h_scaled_bound_le_threshold, r_le_ceiling, h_theta_lower]
  have rho_cont_diff : (1 : ℝ) ≤ total_step_count β r := by rw [h_rho_bound_7]; linarith only [r_le_ceiling, hr1]
  have h_theta_bound_2 : (total_step_count β r : ℝ) ≤ sc.T := by rw [h_rho_bound_7]; exact h_nonneg_product_11
  have h_a_eq_rho_a_prime : 0 < scaled_height h * total_step_count β r := by
    unfold scaled_height; have := hN.h_pos; positivity
  have ht : 0 < t := by rw [h_t_def_2]; exact Real.toNNReal_pos.mpr h_a_eq_rho_a_prime
  have log_bound_32 : (t : ℝ) = scaled_height h * total_step_count β r := Real.coe_toNNReal _ h_a_eq_rho_a_prime.le
  have h_t_mem_t : sc.T ≤ (t : ℝ) := by
    rw [log_bound_32]
    refine height_product_bound.trans ?_
    unfold scaled_height
    have := hN.h_pos
    nlinarith only [rho_cont_diff, this]
  have tail_sum_lower_bound : 1 / sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have option_equiv_eq : sc.G ^ 2 ≤ R₀ / (t : ℝ) := by
    rw [le_div_iff₀ (by rw [log_bound_32]; exact h_a_eq_rho_a_prime), log_bound_32]
    have e : sc.G ^ 2 * (scaled_height h * total_step_count β r) = scaled_height h * total_step_count β r * sc.G ^ 2 := by ring
    linarith only [e, hR₁]
  have htT : (1 / t : ℝ) ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := (one_div_le_one_div_of_le valuation_subring_integral h_t_mem_t).trans tail_sum_lower_bound
  have h_log_nonneg_57 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos h_min_spec).trans (by linarith only)
  have sc_t_g_simplify : sc.T / (1 / sc.G ^ 2) = sc.T * sc.G ^ 2 := by field_simp
  have gamma_reduced_eq : Real.log (sc.T / (1 / sc.G ^ 2)) ≤ 3 * sc.G := by
    rw [sc_t_g_simplify]
    have h2 : sc.T * sc.G ^ 2 ≤ sc.G ^ 3 := by
      have := mul_le_mul_of_nonneg_right h_ideal_gen_prop (sq_nonneg sc.G)
      have e : sc.G * sc.G ^ 2 = sc.G ^ 3 := by ring
      linarith only [this, e]
    calc Real.log (sc.T * sc.G ^ 2) ≤ Real.log (sc.G ^ 3) := Real.log_le_log (by positivity) h2
      _ = 3 * Real.log sc.G := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * sc.G := by linarith only [h_log_nonneg_57]
  have l_pos : 0 ≤ Real.log (sc.T / (1 / sc.G ^ 2)) := by
    apply Real.log_nonneg
    rw [sc_t_g_simplify]
    exact one_le_mul_of_one_le_of_one_le analytic_approx (one_le_pow₀ wronskian_valuation_bounds_2)
  obtain ⟨poly_ineq_result, polynomial_ineq_witness, h_poly_ineq_3_2, poly_ineq_result_2, h_poly_ineq_4⟩ := polynomial_inequalities_in_T_G (T := sc.T) (G := sc.G) (M := M) (ρ := (total_step_count β r : ℝ))
    (L := Real.log (sc.T / (1 / sc.G ^ 2))) h_t_sq_ge_9 field_descent_to_valuation h_ideal_gen_prop h_max_pos h_le_submodule rho_cont_diff h_theta_bound_2 l_pos gamma_reduced_eq
  set K : ℝ := 10 ^ 4 * (M * (sc.G + 1) + 1) * Real.log (sc.G ^ 3) with hK
  obtain ⟨hK0, h_b_ne_one, log_weighted_ineq⟩ := log_weighted_inequalities (T := sc.T) (G := sc.G) (M := M) (ρ := (total_step_count β r : ℝ))
    h_t_sq_ge_9 field_descent_to_valuation h_ideal_gen_prop h_max_pos h_le_submodule rho_cont_diff h_theta_bound_2 hK
  have e2_intertwining : sc.e ≤ (sc.T ^ 2)⁻¹ :=
    hE.linear_log_cubic_bound.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by norm_num)))
  obtain ⟨h_small_error, small_error_bound⟩ := small_error_inequalities_zmod_approximation_bounds (M := M) h_t_sq_ge_9 field_descent_to_valuation h_ideal_gen_prop h_le_submodule sc.chain_edge_lengths_positive.le e2_intertwining
  have hr : matrix_word_data.parameter_constraints_predicate_height_bounds (sc.G ^ 20) (sc.G ^ 2) (1 / sc.G ^ 2) := by
    refine ⟨?_, ?_, ?_, ?_, le_rfl, ?_, ⟨sc.ω, ?_⟩⟩
    · linarith only [le_self_pow₀ wronskian_valuation_bounds_2 (show 20 ≠ 0 by norm_num), h_t_sq_ge_9, h_ideal_gen_prop]
    · linarith only [le_self_pow₀ wronskian_valuation_bounds_2 (show 2 ≠ 0 by norm_num), h_t_sq_ge_9, h_ideal_gen_prop]
    · exact pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
    · rw [← pow_mul]; exact pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
    · rw [div_le_one (by positivity)]; exact one_le_pow₀ wronskian_valuation_bounds_2
    · rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)) hE.g_power_le_omega
  have hpi := product_height_bound_zmod_approximation_bounds (w := w) (sc := sc) J (S := sc.G ^ 3) (K := K)
    (by linarith only [le_self_pow₀ wronskian_valuation_bounds_2 (show 3 ≠ 0 by norm_num), h_t_sq_ge_9, h_ideal_gen_prop])
    (by rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)) hE.g_power_le_omega) hK0 polynomial_ineq_witness h_b_ne_one le_rfl
  have tower_conditions_prod := product_of_tower_conditions (w := w) (sc := sc) ζ hζ (S := sc.G ^ 3) (K := K)
    (by linarith only [le_self_pow₀ wronskian_valuation_bounds_2 (show 3 ≠ 0 by norm_num), h_t_sq_ge_9, h_ideal_gen_prop])
    (by rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)) hE.g_power_le_omega) hK0 polynomial_ineq_witness h_b_ne_one le_rfl
  have h_e_sq_le_iterate : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := Real.rpow_nonneg valuation_subring_integral.le _
  have h_error_bound_7 := error_term_bound_tower_approximation h_t_sq_ge_9 field_descent_to_valuation h_ideal_gen_prop h_mul_vec_zero h_le_submodule
  intro i
  refine ⟨?_, ?_⟩
  · have hH : Real.log (∏ _α : integral_section_main Φ β r, (integral_fixed_point_structure : ℝ)) ≤ sc.T ^ 2 := by
      rw [H_product_rule]; exact (h_main_hypothesis h_log_le_u).trans h_sq_le_7
    have hl := spectral_character_approximation.main_sieve_estimate.box_covering_update_2.box_covering_update hr (some (three_point_finset i)) Q (Y := approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
      (σ := sc.T) hN.h_r_ge_one_2 analytic_approx sc_t_le_g_sq hH (h_theta_bound_2.trans sc_t_le_g_sq) poly_ineq_result h_poly_ineq_3_2 log_weighted_ineq hpi
    exact monotonicity_of_tower_approximation (spectral_character_approximation.canonical_submodule_pair.predicate_implies_scaled_inequality_component_bounds hl) (fun _ => rfl) (poly_ineq_result_2.trans option_equiv_eq)
      (by linarith only [h_small_error, tail_sum_lower_bound, h_e_sq_le_iterate])
  · have hH : Real.log (∏ _α : integral_section_main Φ β r, (q₁ : ℝ)) ≤ sc.T ^ 2 := by
      rw [H_product_rule]; exact (h_main_hypothesis (hl₁.trans hR.us_le_sc_bound)).trans h_sq_le_7
    have hl := spectral_character_approximation.main_sieve_estimate.box_covering_update_2.box_covering_update hr (some (three_point_finset i)) select_dimension (Y := approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction)
      (σ := sc.T) hN.h_r_ge_one_2 analytic_approx sc_t_le_g_sq hH (h_theta_bound_2.trans sc_t_le_g_sq) poly_ineq_result h_poly_ineq_3_2 log_weighted_ineq tower_conditions_prod
    exact monotonicity_of_tower_approximation (spectral_character_approximation.canonical_submodule_pair.predicate_implies_scaled_inequality_component_bounds hl) (fun _ => rfl) (poly_ineq_result_2.trans option_equiv_eq) h_error_bound_7

end spectral_character_approximation.tower_approximation
