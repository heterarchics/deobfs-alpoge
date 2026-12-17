module

public import Proofs.zmod_sieve_equidistribution
import Proofs.transport_shift_bounds
import Proofs.entropy_distance_bounds
import Proofs.bracket_norm_bounds
import Proofs.shear_matrix_equidistribution

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.shifted_evaluation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context}

private theorem dist_bound_shifted_argument {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q a)
    {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) {Δ : Type} [Fintype Δ] {Z : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hXZ : Indep X Z)
    (hH : H Z ≤ sc.G) (infinite_place_coefficient_data : Δ → ℤ) {τ₀ : ℝ} (h_tau0_nonneg : τ₀ ≤ 1 / 4) (hκ : ∀ c, |(infinite_place_coefficient_data c : ℝ)| ≤ τ₀ * q) {ϱ : ℝ≥0} (h_kernel_cond : ϱ ≤ 1) (product_ge_one : ∀ μ, a 0 μ ≤ ϱ) :
    dist (J.Y (shift_label X (infinite_place_coefficient_data ∘ Z)) ⊞₂ ϱ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) (J.Y X ⊞₂ ϱ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) ≤
      50 * sc.e + 20 * entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hX' : uniform_random_variable (shift_label X (infinite_place_coefficient_data ∘ Z)) :=
    (Indep.rel_update hX hXZ fun c => Equiv.addRight ((infinite_place_coefficient_data c : ℤ) : ZMod q)).1
  have hτ : 0 < sc.τ := sc.tau_positive_2
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have he : 0 < sc.e := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 := le_trans sc.linear_log_cubic_bound (by rw [div_le_one (by linarith)]; linarith)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have h1 : sc.e / sc.T ≤ 1 / 100 := by
      rw [div_le_iff₀ (by linarith)]; linarith only [he1, hT]
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
    linarith [sc.tau_le_bound_2]
  have h_sqrt_nonneg : 0 ≤ entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  by_cases hε : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2
  swap
  ·
    push_neg at hε
    have hn₁ := main_construction_data_additive_combinatorics_sieve.field_sieve_data.ball_bounds w J hX'
    have hn₂ := main_construction_data_additive_combinatorics_sieve.field_sieve_data.ball_bounds w J hX
    have hd : dist (J.Y (shift_label X (infinite_place_coefficient_data ∘ Z)) ⊞₂ ϱ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) (J.Y X ⊞₂ ϱ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) ≤
        4 * √sc.T := by
      refine le_trans (op_lipschitz _ _ _ _) ?_
      rw [dist_self, add_zero]
      refine le_trans (dist_triangle _ 0 _) ?_
      rw [dist_comm 0]
      change norm_from_origin _ + norm_from_origin _ ≤ _
      linarith
    have epsilon_minus_one_mem : 2 * τ₀ + 2 * sc.τ ≤ 1 := by linarith
    have h_binomial_expansion : 0 ≤ Real.binEntropy (2 * τ₀ + 2 * sc.τ) := Real.binEntropy_nonneg (by linarith) epsilon_minus_one_mem
    have hs : √(sc.T / 4) ≤ entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T :=
      Real.sqrt_le_sqrt (by nlinarith only [h_binomial_expansion, hε, hT])
    have h_matroid_closure_2 : √(sc.T / 4) = √sc.T / 2 := by
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have h_mul_le_26 : 0 ≤ √sc.T := Real.sqrt_nonneg _
    linarith
  have h_ae_nonsingular : sc.ω.weight_exception_sum_bound (1 / 2) fun P =>
      dist (w.A.field_map P (J.Y (shift_label X (infinite_place_coefficient_data ∘ Z))) ⊞₂ w.A.field_map P (ϱ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z))
        (w.A.field_map P (J.Y X) ⊞₂ w.A.field_map P (ϱ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z)) ≤
          2 * sc.e + 4 * entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.weight_exception_sum_bound sc.e _ := J.names _ hX'
    have n₂ : sc.ω.weight_exception_sum_bound sc.e _ := J.names X hX
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω n₁ n₂)
      (by linarith [le_trans sc.linear_log_cubic_bound (one_div_le_one_div_of_le (by norm_num) sc.sc_T_lower_bound)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
    obtain ⟨E, trunc_error_bound, h_indep_29, hE, h_k_exists_2⟩ := field_reduction_single hX hXZ infinite_place_coefficient_data hκ ((P : ℕ) ^ sc.n)
    obtain ⟨E'', h_inclusion_matrix⟩ := v_mod_p_reduction (m := ((P : ℕ) ^ sc.n)) hX'
    have integrality_iff_real_cast : ((((P : ℕ) ^ sc.n) : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ zero_character_bounded_denominator]; push_cast
      have h_find_spec : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_diag _
      linarith only [h_find_spec, J.hat]
    have h_remaining_27 : τ₀ * q / q = τ₀ := by field_simp
    rw [h_remaining_27] at h_k_exists_2
    have proper_analytic_data_20 : uniform_random_variable (fun ω => E ω + ((infinite_place_coefficient_data (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) :=
      (Indep.rel_update trunc_error_bound h_indep_29 fun c => Equiv.addRight ((infinite_place_coefficient_data c : ℤ) : ZMod ((P : ℕ) ^ sc.n))).1
    have d₁ := h₁ E'' ⟨h_inclusion_matrix.1, by linarith [h_inclusion_matrix.2]⟩
    have d₂ := h₂ E ⟨trunc_error_bound, by linarith⟩
    have hcone : w.parallel_set P sc.n a (fun ω => E ω + ((infinite_place_coefficient_data (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        ϱ • kernel_quotient_path_construction (w.A.res P) Z = w.parallel_set P sc.n a E ⊞₂ ϱ • kernel_quotient_path_construction (w.A.res P) Z := by
      simp only [main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos h7]
      rw [← (w.core P).localized_construction one_point_weighted_sum_probabilistic_independence_bounds, ← (w.core P).nnonneg_smul, ← (w.core P).additive_probabilistic_independence_bounds, ← (w.core P).additive_probabilistic_independence_bounds]
      congr 1
      have := additive_combinatorics_sieve.Cone.cone_independent_shift_invariance (w.sys P h7) (fun c => ((infinite_place_coefficient_data c : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.iterative_join
        (ϱ := ϱ) (fun μ _ => product_ge_one μ) trunc_error_bound h_indep_29
      exact this
    have hp : probability_x (fun ω => E'' ω - (E ω + ((infinite_place_coefficient_data (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤ 2 * τ₀ + 2 * sc.τ := by
      have h0 := modular_update_probability.nonneg_modular_update_probability (fun ω => E ω + ((infinite_place_coefficient_data (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) ≠
        slice_by_fixed_q ((P : ℕ) ^ sc.n) (lift_vec_to_O (shift_label X (infinite_place_coefficient_data ∘ Z))) ω)
      have : probability_x (fun ω => E'' ω - (E ω + ((infinite_place_coefficient_data (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤
          probability_x (fun ω => E'' ω ≠ slice_by_fixed_q ((P : ℕ) ^ sc.n) (lift_vec_to_O (shift_label X (infinite_place_coefficient_data ∘ Z))) ω) +
            probability_x (fun ω => E ω + ((infinite_place_coefficient_data (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) ≠ slice_by_fixed_q ((P : ℕ) ^ sc.n) (lift_vec_to_O (shift_label X (infinite_place_coefficient_data ∘ Z))) ω) :=
        modular_update_probability.measure_subadditivity_union (fun ω h1 h2 h3 => h3 (by push_neg at h1 h2; rw [h1, h2, sub_self]))
      linarith [h_inclusion_matrix.2]
    have h_log_decomposition : Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have log_witness_bound : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by positivity) h_diag
      have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
      linarith only [sc.log_bound_34, mul_le_mul_of_nonneg_left log_witness_bound quadratic_form_real_part_nonnegativity]
    have log_nonneg_4 : 0 ≤ Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hH : H (fun ω => E'' ω - (E ω + ((infinite_place_coefficient_data (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)))) ≤
        Real.binEntropy (probability_x fun ω => E'' ω - (E ω + ((infinite_place_coefficient_data (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) +
          (probability_x fun ω => E'' ω - (E ω + ((infinite_place_coefficient_data (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) *
            Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      entropy_bound_by_cardinality (modular_update_probability.loc_pair_fst_snd h_inclusion_matrix.1.1 proper_analytic_data_20.1 (fun a b => a - b)) 0
    have hp0 := modular_update_probability.nonneg_modular_update_probability (fun ω => E'' ω - (E ω + ((infinite_place_coefficient_data (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0)
    have h_binomial_expansion : Real.binEntropy (probability_x fun ω => E'' ω - (E ω + ((infinite_place_coefficient_data (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ hp
    have hmul := mul_le_mul hp h_log_decomposition log_nonneg_4 (by linarith)
    have infimum_related_value : dist (w.parallel_set P sc.n a E'') (w.parallel_set P sc.n a (fun ω => E ω + ((infinite_place_coefficient_data (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)))) ≤
        4 * entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T := by
      simp only [main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos h7]
      rw [(w.core P).core_map_is_isometry.dist_eq]
      refine le_trans (additive_combinatorics_sieve.Cone.cone_lipschitz_bound (w.sys P h7) J.iterative_join (ϱ := ϱ) (fun μ _ => product_ge_one μ) h_inclusion_matrix.1 proper_analytic_data_20) ?_
      have hs := Real.sqrt_le_sqrt (show H (fun ω => E'' ω - (E ω + ((infinite_place_coefficient_data (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)))) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T by linarith)
      have le_2 : (ϱ : ℝ) ≤ 1 := by exact_mod_cast h_kernel_cond
      have hs0 := Real.sqrt_nonneg (H fun ω => E'' ω - (E ω + ((infinite_place_coefficient_data (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))))
      have rho_pos_3 : (0 : ℝ) ≤ ϱ := ϱ.coe_nonneg
      unfold entropy_growth_bound
      nlinarith
    rw [w.A.commutes_with_smul, projection_commutes_with_local_section P one_point_weighted_sum_probabilistic_independence_bounds]
    calc dist (w.A.field_map P (J.Y (shift_label X (infinite_place_coefficient_data ∘ Z))) ⊞₂ ϱ • kernel_quotient_path_construction (w.A.res P) Z) (w.A.field_map P (J.Y X) ⊞₂ ϱ • kernel_quotient_path_construction (w.A.res P) Z)
        ≤ dist (w.A.field_map P (J.Y (shift_label X (infinite_place_coefficient_data ∘ Z))) ⊞₂ ϱ • kernel_quotient_path_construction (w.A.res P) Z) (w.parallel_set P sc.n a E'' ⊞₂ ϱ • kernel_quotient_path_construction (w.A.res P) Z) +
          dist (w.parallel_set P sc.n a E'' ⊞₂ ϱ • kernel_quotient_path_construction (w.A.res P) Z)
            (w.parallel_set P sc.n a (fun ω => E ω + ((infinite_place_coefficient_data (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ ϱ • kernel_quotient_path_construction (w.A.res P) Z) +
          dist (w.parallel_set P sc.n a (fun ω => E ω + ((infinite_place_coefficient_data (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ ϱ • kernel_quotient_path_construction (w.A.res P) Z)
            (w.A.field_map P (J.Y X) ⊞₂ ϱ • kernel_quotient_path_construction (w.A.res P) Z) := dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add (le_trans (op_lipschitz _ _ _ _) ?_) (le_trans (op_lipschitz _ _ _ _) ?_)) ?_
          · rw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [dist_self]; exact add_le_add infimum_related_value le_rfl
          · rw [hcone]
            refine le_trans (op_lipschitz _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e + 4 * entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.sc_T_lower_bound sc.t_upper_bound
  have hF0 : (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z).step_mean = 0 := (w.A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes (kernel_quotient_valid one_point_weighted_sum_probabilistic_independence_bounds)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have growth_lower_bound : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := local_field_predicate_bound w one_point_weighted_sum_probabilistic_independence_bounds hsq he he1 (by rw [growth_lower_bound]; exact hH)
  rw [growth_lower_bound] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have le_2 : (ϱ : ℝ) ≤ 1 := by exact_mod_cast h_kernel_cond
  have obtain_f_parts := main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w (main_construction_data_additive_combinatorics_sieve.approximation_sequence.smul w hFa ϱ) (mul_le_of_le_one_left (by positivity) le_2)
    (mul_le_of_le_one_left (by positivity) le_2) (mul_le_of_le_one_left he.le le_2)
  have h_comp_ne_zero : (ϱ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hF0, mul_zero]
  have key := w.approx_homomorphism_lipschitz_transfer sc (J.approx _ hX') (J.approx X hX) h_comp_ne_zero obtain_f_parts
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) h_ae_nonsingular
  linarith

private theorem bound_on_exponential_sum {x T : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ x) (hx : x ≤ 4 / T ^ 4) :
    entropy_growth_bound x T ≤ 4 / (T * √T) := by
  have valuation_subring_integral : 0 < T := by linarith
  have cumulative_implication : 0 < T ^ 4 := pow_pos valuation_subring_integral 4
  have implies_chain_step : 0 < T ^ 3 := pow_pos valuation_subring_integral 3
  have hx1 : x ≤ 1 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 4
    exact hx.trans (by rw [div_le_one cumulative_implication]; norm_num at h; linarith)
  have hb := binomial_entropy_power_bound h0 hx1
  have im_lower_bound_relaxation : x ^ ((3 : ℝ) / 4) ≤ 3 / T ^ 3 := by
    have h1 := Real.rpow_le_rpow h0 hx (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [Real.div_rpow (by norm_num) cumulative_implication.le] at h1
    have h2 : (T ^ 4 : ℝ) ^ ((3 : ℝ) / 4) = T ^ 3 := by
      rw [← Real.rpow_natCast T 4, ← Real.rpow_mul valuation_subring_integral.le]
      norm_num
    have h3 : (4 : ℝ) ^ ((3 : ℝ) / 4) ≤ 3 := by
      have h4 : ((4 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = 64 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      have h5 : 0 ≤ (4 : ℝ) ^ ((3 : ℝ) / 4) := by positivity
      by_contra hc
      push_neg at hc
      have reduction_coordinate_height_dichotomy := pow_lt_pow_left₀ hc (by norm_num) (by norm_num : (4 : ℕ) ≠ 0)
      rw [h4] at reduction_coordinate_height_dichotomy
      norm_num at reduction_coordinate_height_dichotomy
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_right h3 implies_chain_step.le)
  have h_prod_ne_zero : x * T ≤ 4 / T ^ 3 := by
    have type_nonempty : T ≠ 0 := valuation_subring_integral.ne'
    calc x * T ≤ 4 / T ^ 4 * T := mul_le_mul_of_nonneg_right hx valuation_subring_integral.le
      _ = 4 / T ^ 3 := by field_simp
  have hs : (4 / (T * √T)) ^ 2 = 16 / T ^ 3 := by
    rw [div_pow, mul_pow, Real.sq_sqrt valuation_subring_integral.le]
    ring
  have hsum : Real.binEntropy x + x * T ≤ (4 / (T * √T)) ^ 2 := by
    rw [hs]
    have e1 : 3 * (3 / T ^ 3) = 9 / T ^ 3 := by ring
    have e2 : 9 / T ^ 3 + 4 / T ^ 3 ≤ 16 / T ^ 3 := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) implies_chain_step.le
    nlinarith
  unfold entropy_growth_bound
  calc √(Real.binEntropy x + x * T) ≤ √((4 / (T * √T)) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 4 / (T * √T) := Real.sqrt_sq (div_nonneg (by norm_num) (mul_nonneg valuation_subring_integral.le (Real.sqrt_nonneg _)))

theorem dist_bound_main_estimate (hT : sieve_condition sc) {Q : ℕ} [NeZero Q] (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc Q a) {θ : ℝ≥0} (h_14 : ∀ m μ, a m μ ≤ θ) {A : product_finite_type → ZMod Q}
    (hA : uniform_random_variable A) {Δ : Type} [Fintype Δ] {β : product_finite_type → Δ} (hβ : Loc β) (height_bound_witness_2 : Indep A β)
    (hH : H β ≤ sc.T ^ (1 / 1000 : ℝ)) (κ : Δ → ℤ) (hκ : ∀ d, |(κ d : ℝ)| * sc.T ^ 4 ≤ Q) :
    dist (J.Y (shift_label A (κ ∘ β)) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β) (J.Y A ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β) ≤
      sieve_decay_power sc 1 := by
  have valuation_subring_integral : 0 < sc.T := by linarith [sc.sc_T_lower_bound]
  have h_sc_lower_bound : 100 ≤ sc.T := sc.sc_T_lower_bound
  have he := sc.chain_edge_lengths_positive
  have h_iterate_sum_bound : (10 : ℝ) ^ 12 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  obtain ⟨s, h_s_def⟩ : ∃ s : ℝ, s = sc.T ^ ((1 : ℝ) / 6) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [h_s_def]; exact Real.rpow_nonneg valuation_subring_integral.le _
  have h_dual_pair : s ^ 6 = sc.T := by
    rw [h_s_def, ← Real.rpow_mul_natCast valuation_subring_integral.le]
    norm_num
  have s_lt_r_bound : 100 ≤ s := by
    by_contra hlt
    push_neg at hlt
    have h := pow_lt_pow_left₀ hlt hs0 (by norm_num : (6 : ℕ) ≠ 0)
    rw [h_dual_pair] at h
    have : (100 : ℝ) ^ 6 = 10 ^ 12 := by norm_num
    linarith
  have h_sqrt_pos_2 : 0 < s := by linarith
  have half_pow_sq : √sc.T = s ^ 3 := by
    rw [← h_dual_pair, show s ^ 6 = (s ^ 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have h_sum_bound_3 : sieve_decay_power sc 1 = (s ^ 2)⁻¹ := by
    unfold sieve_decay_power
    rw [pow_one, Real.rpow_neg valuation_subring_integral.le]
    congr 1
    rw [h_s_def, ← Real.rpow_mul_natCast valuation_subring_integral.le]
    norm_num
  have exp_neg9_bound : sc.e ≤ (s ^ 9)⁻¹ := by
    have h_pow_le_pow_48 : sc.T ^ (-20 : ℝ) = (s ^ 120)⁻¹ := by
      rw [Real.rpow_neg valuation_subring_integral.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← h_dual_pair, ← pow_mul]
    have h := hT.2.2
    rw [h_pow_le_pow_48] at h
    exact h.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num)))
  obtain ⟨τ₀, h_tau0_def⟩ : ∃ τ₀ : ℝ, τ₀ = 1 / sc.T ^ 4 := ⟨_, rfl⟩
  have cumulative_implication : 0 < sc.T ^ 4 := pow_pos valuation_subring_integral 4
  have h_tau_nonneg : 0 ≤ τ₀ := by rw [h_tau0_def]; positivity
  have hκ' : ∀ d, |(κ d : ℝ)| ≤ τ₀ * Q := fun d => by
    have h := hκ d
    rw [h_tau0_def, one_div, ← div_eq_inv_mul, le_div_iff₀ cumulative_implication]
    linarith
  have h_tau0_nonneg : τ₀ ≤ 1 / 4 := by
    rw [h_tau0_def]
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) h_sc_lower_bound 4
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by norm_num at h; linarith)
  have hx : 2 * τ₀ + 2 * sc.τ ≤ 4 / sc.T ^ 4 := by
    have hτ := sc.tau_le_bound_2
    have he1 : sc.e ≤ 1 := le_trans sc.linear_log_cubic_bound (by rw [div_le_one valuation_subring_integral]; linarith)
    have h1 : (sc.e / sc.T) ^ 4 ≤ 1 / sc.T ^ 4 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right (pow_le_one₀ he.le he1) cumulative_implication.le
    have h2 : 2 * (1 / sc.T ^ 4) + 2 * (1 / sc.T ^ 4) = 4 / sc.T ^ 4 := by ring
    rw [h_tau0_def]
    linarith
  have hf := bound_on_exponential_sum h_sc_lower_bound (by linarith [sc.tau_positive_2]) hx
  have h_disjoint_surj_4 : 50 * sc.e + 20 * entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T ≤ 130 * (s ^ 9)⁻¹ := by
    have h : 4 / (sc.T * √sc.T) = 4 * (s ^ 9)⁻¹ := by
      rw [half_pow_sq, ← h_dual_pair, ← pow_add]
      ring
    rw [h] at hf
    linarith
  have h_apply_3 : H β ≤ sc.T := by
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ sc.T) (by norm_num : (1 / 1000 : ℝ) ≤ 1)
    rw [Real.rpow_one] at h
    exact hH.trans h
  have hHG : H β ≤ sc.G := h_apply_3.trans sc.t_upper_bound
  have hA' : uniform_random_variable (shift_label A (κ ∘ β)) := (Indep.rel_update hA height_bound_witness_2 fun c => Equiv.addRight ((κ c : ℤ) : ZMod Q)).1
  have hinv : ∀ k : ℕ, (s ^ k)⁻¹ = s⁻¹ ^ k := fun k => (inv_pow s k).symm
  have hu0 : 0 < s⁻¹ := inv_pos.2 h_sqrt_pos_2
  have hu : s⁻¹ ≤ 1 / 100 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) s_lt_r_bound
  rw [h_sum_bound_3]
  rcases le_or_gt θ 1 with hθ | hθ
  · have h := dist_bound_shifted_argument J hA hβ height_bound_witness_2 hHG κ h_tau0_nonneg hκ' hθ (fun μ => h_14 0 μ)
    have h7 : 130 * s⁻¹ ^ 7 ≤ 1 := by
      have := pow_le_pow_left₀ hu0.le hu 7
      nlinarith
    have key : 130 * (s ^ 9)⁻¹ ≤ (s ^ 2)⁻¹ := by
      rw [hinv, hinv]
      have h2 := pow_pos hu0 2
      calc 130 * s⁻¹ ^ 9 = (130 * s⁻¹ ^ 7) * s⁻¹ ^ 2 := by ring
        _ ≤ 1 * s⁻¹ ^ 2 := mul_le_mul_of_nonneg_right h7 h2.le
        _ = s⁻¹ ^ 2 := one_mul _
    linarith
  · have h1 := main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_with_tau0 w J hA hβ height_bound_witness_2 hHG κ h_tau0_nonneg hκ'
    have hn : |norm_from_origin (J.Y (shift_label A (κ ∘ β))) ^ 2 - norm_from_origin (J.Y A) ^ 2| ≤ 0 := by
      rw [show norm_from_origin (J.Y (shift_label A (κ ∘ β))) = norm_from_origin (J.Y A) from spectral_character_approximation.matrix_word_data.y_image_constant J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction _ _ hA' hA]
      simp
    have hr := spectral_character_approximation.jacobian_chart_compatibility_lifting.scaled_distance_squared_bound w.A.toadmissible_structure_entropy_decomposition_determinant hβ hA.1 height_bound_witness_2 (J.mean _ hA') (J.mean _ hA)
      (zero_implies_vanishing_under_hypothesis w.A.prod (J.mean _ hA)) (J.fix _ hA) h_apply_3 (main_construction_data_additive_combinatorics_sieve.field_sieve_data.ball_bounds w J hA')
      (main_construction_data_additive_combinatorics_sieve.field_sieve_data.ball_bounds w J hA) h1 hn hθ.le
    rw [half_pow_sq] at hr
    have det_w_nonzero : 0 ≤ 50 * sc.e + 20 * entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T := by
      have := Real.sqrt_nonneg (Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T)
      unfold entropy_growth_bound
      linarith
    have h3 : 4 * (50 * sc.e + 20 * entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T) * s ^ 3 ≤ 520 * s⁻¹ ^ 6 := by
      have h := mul_le_mul_of_nonneg_right h_disjoint_surj_4 (by positivity : (0 : ℝ) ≤ 4 * s ^ 3)
      have e1 : 130 * (s ^ 9)⁻¹ * (4 * s ^ 3) = 520 * s⁻¹ ^ 6 := by
        rw [hinv]
        field_simp
        ring
      nlinarith
    have h4 : 520 * s⁻¹ ^ 6 ≤ (s⁻¹ ^ 2) ^ 2 := by
      have h2 : 520 * s⁻¹ ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ hu0.le hu 2
        nlinarith
      have h5 := pow_pos hu0 4
      calc 520 * s⁻¹ ^ 6 = (520 * s⁻¹ ^ 2) * s⁻¹ ^ 4 := by ring
        _ ≤ 1 * s⁻¹ ^ 4 := mul_le_mul_of_nonneg_right h2 h5.le
        _ = (s⁻¹ ^ 2) ^ 2 := by ring
    rw [hinv]
    have hsq : dist (J.Y (shift_label A (κ ∘ β)) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β) (J.Y A ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant β) ^ 2 ≤
        (s⁻¹ ^ 2) ^ 2 := by linarith
    exact (pow_le_pow_iff_left₀ dist_nonneg (pow_pos hu0 2).le two_ne_zero).1 hsq

end spectral_character_approximation.zmod_equidistribution_main.shifted_evaluation_bounds
