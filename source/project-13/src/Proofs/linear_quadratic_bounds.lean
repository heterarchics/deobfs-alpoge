import Proofs.main_result_estimates
import Proofs.midpoint_norm_estimates_2
import Proofs.sieve_approximation_bounds_6
import Proofs.sieve_approximation_bounds_2
import Proofs.approximation_cost_transfer

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension (pair_index_to_nat approximation_step_frobenius_approximation_convergence construct_matrix_family_sieve_approximation_bounds_2)
open bounded_height_framework.schanuel_constants_2 (growth_parameters scale_param inv_sq scaled_lambda ratio_mod_p)

namespace recursive_bound_chain_estimates

theorem eq_two_plus_half (t : ℝ) : (card_sum_le_nq_pow_100 t : ℝ) = 2 + (exists_dyadic_partition t : ℝ) / 2 := by
  simp [card_sum_le_nq_pow_100]

theorem plus_two_bounded_by_l {t l : ℝ} (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) : ((exists_dyadic_partition t + 2 : ℕ) : ℝ) ≤ l := by
  have h1 : (1 : ℝ) ≤ t := by linarith
  have hc : (exists_dyadic_partition t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
  have a : t ≤ t ^ 13 := le_self_pow₀ h1 (by norm_num)
  have b : 1 ≤ t ^ 7 := one_le_pow₀ h1
  have e : t ^ 20 = t ^ 7 * t ^ 13 := by ring
  push_cast
  nlinarith

theorem sum_of_linear_terms_closed_form (H : ℕ) (c : ℝ) :
    ∑ v : Fin (H + 2), (2 + (weight_nnratio v : ℝ) * c) = 2 * ((H : ℝ) + 2) + (2 + (H : ℝ) / 2) * c := by
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, finite_sum_two_plus_k_half.weight_nnratio_sum]
  simp
  ring

theorem h_S_h_upper_bound {N S T a L B : ℝ} (hN : 0 ≤ N) (hT : 0 ≤ T) (ha : 0 ≤ a) (hS : S ≤ T * a)
    (hL : S - N ≤ L)
    (hB : a * L ≤ B) (hB0 : 0 ≤ B) : N * (S - N) ≤ T * B := by
  rcases le_total (S - N) 0 with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h hN, mul_nonneg hT hB0]
  · calc N * (S - N) ≤ (T * a) * L := mul_le_mul (by linarith) hL h (by positivity)
      _ = T * (a * L) := by ring
      _ ≤ T * B := mul_le_mul_of_nonneg_left hB hT

theorem linear_bound_in_H_and_r {H r ν : ℝ} (hH : 0 ≤ H) (hr : r ≤ ν + 5) :
    2 * (H + 2) + (2 + H / 2) * r ≤ (2 + H / 2) * (ν + 14) := by
  nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 + H / 2 by positivity)]

theorem epsilon_sum_bound {H R l : ℝ} (hk : H + 2 ≤ l) (hR : R ≤ l ^ 2) (r_nonneg : 0 ≤ R) (hl : 3 ≤ l) :
    (H + 2) * R + 2 * (H + 2) ≤ l ^ 4 := by
  have a1 : (H + 2) * R ≤ l * l ^ 2 := mul_le_mul hk hR r_nonneg (by positivity)
  have a2 : l ≤ l ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have a3 := mul_le_mul_of_nonneg_right hl (show 0 ≤ l ^ 3 by positivity)
  nlinarith

theorem t_c_d1d2l5_le_j4 {T c l J D₁ D₂ : ℝ} (valuation_subring_integral_2 : 0 ≤ T) (hT : T ≤ l) (hc0 : 0 ≤ c) (hc : c ≤ l)
    (obtain_extra : D₁ ≤ J ^ 2 / 2) (d_bound : D₂ ≤ J ^ 2 / 2) (hl : 2 ≤ l) (seven_le_j : l ^ 7 ≤ J) :
        T * (c * (D₁ + D₂ + l ^ 5)) ≤ J ^ 4 := by
  have l_sq_le_l_pow7 : l ^ 2 ≤ l ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have left_kernel_of_one_minus_eps : 2 ≤ J := (le_self_pow₀ (by linarith) (by norm_num)).trans' hl |>.trans seven_le_j
  calc T * (c * (D₁ + D₂ + l ^ 5)) ≤ T * (c * (J ^ 2 + l ^ 5)) := by gcongr; linarith
    _ ≤ l * (l * (J ^ 2 + l ^ 5)) := by gcongr
    _ = l ^ 2 * J ^ 2 + l ^ 7 := by ring
    _ ≤ J * J ^ 2 + J := by gcongr; linarith
    _ ≤ J ^ 4 := by
        have e1 := mul_le_mul_of_nonneg_right left_kernel_of_one_minus_eps (show 0 ≤ J * J ^ 2 by positivity)
        have e2 : J ≤ J * J ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))
        have eval_rename_sum_inr_eq_aeval_map : J ^ 4 = J * (J * J ^ 2) := by ring
        linarith

theorem d_le_tcsigma_bound {D S L F T c l D₁ D₂ σ : ℝ} (hD : D ≤ S + L * F + l ^ 15)
    (hS : S ≤ T * (c * (D₁ + D₂ + l ^ 5))) (hF : L * F ≤ L * (T * c * σ)) (h_continuous : 1 ≤ T * c)
    (hl : 2 ≤ l) :
    D ≤ T * c * (D₁ + D₂ + σ * L + l ^ 21) := by
  have c1 : l ^ 5 + l ^ 15 ≤ l ^ 21 := symmetry_extension.power_sum_bound_sieve_approximation_bounds_2_2 hl 5 15
  have c2 : l ^ 15 ≤ T * c * l ^ 15 := le_mul_of_one_le_left (by positivity) h_continuous
  have matrix_divisibility_implies_subspace_preservation := mul_le_mul_of_nonneg_left c1 (show 0 ≤ T * c by linarith)
  nlinarith

end recursive_bound_chain_estimates

open recursive_bound_chain_estimates in
theorem five_hypothesis_conjunction_result : recursive_bound_chain_estimates := by
  intro lemma_nat_inequality pair_from_finset red lines recursive_weight h_intro_46 K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW hj hQ nonvanishing_log_representation he₁
      he₂ obtain_extra d_bound
  obtain ⟨hT, implies_hecke_eigenvec_and_sl2_triple_3, hbe, -⟩ := hW.ok
  have ht : 10 ^ 6 ≤ scale_param s := (bounded_height_framework.schanuel_constants_2.bound_by_million le_rfl).trans hT
  have hl : scale_param s ^ 20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans implies_hecke_eigenvec_and_sl2_triple_3
  have t1 : (1 : ℝ) ≤ scale_param s := by linarith
  have h_log_bound_13 : 10 ^ 6 ≤ s.lam := ht.trans ((le_self_pow₀ t1 (by norm_num)).trans hl)
  have hw := bounded_height_framework.schanuel_constants_2.sc_filter_eventually_iff.1 bounded_height_framework.schanuel_constants_2.eventually_satisfies_condition s hW.ok
  have h_remaining_assumption := bounded_height_framework.schanuel_constants_2.sc_filter_eventually_iff.1 (bounded_height_framework.schanuel_constants_2.prime_count_pos_eventually (C₀ := 10) le_rfl) s hW.ok
  have seven_le_j : s.lam ^ 7 ≤ s.J :=
    (pow_le_pow_right₀ (by linarith) (by have := K.h_be_lower_bound; omega)).trans hbe
  have l_sq_le_l_pow7 : s.lam ≤ s.lam ^ 7 := le_self_pow₀ (by linarith) (by norm_num)
  have left_kernel_of_one_minus_eps : 10 ^ 6 ≤ s.J := by linarith
  have hk : ((exists_dyadic_partition (scale_param s) + 2 : ℕ) : ℝ) ≤ s.lam := plus_two_bounded_by_l ht hl
  have hk' : (exists_dyadic_partition (scale_param s) : ℝ) + 2 ≤ s.lam := by exact_mod_cast hk
  have valuation_subring_integral_2 : (card_sum_le_nq_pow_100 (scale_param s) : ℝ) = 2 + (exists_dyadic_partition (scale_param s) : ℝ) / 2 := eq_two_plus_half _
  have h_alg_indep_apply : (0 : ℝ) ≤ exists_dyadic_partition (scale_param s) := Nat.cast_nonneg _
  have hlo : s.lam / 2 ≤ lo (inv_sq s) s.lam := hw.lower_endpoint_bound
  have h_log_ratio : lo (inv_sq s) s.lam ≤ s.lam := hw.lo_le
  have card_lower_bound : 1 ≤ (card_sum_le_nq_pow_100 (scale_param s) : ℝ) * lo (inv_sq s) s.lam := by rw [valuation_subring_integral_2]; nlinarith
  obtain ⟨y, z, R, r, hR, boolean_component_weight, hDz, of_target⟩ := pair_from_finset U hA hW hj obtain_extra d_bound
  choose hf hz h_sieve_weight hy hzy h_smul_eq using boolean_component_weight
  have h_deriv_sum_bound : ∑ v, d.D (z v) ≤ s.J ^ 4 := hDz.trans (t_c_d1d2l5_le_j4 (by rw [valuation_subring_integral_2]; positivity)
    (by rw [valuation_subring_integral_2]; linarith) (by linarith) h_log_ratio obtain_extra d_bound (by linarith) seven_le_j)
  have h_main_bound_2 := red z R Q hf hz hA hW.ok hQ hk hR nonvanishing_log_representation h_deriv_sum_bound
  obtain ⟨h_house_bound_m, log_height_rational_bound⟩ := symmetry_extension.sieve_main_estimate_sieve_approximation_bounds_2 hA hf hz hQ h_sieve_weight
  obtain ⟨_, rfl, h_approx_bound_12⟩ := bounded_height_framework.schanuel_constants_2.diophantine_approximation_bound_sieve_approximation_bounds_2_5 hA 2
  have transfer_prop_a : ((exists_dyadic_partition (scale_param s) + 2 : ℕ) : ℝ) ≤ s.lam ^ 2 :=
      hk.trans (le_self_pow₀ (by linarith) two_ne_zero)
  have hhf := bounded_height_framework.schanuel_constants_2.sc_filter_eventually_iff.1 h_approx_bound_12 s hW.ok (construct_matrix_family_sieve_approximation_bounds_2 z R hf hz) R Q hQ (fun _ => rfl)
      (fun _ => rfl) rfl transfer_prop_a hR
  generalize (construct_matrix_family_sieve_approximation_bounds_2 z R hf hz).ef (int_pair_to_rat_pair (Q, 1)) = h₀ at h_house_bound_m log_height_rational_bound hhf h_main_bound_2
  change d.D h₀ ≤ ∑ v, d.D (z v) + Real.log Q *
      (norm_from_origin h₀.shift_by_neg_mean * (∑ v, norm_from_origin (z v).shift_by_neg_mean - norm_from_origin h₀.shift_by_neg_mean)) + s.lam ^ 15
    at hhf
  push_cast at h_house_bound_m
  have hε0 : 0 ≤ ε₁ + ε₂ := add_nonneg (symmetry_extension.inverse_power_nonneg U.lift_single_arg h_remaining_assumption)
      (symmetry_extension.inverse_power_nonneg U.lift₂ h_remaining_assumption)
  have positive_definite_lattice_reduction_holds : scaled_lambda s 5 ≤ 10⁻¹ := by
    have h1 : (scale_param s)⁻¹ ≤ 10⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    exact (pow_le_of_le_one (by positivity) (h1.trans (by norm_num)) (by norm_num)).trans h1
  have hti : s.sc_inv_lam_pow_c 1 ≤ 10⁻¹ := by
    rw [Sc.sc_inv_lam_pow_c, pow_one]
    exact inv_anti₀ (by norm_num) (by linarith)
  obtain ⟨p, box_extension_bound, h_nonempty⟩ := (of_target.ramsey_and h_main_bound_2).almost_every_nonempty (by linarith) h_remaining_assumption
  have sieve_card_bound := lemma_nat_inequality hW p
  have h_frac_lt_five : ε₁ + ε₂ ≤ 2 * (scale_param s)⁻¹ ^ 5 := by
    have bounded_height_and_index_main_implication : scaled_lambda s 5 = (scale_param s)⁻¹ ^ 5 := rfl
    linarith
  obtain ⟨hν, product_rule_result, H_product_rule⟩ := h_intro_46 sieve_card_bound hj hε0 h_frac_lt_five
  have has_deriv_at_smul_single := (lines (𝒮 p) sieve_card_bound hj (U.bool_generator p)).2
  have h_ih_result_2 := recursive_weight (r := r) (r₀ := 2) (fun v => A.fiber_map_x p.1 (y v))
      (fun v => A.fiber_map_x p.1 (z v).shift_by_neg_mean) (Q : ℤ)
    sieve_card_bound hν has_deriv_at_smul_single product_rule_result fun v => ⟨(map_preserves_lattice_configuration_box_element_3 p.1 (y v)).2.trans (hy v),
        (box_extension_bound v).trans (by linarith),
      (map_preserves_lattice_configuration_box_element_3 p.1 _).1.trans (step_function_structure_entropy_decomposition_determinant.vanishes_orthogonal_pair_lattice_steps (sub_unit_measure_eq_one A) _),
      by rw [← adelic_structure.proj_smul_x]; exact (map_is_lipschitz_one_lattice_configuration_box_element p.1 _ _).trans (h_smul_eq v)⟩
  have hr : r ≤ scaled_root_parameter (inv_sq s) s.lam j + (lo (inv_sq s) s.lam * (ε₁ + ε₂) + 5) := by
    have h1 : norm_from_origin (A.fiber_map_x p.1 (y 0)) ≤ dist (A.fiber_map_x p.1 (y 0)) ((𝒮 p).map_2 (U.x p 0)) + norm_from_origin
        ((𝒮 p).map_2 (U.x p 0)) :=
      dist_triangle _ _ _
    have h2 : norm_from_origin ((𝒮 p).map_2 (U.x p 0)) = scaled_root_parameter (inv_sq s) s.lam j := (has_deriv_at_smul_single _).1
    rw [(map_preserves_lattice_configuration_box_element_3 p.1 (y 0)).2, hy 0] at h1
    linarith [box_extension_bound 0]
  have hS : ∑ v, norm_from_origin (z v).shift_by_neg_mean ≤ 2 * ((exists_dyadic_partition (scale_param s) : ℝ) + 2) +
      (2 + (exists_dyadic_partition (scale_param s) : ℝ) / 2) * r := by
    rw [← sum_of_linear_terms_closed_form]
    refine Finset.sum_le_sum fun v _ => ?_
    have h1 : norm_from_origin (z v).shift_by_neg_mean ≤ dist (z v).shift_by_neg_mean (weight_nnratio v • y v) + norm_from_origin (weight_nnratio v • y v) :=
        dist_triangle _ _ _
    rw [norm_smul_normed_cone_structure, hy v] at h1
    linarith [h_smul_eq v]
  have hza : ∑ v, dist (A.fiber_map_x p.1 (z v)) (A.fiber_map_x p.1 (z v).shift_by_neg_mean) ≤
      2 * ((exists_dyadic_partition (scale_param s) : ℝ) + 2) := by
    refine (Finset.sum_le_sum (g := fun _ => (2 : ℝ)) fun v _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring)
    rw [dist_comm]
    exact (symmetry_extension.dist_triangle_with_offset p.1 _ _).trans (by rw [dist_self]; linarith [h_sieve_weight v])
  have hD := (symmetry_extension.dist_triangle_with_offset p.1 h₀ _).trans
      (add_le_add h_house_bound_m ((h_nonempty fun v => A.fiber_map_x p.1 (z v).shift_by_neg_mean).trans
    (add_le_add hza le_rfl)))
  have aux_result : norm_from_origin (morphism_evaluation_at_points p.1 (pair_index_to_nat _) (fun v => A.fiber_map_x p.1 (z v).shift_by_neg_mean) (Q : ℤ)) ≤
      norm_from_origin h₀.shift_by_neg_mean + dist (A.fiber_map_x p.1 h₀.shift_by_neg_mean)
                       (morphism_evaluation_at_points p.1 (pair_index_to_nat _) (fun v => A.fiber_map_x p.1 (z v).shift_by_neg_mean) (Q : ℤ)) := by
    have h1 := dist_triangle (morphism_evaluation_at_points p.1 (pair_index_to_nat _) (fun v => A.fiber_map_x p.1 (z v).shift_by_neg_mean) (Q : ℤ))
        (A.fiber_map_x p.1 h₀.shift_by_neg_mean) 0
    have h2 : dist (A.fiber_map_x p.1 h₀.shift_by_neg_mean) 0 = norm_from_origin h₀.shift_by_neg_mean := (map_preserves_lattice_configuration_box_element_3 p.1 _).2
    have h3 := dist_comm (morphism_evaluation_at_points p.1 (pair_index_to_nat _) (fun v => A.fiber_map_x p.1 (z v).shift_by_neg_mean) (Q : ℤ))
        (A.fiber_map_x p.1 h₀.shift_by_neg_mean)
    show dist _ 0 ≤ _
    linarith
  have hsa : ∑ v, norm_from_origin (A.fiber_map_x p.1 (z v).shift_by_neg_mean) = ∑ v, norm_from_origin (z v).shift_by_neg_mean :=
    Finset.sum_congr rfl fun v _ => (map_preserves_lattice_configuration_box_element_3 p.1 _).2
  rw [hsa] at h_ih_result_2
  have h_intro_6 : error_bound_expression_main_result_estimates_3 (scale_param s) (inv_sq s) s.lam (scaled_root_parameter (inv_sq s) s.lam j)
      (lo (inv_sq s) s.lam * (ε₁ + ε₂) + 6) (2 * 2) +
      5 * ((exists_dyadic_partition (scale_param s) : ℝ) + 2) =
      error_bound_expression_main_result_estimates_3 (scale_param s) (inv_sq s) s.lam (scaled_root_parameter (inv_sq s) s.lam j)
          (lo (inv_sq s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    unfold error_bound_expression_main_result_estimates_3
    ring
  have hdiff : ∑ v, norm_from_origin (z v).shift_by_neg_mean - norm_from_origin h₀.shift_by_neg_mean ≤
      error_bound_expression_main_result_estimates_3 (scale_param s) (inv_sq s) s.lam (scaled_root_parameter (inv_sq s) s.lam j)
          (lo (inv_sq s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    linarith
  have hT : (0 : ℝ) ≤ card_sum_le_nq_pow_100 (scale_param s) := by rw [valuation_subring_integral_2]; positivity
  have h_lo_nonneg_2 : 0 ≤ lo (inv_sq s) s.lam := by linarith
  have hX : ∑ v, norm_from_origin (z v).shift_by_neg_mean ≤ card_sum_le_nq_pow_100 (scale_param s) *
      (scaled_root_parameter (inv_sq s) s.lam j + lo (inv_sq s) s.lam * (ε₁ + ε₂) + 14) := by
    rw [valuation_subring_integral_2]
    have := linear_bound_in_H_and_r h_alg_indep_apply (show r ≤ scaled_root_parameter (inv_sq s) s.lam j + lo (inv_sq s) s.lam *
        (ε₁ + ε₂) + 5 by linarith)
    linarith
  have h_wd_eq : 0 ≤ eval_option_pl_u (inv_sq s) := by linarith [hw.h_eta_bound_4, hw.pos]
  have eventually_near_zero_2 : (card_sum_le_nq_pow_100 (scale_param s) : ℝ) * lo (inv_sq s) s.lam * ratio_mod_p s =
      card_sum_le_nq_pow_100 (scale_param s) * ((1 + 3 / √(scale_param s)) * lo (inv_sq s) s.lam ^ 2 * eval_option_pl_u (inv_sq s)) := by
    rw [bounded_height_framework.schanuel_constants_2.ratio_mod_p]
    ring
  have hfac : norm_from_origin h₀.shift_by_neg_mean * (∑ v, norm_from_origin (z v).shift_by_neg_mean - norm_from_origin h₀.shift_by_neg_mean) ≤
      card_sum_le_nq_pow_100 (scale_param s) * lo (inv_sq s) s.lam * ratio_mod_p s := by
    rw [eventually_near_zero_2]
    refine h_S_h_upper_bound dist_nonneg hT (by have := mul_nonneg h_lo_nonneg_2 hε0; linarith) hX hdiff H_product_rule
        (by positivity)
  have h_log_eq := mul_le_mul_of_nonneg_left hfac (Real.log_natCast_nonneg Q)
  refine ⟨h₀.shift_by_neg_mean, log_height_rational_bound.mono ?_ (hhf.trans ?_), ?_⟩
  · push_cast
    exact epsilon_sum_bound hk' hR (Nat.cast_nonneg _) (by linarith)
  · exact d_le_tcsigma_bound le_rfl hDz h_log_eq card_lower_bound (by linarith)
  · refine (of_target.ramsey_and h_main_bound_2).mono (by linarith) fun q ⟨h₁, h₂⟩ => ?_
    have hkp : exists_dyadic_partition (scale_param s) + 2 ≤ (q.1 : ℕ) := by
      have : s.J ≤ s.J ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
      exact_mod_cast hk.trans ((l_sq_le_l_pow7.trans seven_le_j).trans (this.trans q.2.1))
    have hc := symmetry_extension.pair_index_injective (AlgebraicClosure (ZMod q.1)) q.1 hkp
    rw [dense_embedding_data.map_commutes_with_linear_combination _ hc]
    have h4 : ∑ v, dist (A.fiber_map_x q.1 (z v)) ((𝒮 q).map_2 (weight_nnratio v • U.x q v)) ≤
        2 * ((exists_dyadic_partition (scale_param s) : ℝ) + 2) + (2 + (exists_dyadic_partition (scale_param s) : ℝ) / 2) *
            (lo (inv_sq s) s.lam * (ε₁ + ε₂) + 5) := by
      rw [← sum_of_linear_terms_closed_form]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [dense_embedding_data.map_preserves_nnneg_smul]
      have d1 := dist_triangle (A.fiber_map_x q.1 (z v)) (weight_nnratio v • A.fiber_map_x q.1 (y v))
          (weight_nnratio v • (𝒮 q).map_2 (U.x q v))
      rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure] at d1
      have d2 : dist (A.fiber_map_x q.1 (z v)) (weight_nnratio v • A.fiber_map_x q.1 (y v)) ≤ 2 := by
        rw [← adelic_structure.proj_smul_x]
        exact (map_is_lipschitz_one_lattice_configuration_box_element q.1 _ _).trans (hzy v)
      have d3 := mul_le_mul_of_nonneg_left (h₁ v) (NNReal.coe_nonneg (weight_nnratio v))
      linarith
    have h5 := (symmetry_extension.dist_triangle_with_offset q.1 h₀ _).trans
        (add_le_add h_house_bound_m ((h₂ fun v => (𝒮 q).map_2 (weight_nnratio v • U.x q v)).trans
      (add_le_add h4 le_rfl)))
    rw [valuation_subring_integral_2]
    have := linear_bound_in_H_and_r h_alg_indep_apply (le_refl (lo (inv_sq s) s.lam * (ε₁ + ε₂) + 5))
    linarith

end bounded_height_framework.E.main_result_estimates

end

end

section

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension (pair_index_to_nat approximation_step_frobenius_approximation_convergence)
open bounded_height_framework.schanuel_constants_2 (growth_parameters scale_param inv_sq scaled_lambda ratio_mod_p)

namespace main_implication_five

theorem lo_lower_bound {t l : ℝ} (ht : 1 ≤ t) (hl : 0 ≤ l) : l / 2 ≤ lo (t⁻¹ ^ 2) l := by
  have h : t⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  rw [lo]
  nlinarith

theorem fourteen_over_lo_bound {t l : ℝ} (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) :
    14 / lo (t⁻¹ ^ 2) l + 3 * t⁻¹ ^ 8 ≤ inverse_fifth_root t / 2 := by
  have t0 : 0 < t := by linarith
  have t1 : 1 ≤ t := by linarith
  have hlo : t ^ 20 / 2 ≤ lo (t⁻¹ ^ 2) l := (div_le_div_of_nonneg_right hl (by norm_num)).trans
    (lo_lower_bound t1 ((pow_nonneg t0.le 20).trans hl))
  have x0 : 0 < t⁻¹ := inv_pos.2 t0
  have x1 : t⁻¹ ≤ 10⁻¹ ^ 6 := by rw [inv_pow]; exact inv_anti₀ (by positivity) ht
  have e1 : 14 / lo (t⁻¹ ^ 2) l ≤ 28 * t⁻¹ ^ 20 := by
    rw [div_le_iff₀ (by linarith [pow_pos t0 20]), inv_pow]
    calc (14 : ℝ) = 28 * (t ^ 20)⁻¹ * (t ^ 20 / 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have e2 : t⁻¹ ^ 6 ≤ inverse_fifth_root t := by
    have hs : √t ≤ t := Real.sqrt_le_iff.2 ⟨t0.le, by nlinarith⟩
    rw [inverse_fifth_root, pow_succ, div_eq_mul_inv]
    gcongr
  have eval_rename_sum_inr_eq_aeval_map : t⁻¹ ^ 20 ≤ t⁻¹ ^ 8 := pow_le_pow_of_le_one x0.le (x1.trans (by norm_num)) (by norm_num)
  have bounded_rational_projection_from_linear_map : 62 * t⁻¹ ^ 2 ≤ 1 := by
    have : t⁻¹ ^ 2 ≤ (10⁻¹ ^ 6) ^ 2 := by gcongr
    linarith [show (62 : ℝ) * (10⁻¹ ^ 6) ^ 2 ≤ 1 by norm_num]
  have bounded_height_and_index_main_implication : 31 * t⁻¹ ^ 8 ≤ t⁻¹ ^ 6 / 2 := by
    have : t⁻¹ ^ 8 = t⁻¹ ^ 6 * t⁻¹ ^ 2 := by ring
    rw [this]
    nlinarith [pow_pos x0 6]
  linarith

end main_implication_five

open main_implication_five in
theorem main_implication_five_hypotheses : main_implication_five := by
  intro lemma_nat_inequality def_X valuation_subring_triple_property K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW h_norm_bound_3 hj hQ nonvanishing_log_representation he₁ he₂ obtain_extra d_bound
  obtain ⟨h, log_height_rational_bound, good⟩ := def_X U hA hW hj hQ nonvanishing_log_representation he₁ he₂ obtain_extra d_bound
  obtain ⟨hT, implies_hecke_eigenvec_and_sl2_triple_3, -, -⟩ := hW.ok
  have ht : 10 ^ 6 ≤ scale_param s := (bounded_height_framework.schanuel_constants_2.bound_by_million le_rfl).trans hT
  have hl : scale_param s ^ 20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans implies_hecke_eigenvec_and_sl2_triple_3
  have l_ne_one : 1 ≤ s.lam := (one_le_pow₀ (by linarith)).trans hl
  have hL : s.lam / 2 ≤ lo (inv_sq s) s.lam := lo_lower_bound (by linarith) (by linarith)
  have iterated_tower_bounds_2 : (2 : ℝ) ≤ card_sum_le_nq_pow_100 (scale_param s) := by
    exact_mod_cast (le_self_add : (2 : ℝ≥0) ≤ 2 + exists_dyadic_partition (scale_param s) / 2)
  have l_pos : (0 : ℝ) < lo (inv_sq s) s.lam := by linarith
  have h_tl_upper_bound : 1 ≤ (card_sum_le_nq_pow_100 (scale_param s) : ℝ) * lo (inv_sq s) s.lam := by nlinarith
  have coe : (((card_sum_le_nq_pow_100 (scale_param s) * epsilon_bound_lo (inv_sq s) s.lam)⁻¹ : ℝ≥0) : ℝ) =
      ((card_sum_le_nq_pow_100 (scale_param s) : ℝ) * lo (inv_sq s) s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, epsilon_bound_lo, Real.coe_toNNReal _ l_pos.le]
  have kernel_nonzero : card_sum_le_nq_pow_100 (scale_param s) * epsilon_bound_lo (inv_sq s) s.lam ≠ 0 := by
    intro h0
    have := congrArg ((↑) : ℝ≥0 → ℝ) h0
    rw [NNReal.coe_mul, epsilon_bound_lo, Real.coe_toNNReal _ l_pos.le, NNReal.coe_zero] at this
    linarith
  refine ⟨(card_sum_le_nq_pow_100 (scale_param s) * epsilon_bound_lo (inv_sq s) s.lam)⁻¹ • h,
    (log_height_rational_bound.smul hA (card_sum_le_nq_pow_100 (scale_param s) * epsilon_bound_lo (inv_sq s) s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ h_tl_upper_bound)
  · rw [coe, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
  · have tr := valuation_subring_triple_property (𝒮 p) (Q : ℤ) (lemma_nat_inequality hW p) (h_norm_bound_3 p) hj (U.bool_generator p)
    have valuation_subring_integral_2 : card_sum_le_nq_pow_100 (scale_param s) ≠ 0 := by
      intro h0
      rw [h0, NNReal.coe_zero] at iterated_tower_bounds_2
      linarith
    set Z := morphism_evaluation_at_points p.1 (pair_index_to_nat (exists_dyadic_partition (scale_param s) + 2)) (fun v => weight_nnratio v • U.x p v) Q
    set b := (𝒮 p).T.interpolation j 1 (span_scaled_element (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.G j (U.E₂ p)
    have e0 : card_sum_le_nq_pow_100 (scale_param s) • span_single (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q =
        (card_sum_le_nq_pow_100 (scale_param s) * epsilon_bound_lo (inv_sq s) s.lam) • b := by
      rw [← smul_smul]
      rfl
    have e1 : (𝒮 p).map_2 b = (card_sum_le_nq_pow_100 (scale_param s) * epsilon_bound_lo (inv_sq s) s.lam)⁻¹ • (𝒮 p).map_2
        ((card_sum_le_nq_pow_100 (scale_param s) * epsilon_bound_lo (inv_sq s) s.lam) • b) := by
      rw [dense_embedding_data.map_preserves_nnneg_smul, smul_smul, inv_mul_cancel₀ kernel_nonzero, one_smul]
    have d2 : dist ((𝒮 p).map_2 Z) ((𝒮 p).map_2 ((card_sum_le_nq_pow_100 (scale_param s) * epsilon_bound_lo (inv_sq s) s.lam) • b)) ≤
        card_sum_le_nq_pow_100 (scale_param s) * (3 * lo (inv_sq s) s.lam * (inverse_fifth_root (scale_param s) + (scale_param s)⁻¹ ^ 8)) := by
      rw [← e0, dense_embedding_data.map_preserves_distance_core_morphism_isometry_2]
      calc dist Z _ = dist (card_sum_le_nq_pow_100 (scale_param s) • (card_sum_le_nq_pow_100 (scale_param s))⁻¹ • Z)
            (card_sum_le_nq_pow_100 (scale_param s) • span_single (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := by
            rw [smul_smul, mul_inv_cancel₀ valuation_subring_integral_2, one_smul]
        _ = card_sum_le_nq_pow_100 (scale_param s) * dist ((card_sum_le_nq_pow_100 (scale_param s))⁻¹ • Z) (span_single (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) :=
            normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure _ _ _
        _ ≤ _ := by gcongr; exact tr
    have key := fourteen_over_lo_bound ht hl
    have inv_log_sq_bound : inv_sq s = (scale_param s)⁻¹ ^ 2 := rfl
    rw [← inv_log_sq_bound] at key
    rw [adelic_structure.proj_smul_x, e1, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, coe]
    have triangular_map := dist_triangle (A.fiber_map_x p.1 h) ((𝒮 p).map_2 Z)
        ((𝒮 p).map_2 ((card_sum_le_nq_pow_100 (scale_param s) * epsilon_bound_lo (inv_sq s) s.lam) • b))
    rw [inv_mul_le_iff₀ (by linarith)]
    have one_minus_s_sq : 14 = lo (inv_sq s) s.lam * (14 / lo (inv_sq s) s.lam) := by field_simp
    have h_t_pos_2 : (0 : ℝ) < card_sum_le_nq_pow_100 (scale_param s) := by linarith
    have hsum : dist (A.fiber_map_x p.1 h) ((𝒮 p).map_2 Z) + card_sum_le_nq_pow_100 (scale_param s) *
        (3 * lo (inv_sq s) s.lam * (inverse_fifth_root (scale_param s) + (scale_param s)⁻¹ ^ 8)) ≤
        (card_sum_le_nq_pow_100 (scale_param s) : ℝ) * lo (inv_sq s) s.lam * (ε₁ + ε₂ + 7 / 2 * inverse_fifth_root (scale_param s)) := by
      have hp' : dist (A.fiber_map_x p.1 h) ((𝒮 p).map_2 Z) ≤
          card_sum_le_nq_pow_100 (scale_param s) * (lo (inv_sq s) s.lam * (ε₁ + ε₂) + 14) := hp
      rw [one_minus_s_sq] at hp'
      have : (card_sum_le_nq_pow_100 (scale_param s) : ℝ) * lo (inv_sq s) s.lam * (14 / lo (inv_sq s) s.lam + 3 * (scale_param s)⁻¹ ^ 8) ≤
          (card_sum_le_nq_pow_100 (scale_param s) : ℝ) * lo (inv_sq s) s.lam * (inverse_fifth_root (scale_param s) / 2) := by gcongr
      nlinarith
    linarith

end bounded_height_framework.E.main_result_estimates

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension normed_smul_metric_space
open bounded_height_framework.schanuel_constants_2 (growth_parameters scale_param inv_sq scaled_lambda ratio_mod_p)

private theorem inverse_power_six_lower_bound {t : ℝ} (ht : 1 ≤ t) : t⁻¹ ^ 6 ≤ inverse_fifth_root t := by
  have h₀ : 0 < t := by linarith
  have hs : √t ≤ t := Real.sqrt_le_iff.2 ⟨h₀.le, by nlinarith⟩
  have hs₀ : 0 < √t := Real.sqrt_pos.2 h₀
  rw [inverse_fifth_root, pow_succ, div_eq_mul_inv]
  gcongr

private theorem inverse_power_five_upper_bound {t : ℝ} (ht : 1 ≤ t) : inverse_fifth_root t ≤ t⁻¹ ^ 5 :=
  div_le_self (by positivity) (Real.one_le_sqrt.2 ht)

theorem main_implication_six_combine_fibres : main_implication_six := by
  intro fibre K A d C n j s _ _ _ 𝒮 z ε₁ ε₂ D₁ D₂ hA wide h_norm_bound_3 hj hz hzJ hε₁ hε₂ obtain_extra d_bound h₁ h₂
  have ok := wide.ok
  have implies_hecke_eigenvec_and_sl2_triple_3 := wide.exponent
  have h₀ : (10 : ℕ) ≤ 10 := le_rfl
  obtain ⟨c₂, rfl, lin_diff_eq⟩ := bounded_height_framework.schanuel_constants_2.eventually_approximation_with_cost_bound (n := n) hA h₀ 4
      (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega))
  have ev : ∀ {P : Sc → Prop}, (∀ᶠ s in bounded_height_framework.schanuel_constants_2.sc_filter, P s) → P s :=
      fun h => bounded_height_framework.schanuel_constants_2.sc_filter_eventually_iff.1 h s ok
  have lin_diff_eq := ev lin_diff_eq
  have vars_subset_s := ev (bounded_height_framework.schanuel_constants_2.distinct_implies_conclusion n (C₀ := 10) (by omega))
  have hloc := ev (bounded_height_framework.schanuel_constants_2.dense_subgroup_approximation n h₀ 1 (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega)))
  have implies_sieve_eventually := ev (bounded_height_framework.schanuel_constants_2.eventually_pseudorandom_implies_valid n (C₀ := 10) (by omega))
  obtain ⟨hΔ, -⟩ := ev (bounded_height_framework.schanuel_constants_2.combined_triple_inequality n (C₀ := 10) (by omega))
  obtain ⟨-, eventually_near_zero_2⟩ := ev bounded_height_framework.schanuel_constants_2.scaled_lo_bounded_by_lam
  have hti := ev (bounded_height_framework.schanuel_constants_2.iterated_one_le_value 8 6 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (by omega))
  obtain ⟨-, -, pos, -⟩ := ev bounded_height_framework.schanuel_constants_2.seqs_positive_antitone
  have hκ := ev (bounded_height_framework.schanuel_constants_2.lam_dominates_poly_in_t 2 7 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (by omega))
  have param_ineq_result := ev (bounded_height_framework.schanuel_constants_2.J_dominates_poly_in_lam 2 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))
      (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega)))
  obtain ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, h_compat⟩ := ev bounded_height_framework.schanuel_constants_2.ordering_chain_eventually
  have h_schanuel_eventually := ev (bounded_height_framework.schanuel_constants_2.sc_t_lower_bound_eventually 16 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)))
  have h21 : s.lam ^ 21 ≤ s.J := ok.good_scale_lam_pow_le_J (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega))
  have left_kernel_of_one_minus_eps : 16 ≤ s.J := h_schanuel_eventually.trans (main_result_with_hypotheses_padic_matrix_lie_algebra.trans h_compat)
  obtain ⟨hQ, -, nonvanishing_log_representation⟩ := exponential_log_bounds (show 0 ≤ z by linarith)
  have m₁ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have one : (fun p => (𝒮 p).T.interpolation j 1) = fun p => (𝒮 p).T.G (j + 1) := funext fun p => T_at_one_equals_G _ j
  have zero : ∀ p, (𝒮 p).T.interpolation j 0 = (𝒮 p).T.G j := fun p => by funext E; simp [tower_data_probabilistic_independence_bounds.interpolation, metric_convex_combination]
  set k := exists_dyadic_partition (scale_param s) + 2 with hk
  have approximation_step_ten := satisfies_probabilistic_independence_bounds_5 (J := s.J) (z := z / 2 + s.sc_log_nat_ceil_bound n 10) (by linarith) (by linarith) 0
  have sY := satisfies_probabilistic_independence_bounds_5 (J := s.J) (z := z - Real.log (floor_exp_half z)) (by linarith) (by linarith) 1
  obtain ⟨antisymmetric_bilinear_form, hg, h_k_exists⟩ := vars_subset_s z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  have exists_compatible_beta : (k : ℝ) ≤ s.lam := by
    have := Nat.ceil_lt_add_one (show 0 ≤ scale_param s ^ 7 by positivity)
    have h7 : (1 : ℝ) ≤ scale_param s ^ 7 := one_le_pow₀ (by linarith)
    simp only [hk, exists_dyadic_partition, Nat.cast_add, Nat.cast_ofNat]
    linarith
  choose g hg using fun v : Fin k => hg (pair_index_to_nat k v) (by
    simpa [pair_index_to_nat] using (Nat.cast_le.2 v.2.le).trans exists_compatible_beta)
  choose E' h_k_exists using h_k_exists
  choose E₁ E₂ bool_generator of_target hu using fun p => hloc p (𝒮 p).W ((𝒮 p).T.interpolation j 1) ((𝒮 p).T.G j) _ _
    (floor_exp_half z) (E' p) (T_satisfies _ hj m₁) (zero p ▸ T_satisfies _ hj m₀) (T_le_W _ hj m₁)
        (zero p ▸ T_le_W _ hj m₀) approximation_step_ten.implies_loc sY.implies_loc
    (implies_sieve_eventually z _ (by linarith) antisymmetric_bilinear_form) (h_k_exists p).1 (h_k_exists p).2.1 (h_k_exists p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ approximation_step_ten
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  let U : bounded_height_framework.schanuel_constants_2.mirror_pair_structure d 𝒮 j k 1 ε₁ ε₂ D₁ D₂ :=
      ⟨_, _, approximation_step_ten.implies_loc, sY.implies_loc, y₁, y₂, r₁, r₂, one ▸ l₁, l₂, g, E₁, E₂,
    bool_generator, fun p v => approximate_decomposition (by linarith) (bool_generator p) (of_target p) (hg v)⟩
  obtain ⟨w, log_height_rational_bound, h_main_bound_2⟩ := fibre (Q := floor_exp_half z) U hA wide h_norm_bound_3 hj hQ (by linarith) hε₁ hε₂ obtain_extra d_bound
  have t1 : 1 ≤ scale_param s := by linarith
  have h_inv_pow6_lower := inverse_power_six_lower_bound t1
  have h_snd_bound := inverse_power_five_upper_bound t1
  have bounded_height_and_index_main_implication : (scale_param s)⁻¹ ^ 5 ≤ 1 / 16 := by
    have : (scale_param s)⁻¹ ≤ 16⁻¹ := by gcongr
    calc (scale_param s)⁻¹ ^ 5 ≤ (scale_param s)⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 16 := by linarith
  have h_inv_bound : 8 * s.sc_inv_lam_pow_c 1 ≤ inverse_fifth_root (scale_param s) := hti.trans h_inv_pow6_lower
  have group_action_jet_smoothness : ratio_mod_p s * Real.log (floor_exp_half z) ≤ s.lam * s.J :=
    mul_le_mul eventually_near_zero_2 (by linarith) (Real.log_natCast_nonneg _) (by linarith)
  have h_pos_inv_lam_pow := pos 1
  have hfin := lin_diff_eq 𝒮 j 1 z _ _ (ε₁ + ε₂ + 4 * inverse_fifth_root (scale_param s)) _ _ w _ hj m₁
      (by linarith) antisymmetric_bilinear_form log_height_rational_bound ?_ h_main_bound_2 hu
    (by linarith) (by linarith) ?_
  · rw [one] at hfin
    refine bounded_height_framework.schanuel_constants_2.approximation_monotone_in_eps_D hfin le_rfl ?_
    have := power_sum_bound_sieve_approximation_bounds_2_2 (show 2 ≤ s.lam by linarith) 21 (30 * 4 + 77)
    norm_num at this ⊢
    linarith
  · have h₄ : 2 * s.lam ≤ s.J := by simpa using param_ineq_result
    have h₅ : s.lam * s.J ≤ s.J ^ 2 / 2 := by nlinarith
    have h₆ : s.J ≤ s.J ^ 2 / 2 := by nlinarith
    linarith
  · have : scaled_lambda s 5 = (scale_param s)⁻¹ ^ 5 := rfl
    linarith

end bounded_height_framework.E.main_result_estimates

end

end
