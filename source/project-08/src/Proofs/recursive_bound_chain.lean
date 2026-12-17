import Proofs.diophantine_approximation_estimates
import Proofs.divisor_sum_formula_existence
import Proofs.diophantine_approximation_bounds_3
import Proofs.sieve_approximation_bounds_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension (pair_index_to_nat approximation_step_frobenius_approximation_convergence construct_matrix_family_sieve_approximation_bounds_2)
open bounded_height_framework.schanuel_constants_2 (growth_parameters scale_param inv_sq scaled_lambda ratio_mod_p)

namespace main_implication_four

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
    ∑ v : Fin (H + 2), (2 + (per_vertex_budget v : ℝ) * c) = 2 * ((H : ℝ) + 2) + (2 + (H : ℝ) / 2) * c := by
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, finite_sum_two_plus_k_half.sum_min_pow_div_eq]
  simp
  ring

theorem product_bound_via_chain {N S T a L B : ℝ} (hN : 0 ≤ N) (hT : 0 ≤ T) (ha : 0 ≤ a) (hS : S ≤ T * a) (hL : S - N ≤ L)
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

theorem product_bound_with_seventh_power {T c l J D₁ D₂ : ℝ} (valuation_subring_integral_2 : 0 ≤ T) (hT : T ≤ l) (hc0 : 0 ≤ c) (hc : c ≤ l)
    (obtain_extra : D₁ ≤ J ^ 2 / 2) (d_bound : D₂ ≤ J ^ 2 / 2) (hl : 2 ≤ l) (seven_le_j : l ^ 7 ≤ J) : T * (c * (D₁ + D₂ + l ^ 5)) ≤ J ^ 4 := by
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

theorem recursive_bound_chain {D S L F T c l D₁ D₂ σ : ℝ} (hD : D ≤ S + L * F + l ^ 15)
    (hS : S ≤ T * (c * (D₁ + D₂ + l ^ 5))) (hF : L * F ≤ L * (T * c * σ)) (h_continuous_2 : 1 ≤ T * c) (hl : 2 ≤ l) :
    D ≤ T * c * (D₁ + D₂ + σ * L + l ^ 21) := by
  have c1 : l ^ 5 + l ^ 15 ≤ l ^ 21 := symmetry_extension.power_sum_bound_sieve_approximation_bounds_2_2 hl 5 15
  have c2 : l ^ 15 ≤ T * c * l ^ 15 := le_mul_of_one_le_left (by positivity) h_continuous_2
  have matrix_divisibility_implies_subspace_preservation := mul_le_mul_of_nonneg_left c1 (show 0 ≤ T * c by linarith)
  nlinarith

end main_implication_four

open main_implication_four in
theorem main_implication_four_namespace_result : main_implication_four := by
  intro lemma_nat_inequality pair_from_finset red lines derivation_defect h_intro_72 K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW hj hQ nonvanishing_log_representation he₁ he₂ obtain_extra d_bound
  obtain ⟨hT, implies_hecke_eigenvec_and_sl2_triple_3, hbe, -⟩ := hW.ok
  have ht : 10 ^ 6 ≤ scale_param s := (bounded_height_framework.schanuel_constants_2.bound_by_million le_rfl).trans hT
  have hl : scale_param s ^ 20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans implies_hecke_eigenvec_and_sl2_triple_3
  have t1 : (1 : ℝ) ≤ scale_param s := by linarith
  have h_log_bound_19 : 10 ^ 6 ≤ s.lam := ht.trans ((le_self_pow₀ t1 (by norm_num)).trans hl)
  have hw := bounded_height_framework.schanuel_constants_2.eventually_iff_forall_good.1 bounded_height_framework.schanuel_constants_2.eventually_lambda_bound s hW.ok
  have h_remaining_assumption := bounded_height_framework.schanuel_constants_2.eventually_iff_forall_good.1 (bounded_height_framework.schanuel_constants_2.eventually_positive (C₀ := 10) le_rfl) s hW.ok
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
  choose hf hz h_sieve_weight hy hzy h_smul_eq_2 using boolean_component_weight
  have h_deriv_sum_bound : ∑ v, d.D (z v) ≤ s.J ^ 4 := hDz.trans (product_bound_with_seventh_power (by rw [valuation_subring_integral_2]; positivity)
    (by rw [valuation_subring_integral_2]; linarith) (by linarith) h_log_ratio obtain_extra d_bound (by linarith) seven_le_j)
  have h_main_bound := red z R Q hf hz hA hW.ok hQ hk hR nonvanishing_log_representation h_deriv_sum_bound
  obtain ⟨h_house_bound_m, log_height_rational_bound⟩ := symmetry_extension.sieve_main_estimate_sieve_approximation_bounds_2 hA hf hz hQ h_sieve_weight
  obtain ⟨_, rfl, h_approx_bound_10⟩ := bounded_height_framework.schanuel_constants_2.existence_of_bounding_constant_sieve_approximation_bounds_2 hA 2
  have transfer_prop_a : ((exists_dyadic_partition (scale_param s) + 2 : ℕ) : ℝ) ≤ s.lam ^ 2 := hk.trans (le_self_pow₀ (by linarith) two_ne_zero)
  have hhf := bounded_height_framework.schanuel_constants_2.eventually_iff_forall_good.1 h_approx_bound_10 s hW.ok (construct_matrix_family_sieve_approximation_bounds_2 z R hf hz) R Q hQ (fun _ => rfl) (fun _ => rfl) rfl transfer_prop_a hR
  generalize (construct_matrix_family_sieve_approximation_bounds_2 z R hf hz).ef (int_pair_to_rat_pair (Q, 1)) = h₀ at h_house_bound_m log_height_rational_bound hhf h_main_bound
  change d.D h₀ ≤ ∑ v, d.D (z v) + Real.log Q * (norm_from_origin h₀.shift_by_neg_mean * (∑ v, norm_from_origin (z v).shift_by_neg_mean - norm_from_origin h₀.shift_by_neg_mean)) + s.lam ^ 15
    at hhf
  push_cast at h_house_bound_m
  have hε0 : 0 ≤ ε₁ + ε₂ := add_nonneg (symmetry_extension.inverse_power_nonneg U.lift_single_arg h_remaining_assumption) (symmetry_extension.inverse_power_nonneg U.lift₂ h_remaining_assumption)
  have positive_definite_lattice_reduction_holds : scaled_lambda s 5 ≤ 10⁻¹ := by
    have h1 : (scale_param s)⁻¹ ≤ 10⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    exact (pow_le_of_le_one (by positivity) (h1.trans (by norm_num)) (by norm_num)).trans h1
  have hti : s.sc_inv_lam_pow_c 1 ≤ 10⁻¹ := by
    rw [Sc.sc_inv_lam_pow_c, pow_one]
    exact inv_anti₀ (by norm_num) (by linarith)
  obtain ⟨p, box_extension_bound, h_nonempty_3⟩ := (of_target.ramsey_and h_main_bound).almost_every_nonempty (by linarith) h_remaining_assumption
  have sieve_card_bound := lemma_nat_inequality hW p
  have h_frac_lt_five : ε₁ + ε₂ ≤ 2 * (scale_param s)⁻¹ ^ 5 := by
    have bounded_height_and_index_main_implication : scaled_lambda s 5 = (scale_param s)⁻¹ ^ 5 := rfl
    linarith
  obtain ⟨hν, product_rule_result, H_product_rule⟩ := h_intro_72 sieve_card_bound hj hε0 h_frac_lt_five
  have has_deriv_at_smul_single := (lines (𝒮 p) sieve_card_bound hj (U.pair_AD_satisfies p)).2
  have h_ih_result_3 := derivation_defect (r := r) (r₀ := 2) (fun v => A.res_functorial_map p.1 (y v)) (fun v => A.res_functorial_map p.1 (z v).shift_by_neg_mean) (Q : ℤ)
    sieve_card_bound hν has_deriv_at_smul_single product_rule_result fun v => ⟨(projection_preserves_mean_and_support p.1 (y v)).2.trans (hy v), (box_extension_bound v).trans (by linarith),
      (projection_preserves_mean_and_support p.1 _).1.trans (step_function_structure_entropy_decomposition_determinant.vanishes_orthogonal_pair_lattice_steps (sub_unit_measure_eq_one A) _),
      by rw [← adelic_structure.proj_smul_x]; exact (map_is_lipschitz_one_lattice_configuration_box_element p.1 _ _).trans (h_smul_eq_2 v)⟩
  have hr : r ≤ scaled_root_parameter (inv_sq s) s.lam j + (lo (inv_sq s) s.lam * (ε₁ + ε₂) + 5) := by
    have h1 : norm_from_origin (A.res_functorial_map p.1 (y 0)) ≤ dist (A.res_functorial_map p.1 (y 0)) ((𝒮 p).map_2 (U.x p 0)) + norm_from_origin ((𝒮 p).map_2 (U.x p 0)) :=
      dist_triangle _ _ _
    have h2 : norm_from_origin ((𝒮 p).map_2 (U.x p 0)) = scaled_root_parameter (inv_sq s) s.lam j := (has_deriv_at_smul_single _).1
    rw [(projection_preserves_mean_and_support p.1 (y 0)).2, hy 0] at h1
    linarith [box_extension_bound 0]
  have hS : ∑ v, norm_from_origin (z v).shift_by_neg_mean ≤ 2 * ((exists_dyadic_partition (scale_param s) : ℝ) + 2) + (2 + (exists_dyadic_partition (scale_param s) : ℝ) / 2) * r := by
    rw [← sum_of_linear_terms_closed_form]
    refine Finset.sum_le_sum fun v _ => ?_
    have h1 : norm_from_origin (z v).shift_by_neg_mean ≤ dist (z v).shift_by_neg_mean (per_vertex_budget v • y v) + norm_from_origin (per_vertex_budget v • y v) := dist_triangle _ _ _
    rw [norm_smul_normed_cone_structure, hy v] at h1
    linarith [h_smul_eq_2 v]
  have hza : ∑ v, dist (A.res_functorial_map p.1 (z v)) (A.res_functorial_map p.1 (z v).shift_by_neg_mean) ≤ 2 * ((exists_dyadic_partition (scale_param s) : ℝ) + 2) := by
    refine (Finset.sum_le_sum (g := fun _ => (2 : ℝ)) fun v _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring)
    rw [dist_comm]
    exact (symmetry_extension.dist_triangle_with_offset p.1 _ _).trans (by rw [dist_self]; linarith [h_sieve_weight v])
  have hD := (symmetry_extension.dist_triangle_with_offset p.1 h₀ _).trans (add_le_add h_house_bound_m ((h_nonempty_3 fun v => A.res_functorial_map p.1 (z v).shift_by_neg_mean).trans
    (add_le_add hza le_rfl)))
  have aux_result : norm_from_origin (morphism_evaluation_at_points p.1 (pair_index_to_nat _) (fun v => A.res_functorial_map p.1 (z v).shift_by_neg_mean) (Q : ℤ)) ≤
      norm_from_origin h₀.shift_by_neg_mean + dist (A.res_functorial_map p.1 h₀.shift_by_neg_mean) (morphism_evaluation_at_points p.1 (pair_index_to_nat _) (fun v => A.res_functorial_map p.1 (z v).shift_by_neg_mean) (Q : ℤ)) := by
    have h1 := dist_triangle (morphism_evaluation_at_points p.1 (pair_index_to_nat _) (fun v => A.res_functorial_map p.1 (z v).shift_by_neg_mean) (Q : ℤ)) (A.res_functorial_map p.1 h₀.shift_by_neg_mean) 0
    have h2 : dist (A.res_functorial_map p.1 h₀.shift_by_neg_mean) 0 = norm_from_origin h₀.shift_by_neg_mean := (projection_preserves_mean_and_support p.1 _).2
    have h3 := dist_comm (morphism_evaluation_at_points p.1 (pair_index_to_nat _) (fun v => A.res_functorial_map p.1 (z v).shift_by_neg_mean) (Q : ℤ)) (A.res_functorial_map p.1 h₀.shift_by_neg_mean)
    show dist _ 0 ≤ _
    linarith
  have hsa : ∑ v, norm_from_origin (A.res_functorial_map p.1 (z v).shift_by_neg_mean) = ∑ v, norm_from_origin (z v).shift_by_neg_mean :=
    Finset.sum_congr rfl fun v _ => (projection_preserves_mean_and_support p.1 _).2
  rw [hsa] at h_ih_result_3
  have h_intro_16 : error_bound_expression_main_result_estimates_2 (scale_param s) (inv_sq s) s.lam (scaled_root_parameter (inv_sq s) s.lam j) (lo (inv_sq s) s.lam * (ε₁ + ε₂) + 6) (2 * 2) +
      5 * ((exists_dyadic_partition (scale_param s) : ℝ) + 2) =
      error_bound_expression_main_result_estimates_2 (scale_param s) (inv_sq s) s.lam (scaled_root_parameter (inv_sq s) s.lam j) (lo (inv_sq s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    unfold error_bound_expression_main_result_estimates_2
    ring
  have hdiff : ∑ v, norm_from_origin (z v).shift_by_neg_mean - norm_from_origin h₀.shift_by_neg_mean ≤
      error_bound_expression_main_result_estimates_2 (scale_param s) (inv_sq s) s.lam (scaled_root_parameter (inv_sq s) s.lam j) (lo (inv_sq s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    linarith
  have hT : (0 : ℝ) ≤ card_sum_le_nq_pow_100 (scale_param s) := by rw [valuation_subring_integral_2]; positivity
  have h_lo_nonneg_2 : 0 ≤ lo (inv_sq s) s.lam := by linarith
  have hX : ∑ v, norm_from_origin (z v).shift_by_neg_mean ≤ card_sum_le_nq_pow_100 (scale_param s) * (scaled_root_parameter (inv_sq s) s.lam j + lo (inv_sq s) s.lam * (ε₁ + ε₂) + 14) := by
    rw [valuation_subring_integral_2]
    have := linear_bound_in_H_and_r h_alg_indep_apply (show r ≤ scaled_root_parameter (inv_sq s) s.lam j + lo (inv_sq s) s.lam * (ε₁ + ε₂) + 5 by linarith)
    linarith
  have h_wd_eq : 0 ≤ eval_option_pl_u (inv_sq s) := by linarith [hw.h_eta_bound_4, hw.pos]
  have eventually_near_zero_2 : (card_sum_le_nq_pow_100 (scale_param s) : ℝ) * lo (inv_sq s) s.lam * ratio_mod_p s =
      card_sum_le_nq_pow_100 (scale_param s) * ((1 + 3 / √(scale_param s)) * lo (inv_sq s) s.lam ^ 2 * eval_option_pl_u (inv_sq s)) := by
    rw [bounded_height_framework.schanuel_constants_2.ratio_mod_p]
    ring
  have hfac : norm_from_origin h₀.shift_by_neg_mean * (∑ v, norm_from_origin (z v).shift_by_neg_mean - norm_from_origin h₀.shift_by_neg_mean) ≤ card_sum_le_nq_pow_100 (scale_param s) * lo (inv_sq s) s.lam * ratio_mod_p s := by
    rw [eventually_near_zero_2]
    refine product_bound_via_chain dist_nonneg hT (by have := mul_nonneg h_lo_nonneg_2 hε0; linarith) hX hdiff H_product_rule (by positivity)
  have h_log_eq := mul_le_mul_of_nonneg_left hfac (Real.log_natCast_nonneg Q)
  refine ⟨h₀.shift_by_neg_mean, log_height_rational_bound.mono ?_ (hhf.trans ?_), ?_⟩
  · push_cast
    exact epsilon_sum_bound hk' hR (Nat.cast_nonneg _) (by linarith)
  · exact recursive_bound_chain le_rfl hDz h_log_eq card_lower_bound (by linarith)
  · refine (of_target.ramsey_and h_main_bound).mono (by linarith) fun q ⟨h₁, h₂⟩ => ?_
    have hkp : exists_dyadic_partition (scale_param s) + 2 ≤ (q.1 : ℕ) := by
      have : s.J ≤ s.J ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
      exact_mod_cast hk.trans ((l_sq_le_l_pow7.trans seven_le_j).trans (this.trans q.2.1))
    have hc := symmetry_extension.pair_index_injective (AlgebraicClosure (ZMod q.1)) q.1 hkp
    rw [dense_embedding_data.map_commutes_with_linear_combination _ hc]
    have h4 : ∑ v, dist (A.res_functorial_map q.1 (z v)) ((𝒮 q).map_2 (per_vertex_budget v • U.x q v)) ≤
        2 * ((exists_dyadic_partition (scale_param s) : ℝ) + 2) + (2 + (exists_dyadic_partition (scale_param s) : ℝ) / 2) * (lo (inv_sq s) s.lam * (ε₁ + ε₂) + 5) := by
      rw [← sum_of_linear_terms_closed_form]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [dense_embedding_data.map_preserves_nnneg_smul]
      have d1 := dist_triangle (A.res_functorial_map q.1 (z v)) (per_vertex_budget v • A.res_functorial_map q.1 (y v)) (per_vertex_budget v • (𝒮 q).map_2 (U.x q v))
      rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure] at d1
      have d2 : dist (A.res_functorial_map q.1 (z v)) (per_vertex_budget v • A.res_functorial_map q.1 (y v)) ≤ 2 := by
        rw [← adelic_structure.proj_smul_x]
        exact (map_is_lipschitz_one_lattice_configuration_box_element q.1 _ _).trans (hzy v)
      have d3 := mul_le_mul_of_nonneg_left (h₁ v) (NNReal.coe_nonneg (per_vertex_budget v))
      linarith
    have h5 := (symmetry_extension.dist_triangle_with_offset q.1 h₀ _).trans (add_le_add h_house_bound_m ((h₂ fun v => (𝒮 q).map_2 (per_vertex_budget v • U.x q v)).trans
      (add_le_add h4 le_rfl)))
    rw [valuation_subring_integral_2]
    have := linear_bound_in_H_and_r h_alg_indep_apply (le_refl (lo (inv_sq s) s.lam * (ε₁ + ε₂) + 5))
    linarith

end bounded_height_framework.E.main_result_estimates
