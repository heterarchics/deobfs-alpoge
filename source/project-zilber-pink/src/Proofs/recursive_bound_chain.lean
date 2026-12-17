import Proofs.diophantine_approximation_estimates
import Proofs.divisor_sum_formula_existence
import Proofs.diophantine_approximation_bounds_9
import Proofs.sieve_approximation_bounds_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension (negated_fin_embedding scaled_ker_projection mk_elstructure_from_family)
open bounded_height_framework.schanuel_constants_2 (OpSubgroupStructure trace_norm_weight inv_sq scaled_lambda sc_bound_coefficient)

namespace main_implication_four

theorem eq_two_plus_half (t : ℝ) : (graph_inl_surjective t : ℝ) = 2 + (ceiling_of_t_to_seventh t : ℝ) / 2 := by
  simp [graph_inl_surjective]

theorem nat_exp_growth_bound {t l : ℝ} (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) : ((ceiling_of_t_to_seventh t + 2 : ℕ) : ℝ) ≤ l := by
  have h1 : (1 : ℝ) ≤ t := by linarith
  have hc : (ceiling_of_t_to_seventh t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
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

theorem product_bound_c_times_three_Q_pow_thirteen {H R l : ℝ} (hk : H + 2 ≤ l) (hR : R ≤ l ^ 2) (r_nonneg : 0 ≤ R) (hl : 3 ≤ l) :
    (H + 2) * R + 2 * (H + 2) ≤ l ^ 4 := by
  have a1 : (H + 2) * R ≤ l * l ^ 2 := mul_le_mul hk hR r_nonneg (by positivity)
  have a2 : l ≤ l ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have a3 := mul_le_mul_of_nonneg_right hl (show 0 ≤ l ^ 3 by positivity)
  nlinarith

theorem product_bound_with_seventh_power {T c l J D₁ D₂ : ℝ} (valuation_subring_integral : 0 ≤ T) (hT : T ≤ l) (hc0 : 0 ≤ c) (hc : c ≤ l)
    (obtain_extra_2 : D₁ ≤ J ^ 2 / 2) (d_bound : D₂ ≤ J ^ 2 / 2) (hl : 2 ≤ l) (seven_le_j : l ^ 7 ≤ J) : T * (c * (D₁ + D₂ + l ^ 5)) ≤ J ^ 4 := by
  have l_sq_le_l_pow7 : l ^ 2 ≤ l ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have left_kernel_of_one_minus_eps : 2 ≤ J := (le_self_pow₀ (by linarith) (by norm_num)).trans' hl |>.trans seven_le_j
  calc T * (c * (D₁ + D₂ + l ^ 5)) ≤ T * (c * (J ^ 2 + l ^ 5)) := by gcongr; linarith
    _ ≤ l * (l * (J ^ 2 + l ^ 5)) := by gcongr
    _ = l ^ 2 * J ^ 2 + l ^ 7 := by ring
    _ ≤ J * J ^ 2 + J := by gcongr; linarith
    _ ≤ J ^ 4 := by
        have e1 := mul_le_mul_of_nonneg_right left_kernel_of_one_minus_eps (show 0 ≤ J * J ^ 2 by positivity)
        have e2 : J ≤ J * J ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))
        have g_inverse_lipschitz : J ^ 4 = J * (J * J ^ 2) := by ring
        linarith

theorem recursive_bound_chain {D S L F T c l D₁ D₂ σ : ℝ} (hD : D ≤ S + L * F + l ^ 15)
    (hS : S ≤ T * (c * (D₁ + D₂ + l ^ 5))) (hF : L * F ≤ L * (T * c * σ)) (h_continuous_4 : 1 ≤ T * c) (hl : 2 ≤ l) :
    D ≤ T * c * (D₁ + D₂ + σ * L + l ^ 21) := by
  have c1 : l ^ 5 + l ^ 15 ≤ l ^ 21 := symmetry_extension.power_sum_bound_sieve_approximation_bounds_2_3 hl 5 15
  have c2 : l ^ 15 ≤ T * c * l ^ 15 := le_mul_of_one_le_left (by positivity) h_continuous_4
  have abs_le_one_cases := mul_le_mul_of_nonneg_left c1 (show 0 ≤ T * c by linarith)
  nlinarith

end main_implication_four

open main_implication_four in
theorem main_implication_four_namespace_result : main_implication_four := by
  intro jacobian_u_bound_exp select_by_onepoint red lines codimension_irreducible_component_dimension_3 h_intro_118 K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW hj hQ nonvanishing_log_representation he₁ he₂ obtain_extra_2 d_bound
  obtain ⟨hT, implies_hecke_eigenvec_and_sl2_triple_3, hbe, -⟩ := hW.ok
  have ht : 10 ^ 6 ≤ trace_norm_weight s := (bounded_height_framework.schanuel_constants_2.bound_by_million le_rfl).trans hT
  have hl : trace_norm_weight s ^ 20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans implies_hecke_eigenvec_and_sl2_triple_3
  have t1 : (1 : ℝ) ≤ trace_norm_weight s := by linarith
  have h_log_bound_30 : 10 ^ 6 ≤ s.lam := ht.trans ((le_self_pow₀ t1 (by norm_num)).trans hl)
  have hw := bounded_height_framework.schanuel_constants_2.eventually_iff_forall_good.1 bounded_height_framework.schanuel_constants_2.eventually_sieve_approximation_bounds_2 s hW.ok
  have h_remaining_assumption := bounded_height_framework.schanuel_constants_2.eventually_iff_forall_good.1 (bounded_height_framework.schanuel_constants_2.eventually_positive (C₀ := 10) le_rfl) s hW.ok
  have seven_le_j : s.lam ^ 7 ≤ s.J :=
    (pow_le_pow_right₀ (by linarith) (by have := K.h_be_lower_bound; omega)).trans hbe
  have l_sq_le_l_pow7 : s.lam ≤ s.lam ^ 7 := le_self_pow₀ (by linarith) (by norm_num)
  have left_kernel_of_one_minus_eps : 10 ^ 6 ≤ s.J := by linarith
  have hk : ((ceiling_of_t_to_seventh (trace_norm_weight s) + 2 : ℕ) : ℝ) ≤ s.lam := nat_exp_growth_bound ht hl
  have hk' : (ceiling_of_t_to_seventh (trace_norm_weight s) : ℝ) + 2 ≤ s.lam := by exact_mod_cast hk
  have valuation_subring_integral : (graph_inl_surjective (trace_norm_weight s) : ℝ) = 2 + (ceiling_of_t_to_seventh (trace_norm_weight s) : ℝ) / 2 := eq_two_plus_half _
  have h_alg_indep_apply : (0 : ℝ) ≤ ceiling_of_t_to_seventh (trace_norm_weight s) := Nat.cast_nonneg _
  have hlo : s.lam / 2 ≤ lo (inv_sq s) s.lam := hw.lower_endpoint_bound
  have h_log_ratio : lo (inv_sq s) s.lam ≤ s.lam := hw.lo_le
  have card_lower_bound_2 : 1 ≤ (graph_inl_surjective (trace_norm_weight s) : ℝ) * lo (inv_sq s) s.lam := by rw [valuation_subring_integral]; nlinarith
  obtain ⟨y, z, R, r, hR, boolean_component_weight, hDz, Z_satisfies_relation⟩ := select_by_onepoint U hA hW hj obtain_extra_2 d_bound
  choose hf hz h_sieve_weight_2 hy hzy h_smul_eq using boolean_component_weight
  have h_deriv_sum_bound : ∑ v, d.D (z v) ≤ s.J ^ 4 := hDz.trans (product_bound_with_seventh_power (by rw [valuation_subring_integral]; positivity)
    (by rw [valuation_subring_integral]; linarith) (by linarith) h_log_ratio obtain_extra_2 d_bound (by linarith) seven_le_j)
  have h_main_bound_2 := red z R Q hf hz hA hW.ok hQ hk hR nonvanishing_log_representation h_deriv_sum_bound
  obtain ⟨h_house_bound_m, log_height_rational_bound⟩ := symmetry_extension.main_estimate_with_constraints hA hf hz hQ h_sieve_weight_2
  obtain ⟨_, rfl, h_approx_bound_22⟩ := bounded_height_framework.schanuel_constants_2.depth_bound_eventually hA 2
  have transfer_prop_a : ((ceiling_of_t_to_seventh (trace_norm_weight s) + 2 : ℕ) : ℝ) ≤ s.lam ^ 2 := hk.trans (le_self_pow₀ (by linarith) two_ne_zero)
  have hhf := bounded_height_framework.schanuel_constants_2.eventually_iff_forall_good.1 h_approx_bound_22 s hW.ok (mk_elstructure_from_family z R hf hz) R Q hQ (fun _ => rfl) (fun _ => rfl) rfl transfer_prop_a hR
  generalize (mk_elstructure_from_family z R hf hz).box_sum_over_finite_set (imag_det_def (Q, 1)) = h₀ at h_house_bound_m log_height_rational_bound hhf h_main_bound_2
  change d.D h₀ ≤ ∑ v, d.D (z v) + Real.log Q * (p_adic_norm_formula h₀.is_rat_of * (∑ v, p_adic_norm_formula (z v).is_rat_of - p_adic_norm_formula h₀.is_rat_of)) + s.lam ^ 15
    at hhf
  push_cast at h_house_bound_m
  have hε0 : 0 ≤ ε₁ + ε₂ := add_nonneg (symmetry_extension.inverse_j_fifth_nonneg U.lift_single_arg h_remaining_assumption) (symmetry_extension.inverse_j_fifth_nonneg U.lift₂ h_remaining_assumption)
  have positive_definite_lattice_reduction_holds : scaled_lambda s 5 ≤ 10⁻¹ := by
    have h1 : (trace_norm_weight s)⁻¹ ≤ 10⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    exact (pow_le_of_le_one (by positivity) (h1.trans (by norm_num)) (by norm_num)).trans h1
  have hti : s.sc_inv_lam_pow_c 1 ≤ 10⁻¹ := by
    rw [Sc.sc_inv_lam_pow_c, pow_one]
    exact inv_anti₀ (by norm_num) (by linarith)
  obtain ⟨p, box_extension_bound, h_nonempty_4⟩ := (Z_satisfies_relation.tower_le_prod h_main_bound_2).dense_nonempty (by linarith) h_remaining_assumption
  have sieve_card_bound := jacobian_u_bound_exp hW p
  have h_frac_lt_five : ε₁ + ε₂ ≤ 2 * (trace_norm_weight s)⁻¹ ^ 5 := by
    have bounded_height_and_index_main_implication : scaled_lambda s 5 = (trace_norm_weight s)⁻¹ ^ 5 := rfl
    linarith
  obtain ⟨hν, product_rule_result, H_product_rule⟩ := h_intro_118 sieve_card_bound hj hε0 h_frac_lt_five
  have has_deriv_at_smul_single := (lines (𝒮 p) sieve_card_bound hj (U.equiv_extension_preserves_injectivity p)).2
  have h_ih_result_6 := codimension_irreducible_component_dimension_3 (r := r) (r₀ := 2) (fun v => A.field_map p.1 (y v)) (fun v => A.field_map p.1 (z v).is_rat_of) (Q : ℤ)
    sieve_card_bound hν has_deriv_at_smul_single product_rule_result fun v => ⟨(map_preserves_lattice_configuration_box_element_3 p.1 (y v)).2.trans (hy v), (box_extension_bound v).trans (by linarith),
      (map_preserves_lattice_configuration_box_element_3 p.1 _).1.trans (step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero (submodule_index_one A) _),
      by rw [← matroid_structure_entropy_decomposition_determinant_3.proj_smul_x]; exact (map_is_lipschitz_one_lattice_configuration_box_element p.1 _ _).trans (h_smul_eq v)⟩
  have hr : r ≤ scaled_root_parameter (inv_sq s) s.lam j + (lo (inv_sq s) s.lam * (ε₁ + ε₂) + 5) := by
    have h1 : p_adic_norm_formula (A.field_map p.1 (y 0)) ≤ dist (A.field_map p.1 (y 0)) ((𝒮 p).core_morphism_map (U.x p 0)) + p_adic_norm_formula ((𝒮 p).core_morphism_map (U.x p 0)) :=
      dist_triangle _ _ _
    have h2 : p_adic_norm_formula ((𝒮 p).core_morphism_map (U.x p 0)) = scaled_root_parameter (inv_sq s) s.lam j := (has_deriv_at_smul_single _).1
    rw [(map_preserves_lattice_configuration_box_element_3 p.1 (y 0)).2, hy 0] at h1
    linarith [box_extension_bound 0]
  have hS : ∑ v, p_adic_norm_formula (z v).is_rat_of ≤ 2 * ((ceiling_of_t_to_seventh (trace_norm_weight s) : ℝ) + 2) + (2 + (ceiling_of_t_to_seventh (trace_norm_weight s) : ℝ) / 2) * r := by
    rw [← sum_of_linear_terms_closed_form]
    refine Finset.sum_le_sum fun v _ => ?_
    have h1 : p_adic_norm_formula (z v).is_rat_of ≤ dist (z v).is_rat_of (weight_nnratio v • y v) + p_adic_norm_formula (weight_nnratio v • y v) := dist_triangle _ _ _
    rw [norm_smul_nnreal, hy v] at h1
    linarith [h_smul_eq v]
  have hza : ∑ v, dist (A.field_map p.1 (z v)) (A.field_map p.1 (z v).is_rat_of) ≤ 2 * ((ceiling_of_t_to_seventh (trace_norm_weight s) : ℝ) + 2) := by
    refine (Finset.sum_le_sum (g := fun _ => (2 : ℝ)) fun v _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring)
    rw [dist_comm]
    exact (symmetry_extension.triangle_inequality_with_shift p.1 _ _).trans (by rw [dist_self]; linarith [h_sieve_weight_2 v])
  have hD := (symmetry_extension.triangle_inequality_with_shift p.1 h₀ _).trans (add_le_add h_house_bound_m ((h_nonempty_4 fun v => A.field_map p.1 (z v).is_rat_of).trans
    (add_le_add hza le_rfl)))
  have aux_result : p_adic_norm_formula (one_point_weighted_sum_probabilistic_independence_bounds p.1 (negated_fin_embedding _) (fun v => A.field_map p.1 (z v).is_rat_of) (Q : ℤ)) ≤
      p_adic_norm_formula h₀.is_rat_of + dist (A.field_map p.1 h₀.is_rat_of) (one_point_weighted_sum_probabilistic_independence_bounds p.1 (negated_fin_embedding _) (fun v => A.field_map p.1 (z v).is_rat_of) (Q : ℤ)) := by
    have h1 := dist_triangle (one_point_weighted_sum_probabilistic_independence_bounds p.1 (negated_fin_embedding _) (fun v => A.field_map p.1 (z v).is_rat_of) (Q : ℤ)) (A.field_map p.1 h₀.is_rat_of) 0
    have h2 : dist (A.field_map p.1 h₀.is_rat_of) 0 = p_adic_norm_formula h₀.is_rat_of := (map_preserves_lattice_configuration_box_element_3 p.1 _).2
    have h3 := dist_comm (one_point_weighted_sum_probabilistic_independence_bounds p.1 (negated_fin_embedding _) (fun v => A.field_map p.1 (z v).is_rat_of) (Q : ℤ)) (A.field_map p.1 h₀.is_rat_of)
    show dist _ 0 ≤ _
    linarith
  have hsa : ∑ v, p_adic_norm_formula (A.field_map p.1 (z v).is_rat_of) = ∑ v, p_adic_norm_formula (z v).is_rat_of :=
    Finset.sum_congr rfl fun v _ => (map_preserves_lattice_configuration_box_element_3 p.1 _).2
  rw [hsa] at h_ih_result_6
  have h_intro_24 : error_bound_expression_main_result_estimates_2 (trace_norm_weight s) (inv_sq s) s.lam (scaled_root_parameter (inv_sq s) s.lam j) (lo (inv_sq s) s.lam * (ε₁ + ε₂) + 6) (2 * 2) +
      5 * ((ceiling_of_t_to_seventh (trace_norm_weight s) : ℝ) + 2) =
      error_bound_expression_main_result_estimates_2 (trace_norm_weight s) (inv_sq s) s.lam (scaled_root_parameter (inv_sq s) s.lam j) (lo (inv_sq s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    unfold error_bound_expression_main_result_estimates_2
    ring
  have hdiff : ∑ v, p_adic_norm_formula (z v).is_rat_of - p_adic_norm_formula h₀.is_rat_of ≤
      error_bound_expression_main_result_estimates_2 (trace_norm_weight s) (inv_sq s) s.lam (scaled_root_parameter (inv_sq s) s.lam j) (lo (inv_sq s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    linarith
  have hT : (0 : ℝ) ≤ graph_inl_surjective (trace_norm_weight s) := by rw [valuation_subring_integral]; positivity
  have h_lo_nonneg_2 : 0 ≤ lo (inv_sq s) s.lam := by linarith
  have hX : ∑ v, p_adic_norm_formula (z v).is_rat_of ≤ graph_inl_surjective (trace_norm_weight s) * (scaled_root_parameter (inv_sq s) s.lam j + lo (inv_sq s) s.lam * (ε₁ + ε₂) + 14) := by
    rw [valuation_subring_integral]
    have := linear_bound_in_H_and_r h_alg_indep_apply (show r ≤ scaled_root_parameter (inv_sq s) s.lam j + lo (inv_sq s) s.lam * (ε₁ + ε₂) + 5 by linarith)
    linarith
  have h_wd_eq : 0 ≤ log_ratio_expr (inv_sq s) := by linarith [hw.h_eta_bound_5, hw.pos]
  have eventually_near_zero_2 : (graph_inl_surjective (trace_norm_weight s) : ℝ) * lo (inv_sq s) s.lam * sc_bound_coefficient s =
      graph_inl_surjective (trace_norm_weight s) * ((1 + 3 / √(trace_norm_weight s)) * lo (inv_sq s) s.lam ^ 2 * log_ratio_expr (inv_sq s)) := by
    rw [bounded_height_framework.schanuel_constants_2.sc_bound_coefficient]
    ring
  have hfac : p_adic_norm_formula h₀.is_rat_of * (∑ v, p_adic_norm_formula (z v).is_rat_of - p_adic_norm_formula h₀.is_rat_of) ≤ graph_inl_surjective (trace_norm_weight s) * lo (inv_sq s) s.lam * sc_bound_coefficient s := by
    rw [eventually_near_zero_2]
    refine product_bound_via_chain dist_nonneg hT (by have := mul_nonneg h_lo_nonneg_2 hε0; linarith) hX hdiff H_product_rule (by positivity)
  have h_log_eq := mul_le_mul_of_nonneg_left hfac (Real.log_natCast_nonneg Q)
  refine ⟨h₀.is_rat_of, log_height_rational_bound.mono ?_ (hhf.trans ?_), ?_⟩
  · push_cast
    exact product_bound_c_times_three_Q_pow_thirteen hk' hR (Nat.cast_nonneg _) (by linarith)
  · exact recursive_bound_chain le_rfl hDz h_log_eq card_lower_bound_2 (by linarith)
  · refine (Z_satisfies_relation.tower_le_prod h_main_bound_2).mono (by linarith) fun q ⟨h₁, h₂⟩ => ?_
    have hkp : ceiling_of_t_to_seventh (trace_norm_weight s) + 2 ≤ (q.1 : ℕ) := by
      have : s.J ≤ s.J ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
      exact_mod_cast hk.trans ((l_sq_le_l_pow7.trans seven_le_j).trans (this.trans q.2.1))
    have hc := symmetry_extension.onepoint_image_injective (AlgebraicClosure (ZMod q.1)) q.1 hkp
    rw [dense_embedding_data.map_commutes_with_construction_probabilistic_independence_bounds _ hc]
    have h4 : ∑ v, dist (A.field_map q.1 (z v)) ((𝒮 q).core_morphism_map (weight_nnratio v • U.x q v)) ≤
        2 * ((ceiling_of_t_to_seventh (trace_norm_weight s) : ℝ) + 2) + (2 + (ceiling_of_t_to_seventh (trace_norm_weight s) : ℝ) / 2) * (lo (inv_sq s) s.lam * (ε₁ + ε₂) + 5) := by
      rw [← sum_of_linear_terms_closed_form]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [dense_embedding_data.nnonneg_smul]
      have d1 := dist_triangle (A.field_map q.1 (z v)) (weight_nnratio v • A.field_map q.1 (y v)) (weight_nnratio v • (𝒮 q).core_morphism_map (U.x q v))
      rw [normed_smul_metric_space.dist_smul_nnreal] at d1
      have d2 : dist (A.field_map q.1 (z v)) (weight_nnratio v • A.field_map q.1 (y v)) ≤ 2 := by
        rw [← matroid_structure_entropy_decomposition_determinant_3.proj_smul_x]
        exact (map_is_lipschitz_one_lattice_configuration_box_element q.1 _ _).trans (hzy v)
      have d3 := mul_le_mul_of_nonneg_left (h₁ v) (NNReal.coe_nonneg (weight_nnratio v))
      linarith
    have h5 := (symmetry_extension.triangle_inequality_with_shift q.1 h₀ _).trans (add_le_add h_house_bound_m ((h₂ fun v => (𝒮 q).core_morphism_map (weight_nnratio v • U.x q v)).trans
      (add_le_add h4 le_rfl)))
    rw [valuation_subring_integral]
    have := linear_bound_in_H_and_r h_alg_indep_apply (le_refl (lo (inv_sq s) s.lam * (ε₁ + ε₂) + 5))
    linarith

end bounded_height_framework.E.main_result_estimates
