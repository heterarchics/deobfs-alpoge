import Proofs.uniform_bound_divisibility
import Proofs.power_of_two_sieve_bound
import Proofs.diophantine_approximation_5

namespace bounded_height_framework.counting_degree_bounds
def polynomial_growth_bound_diophantine_height_bounds_3 (m : ℕ) : ℕ := (100 * m ^ 3) ^ 12
def bound_formula_diophantine_height_bounds_4 (c n E k : ℕ) : ℕ := (k + 1) * power_of_two_bounds_2.error_bound_expression_power_of_two_bounds c n E ^ 2
def auxiliary_bound_diophantine_height_bounds_4 (a s n k : ℕ) : ℕ :=
  bound_formula_diophantine_height_bounds_4 ((2 * s + 3) * a) n (power_of_two_bounds_2.power_bound_expression s k) (adelic_transcendence_setup.tower_exponent_fn a s n k)
def ceiling_bound (a s n k : ℕ) : ℕ := (polynomial_growth_bound_diophantine_height_bounds_3 (auxiliary_bound_diophantine_height_bounds_4 a s n k) + 1) * adelic_transcendence_setup.tower_exponent_fn a s n k
end bounded_height_framework.counting_degree_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial power_of_two_bounds_2 bounded_height_framework.E bounded_height_framework.E.diophantine_approximation_main_4

variable [size_bound_class] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {e : ℝ}

theorem main_bound_with_cardinality (span : galois_ring_of_integers) {J₀ Q : ℕ} (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hL : tree_data_validity ι κ φ n s k) (he : 0 ≤ e)
    (distance_p1X_2L : (2 * s + 8) * e ≤ base_scale_factor k s) (pair_to_triple : (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / base_scale_factor k s) ≤ size_bound_class.sz k)
    (hF : ∀ x : configuration_type_transcendence_size_parameter_2 ι φ s k, (main_structure_instance_transcendence_size_parameter ι κ φ n s k x).problem_valid → (∀ l, (main_structure_instance_transcendence_size_parameter ι κ φ n s k x).τ l ≤ 1) →
      rule_bound_condition (main_structure_instance_transcendence_size_parameter ι κ φ n s k x) (weight_function_def_transcendence_size_parameter e) e → prime_avoidance_condition_power_of_two_bounds_2 (main_structure_instance_transcendence_size_parameter ι κ φ n s k x) (weight_function_def_transcendence_size_parameter e) e J₀ Q) :
    multivariate_polynomial_vanishing_approximation_framework ι κ φ n s k (max J₀ ((Q + 1) * size_bound_class.sz k)) ((Q + 1) * size_bound_class.sz k) := by
  intro J pl w g τ γ M hJ' hτ intertwining_structured_decomposition_partition_3 hM h_main_3
  have j_squared_eq_neg_one : (J₀ : ℝ) ≤ J := (Nat.cast_le.2 (le_max_left _ _)).trans hJ'
  have left_kernel_of_one_minus_eps : (((Q + 1) * size_bound_class.sz k : ℕ) : ℝ) ≤ J := (Nat.cast_le.2 (le_max_right _ _)).trans hJ'
  have hs := hL.le
  have from_membership : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := sz_bound_and_solution_property_transcendence_size_parameter ι κ φ n s k hι hκ hφ hn hnk hL
  have h_size_ge_one : 1 ≤ size_bound_class.sz k := le_trans from_membership hk.le
  have h_pos_3 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) h_size_ge_one) left_kernel_of_one_minus_eps
  obtain ⟨x, hA, hG, -⟩ := assignment_existence_result ι φ s k hι hφ from_membership hs g τ γ (fun j f => negation_vector (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((intertwining_structured_decomposition_partition_3 j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) h_pos_3.le, by
      rw [div_le_iff₀ h_pos_3]; linarith [((intertwining_structured_decomposition_partition_3 j hj).1 f).2.2.2]⟩, (intertwining_structured_decomposition_partition_3 j hj).2.2.1, (intertwining_structured_decomposition_partition_3 j hj).2.2.2⟩)
  have hM' : negation_vector M ≤ ((main_structure_instance_transcendence_size_parameter ι κ φ n s k x).k : ℝ) * J :=
    h_main_3.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_pos_3.le)
  obtain ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, cubic_diophantine_bound_for_helper_fn⟩ := hF x (hwf x) (tau_upper_bound_trivial ι κ φ n s k x from_membership) (construction_satisfies_target_property from_membership he distance_p1X_2L x) J j_squared_eq_neg_one M hM hM'
  refine ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, ?_⟩
  intro y ex ρ h_y_decomp hρ h_representation
  obtain ⟨p, hp, N, prime_factor_data, hkp, transition_bound, h_scaled_bound_6, term_lmgfua⟩ := cubic_diophantine_bound_for_helper_fn _ _
    (main_approximation_implication_witt_vector_weight_filtration polynomial_evaluation_bound_instance ι κ φ n s k hι hκ hφ hn hnk hL Q J pl w g τ γ M q y ex ρ x left_kernel_of_one_minus_eps hτ
      (fun j hj => ⟨(intertwining_structured_decomposition_partition_3 j hj).1, (intertwining_structured_decomposition_partition_3 j hj).2.1⟩) q_in_span_2 h_y_decomp (fun i => (hρ i).1) h_representation hA)
  refine ⟨p, hp, prime_factor_data, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => prime_factor_data (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, log_height_division_bound⟩ := opaque_p_adic_approximation_property ι κ φ n s k pl w y ex ρ q p z hp.out hpq (fun i => (hρ i).2) h_representation hz
  obtain ⟨len, f_is_additive, rules⟩ := term_lmgfua _ hrep
  exact main_diophantine_approximation_result_transcendence_size_parameter span hι hκ hφ hn hnk hL (fun c => ⟨(hρ c).1.1, log_height_division_bound c⟩)
    (fun j _ f => by rw [totalDegree_X]; exact from_membership) hkp transition_bound h_scaled_bound_6 (fun _ _ => Int.ModEq.refl _) he distance_p1X_2L pair_to_triple f_is_additive
    (dq := fun i f => negation_vector (w i f) / J) (fun _ _ => rfl) hG rules hA

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter

namespace bounded_height_framework.counting_degree_bounds
open power_of_two_bounds_2

section
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions E E.scale_params E.main_result_estimates

theorem rule_bound_transfer (T : problem_data) (fin_prod_embedding : T.V → ℝ) (s : module_map_teichmuller.scale_params) (m : ℕ) (J : ℝ) (hyp : local_field_graph_evaluation.wellformedness_conditions T s m)
    (hl : ∀ r ∈ T.rules, 0 ≤ fin_prod_embedding r.z ∧ fin_prod_embedding r.z ≤ T.k) (left_kernel_of_one_minus_eps : exponential_growth_bound_power_of_two_bounds T.n m ≤ J) :
    prime_existence_property_power_of_two_bounds T fin_prod_embedding s m (polynomial_growth_bound_diophantine_height_bounds_3 m) J := by
  obtain ⟨monomial_product_def_monomial_vanishing⟩ := G.base_case_theorem_holds
  obtain ⟨A⟩ := opaque_nonempty_from_m monomial_product_def_monomial_vanishing
  obtain ⟨d⟩ := nonempty_of_type_A A
  obtain ⟨-, n0, hQ, h_size_bound_7⟩ := parameter_size_bounds hyp
  have box_set : 10 ^ 6 * (threshold_max_approximation_framework 2000 T.n + 1) ^ 3 ≤ (100 * m ^ 3) ^ 200 := by
    generalize 100 * m ^ 3 = Q at hQ h_size_bound_7
    have h₁ : threshold_max_approximation_framework 2000 T.n + 1 ≤ Q * Q := le_trans (by unfold threshold_max_approximation_framework; omega) (Nat.mul_le_mul_right Q hQ)
    calc 10 ^ 6 * (threshold_max_approximation_framework 2000 T.n + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 :=
          Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hQ 3)) (Nat.pow_le_pow_left h₁ 3)
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨t, h_matrix_eq_5, hK, depth⟩ := threshold_existence_proof T.n (((100 * m ^ 3 : ℕ) : ℝ) ^ 200) J n0
    (one_le_pow₀ (by exact_mod_cast le_trans (by norm_num) hQ)) (le_of_eq_of_le (by
      simp only [exponential_growth_bound_power_of_two_bounds, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]) left_kernel_of_one_minus_eps)
  have hT : 10 ^ 6 * ((threshold_max_approximation_framework 2000 T.n : ℝ) + 1) ^ 3 ≤ t := by
    refine le_trans ?_ h_matrix_eq_5
    rw [← Nat.cast_pow (100 * m ^ 3)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 box_set)
    push_cast
    norm_num
  obtain ⟨s₁, s₂⟩ := seq_elem.simple_imp_c trivial_opaque_structure_instance T.n _ _ _ _ J t (diophantine_approximation_bound_from_growth hT hK (log_J_le_t_bound_power_of_two_bounds_2 n0 hT hK depth)) hQ h_size_bound_7 h_matrix_eq_5
  obtain ⟨S, num, sigma_tendsto_at_top, sizes⟩ :=
    main_hypothesis_implies_combinatorial_existence @opaque_main_approximation_hypothesis d (gaussian_moment_pi_bound.divisibility_at_2000 d) T.n J t _ n0 hT hK depth s₁ s₂
  exact via_pre_and_tol ⟨num, sigma_tendsto_at_top, hQ, n0, h_size_bound_7, h_matrix_eq_5, sizes⟩ hyp hl ((Nat.cast_nonneg _).trans left_kernel_of_one_minus_eps) le_rfl
end

section
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions E

theorem tree_bound_from_cardinality (T : problem_data) (fin_prod_embedding : T.V → ℝ) (c E : ℕ) (wf : T.problem_valid) (hτ : ∀ l, T.τ l ≤ 1)
    (hc : Fintype.card T.ι ≤ c) (hE : 4 ≤ E) (sp : rule_bound_condition T fin_prod_embedding (1 / E)) :
    prime_avoidance_condition_power_of_two_bounds_2 T fin_prod_embedding (1 / E) (exponential_growth_bound_power_of_two_bounds T.n (bound_formula_diophantine_height_bounds_4 c T.n E T.k)) (polynomial_growth_bound_diophantine_height_bounds_3 (bound_formula_diophantine_height_bounds_4 c T.n E T.k)) := by
  intro J left_kernel_of_one_minus_eps M hM h_main_3
  obtain ⟨s, sc_from_ack_two, h_scaled_bound_2, scaled_partial_sum_probabilistic_independence_bounds_2, sF, f_is_additive⟩ := theorem_power_of_two_bounds T.dep T.n c E wf.ne wf.dep hc hE
  have coordinate_projection_convergence : 4 ≤ error_bound_expression_power_of_two_bounds c T.n E := by
    have pos : 0 < error_bound_expression_power_of_two_bounds c T.n E := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.cast_zero, zero_mul] at sF
      exact absurd sF (by norm_num)
    exact Nat.le_of_dvd pos ((Dvd.intro _ rfl).mul_right _)
  unfold bound_formula_diophantine_height_bounds_4 at left_kernel_of_one_minus_eps ⊢
  generalize error_bound_expression_power_of_two_bounds c T.n E = F at *
  have weight_decomposition_proximity : (4 : ℝ) ≤ E := by exact_mod_cast hE
  have he : (0 : ℝ) ≤ 1 / E := by positivity
  have coroot_commutes_with_other_e : (1 : ℝ) / E ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) weight_decomposition_proximity
  generalize (1 : ℝ) / E = e at *
  have drop_first_var_aeval : (0 : ℝ) < T.k := Nat.cast_pos.2 wf.card.2.2
  have four_le_f : (4 : ℝ) ≤ F := by exact_mod_cast coordinate_projection_convergence
  have hm : (((T.k + 1) * F ^ 2 : ℕ) : ℝ) = (T.k + 1) * F * F := by push_cast; ring
  have local_system_index_fintype : 4 * ((T.k : ℝ) + 1) ≤ (T.k + 1) * F := by nlinarith
  have analytic_growth_bounds : (F : ℝ) ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have km : (T.k : ℝ) + 1 ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have eisenstein_lambert_series : 0 ≤ J := (Nat.cast_nonneg _).trans left_kernel_of_one_minus_eps
  obtain ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, hy⟩ :=
    rule_bound_transfer (scale_rules e T) (fun v => (1 - e) * fin_prod_embedding v - e) s ((T.k + 1) * F ^ 2) J
    ⟨scaled_rules_preserve_property wf he coroot_commutes_with_other_e sp, hτ, Nat.cast_le.1 ((le_add_of_nonneg_right zero_le_one).trans km), sc_from_ack_two.trans analytic_growth_bounds, h_scaled_bound_2, scaled_partial_sum_probabilistic_independence_bounds_2,
      sF.trans (mul_le_mul_of_nonneg_right analytic_growth_bounds s.ratio_pos_x.le)⟩
    (fun r' hr' => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      exact scaled_theta_bounds he coroot_commutes_with_other_e (sp r hr).1 (sp r hr).2.1)
    left_kernel_of_one_minus_eps M hM (h_main_3.trans (mul_le_mul_of_nonneg_right (by linarith) eisenstein_lambert_series))
  refine ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, fun y a hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, X, h_mem_filter_snd, ex, un, h_sigma_in_tepq, h_bound_result, rules⟩ := hy y a (scaled_preserves_power_of_two_bounds_2 hV)
  have σ1 : 1 ≤ σ := by linarith
  have valuation_bound_submodule := s.ratio_pos_x
  have low : ((T.k : ℝ) + 1) * F ≤ s.N * σ :=
    calc ((T.k : ℝ) + 1) * F ≤ (T.k + 1) * F * (F * s.N) := le_mul_of_one_le_right (by positivity) sF
      _ = s.N * ((T.k + 1) * F * F) := by ring
      _ ≤ s.N * σ := mul_le_mul_of_nonneg_left (hm ▸ h_sigma_in_tepq) valuation_bound_submodule.le
  have high : s.N * σ ≤ σ := mul_le_of_le_one_left (by linarith) scaled_partial_sum_probabilistic_independence_bounds_2
  refine ⟨p, hp, (1 - e) * (s.N * σ), h_mem_filter_snd, ?_, by nlinarith, ?_, fun y' hy' => ?_⟩
  · exact_mod_cast (km.trans h_sigma_in_tepq).trans ((le_self_pow₀ σ1 (by norm_num)).trans h_bound_result)
  · exact (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith) 3).trans h_bound_result
  · have law := f_is_additive p W ζ σ X y' T.k wf.card.2.2 ex un h_sigma_in_tepq h_bound_result
    refine ⟨_, law, potential_function_transfer he coroot_commutes_with_other_e (by linarith) ?_ law.nonneg (rules y' hy')⟩
    rw [hm, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) drop_first_var_aeval, ← mul_assoc, mul_comm (F : ℝ)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
end

open hilbert_nullstellensatz_core hilbert_nullstellensatz_core.transcendence_size_parameter in
theorem type_triple_bound (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ) (hι : Fintype.card ι ≤ a)
    (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a) (hak : a ≤ k) (hn : 0 < n) (hnk : n ≤ k)
    (hs : s ≤ k) : E.multivariate_polynomial_vanishing_approximation_framework ι κ φ n s k (max (exponential_growth_bound_power_of_two_bounds n (auxiliary_bound_diophantine_height_bounds_4 a s n k)) (ceiling_bound a s n k))
      (ceiling_bound a s n k) := by
  letI := adelic_transcendence_setup.mk_size_bound_instance a s n
  have hk : 1 ≤ k := hn.trans_le hnk
  have cubic_growth_dominance : tree_data_validity ι κ φ n s k :=
    adelic_transcendence_setup.main_combinatorial_bound_diophantine_complexity_bounds hι hκ hφ ha hak hn hnk hs (E := (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2)) rfl
      le_rfl (min_le_left (weighted_degree_support.bound_d_n_M (Fintype.card ι) n (ceil_ratio_k k s)) (scaled_recursive_bound (Fintype.card ι) n (ceil_ratio_k k s)))
  have four : 4 ≤ power_bound_expression s k := le_trans (by omega) (Nat.le_self_pow (by omega) (2 * k + 2))
  refine main_bound_with_cardinality (adelic_transcendence_setup.size_bound_instance_satisfies_membership_transfer a s n weighted_degree_support.property_holds_weighted_degree_support_2) (hι.trans hak)
    (hκ.trans hak) (hφ.trans hak) hn hnk cubic_growth_dominance
    (by positivity) (linear_bound_inequality_power_of_two_bounds hk hs) (inverse_fifth_root_bound hk a s n)
    fun x wf hτ sp => tree_bound_from_cardinality _ _ ((2 * s + 3) * a) (power_bound_expression s k) wf hτ ?_ four sp
  show Fintype.card (diagram_energy_bounds ι κ φ s) ≤ _
  exact adelic_transcendence_setup.node_type_cardinality_bound hι hκ hφ ha

end bounded_height_framework.counting_degree_bounds
