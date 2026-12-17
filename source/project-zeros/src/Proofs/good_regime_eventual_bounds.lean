module

public import Proofs.rational_approximation_shadowing
public import Proofs.good_regime_bounds
import Proofs.submodule_coloring_predicate

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_data_field_galois_approximation
open normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ}

namespace good_regime_structure
variable {s : Sc} (h : good_regime_structure s)
include h
theorem lam_eq : (s.lam_eq : ℝ) = s.lam := Real.coe_toNNReal _ h.lam_is_positive.le

theorem density_x (r : ℕ) : (s.density_x r : ℝ) = s.t ^ r := Real.coe_toNNReal _ (pow_nonneg h.good_regime_t_positive.le r)

theorem eta_le_s_neg_three : 0 < s.sc_v_eq_inv_log_j_sq ∧ s.sc_v_eq_inv_log_j_sq ≤ 1 := by
  have ht : 1 ≤ s.t := by linarith [h.t]
  exact ⟨by unfold Sc.sc_v_eq_inv_log_j_sq; positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)⟩

theorem bound_by_lam : (epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam : ℝ) ≤ 2 * s.lam := by
  rw [epsilon_bound_v2, Real.coe_toNNReal', hi_expand]
  exact max_le (by nlinarith [h.eta_le_s_neg_three, h.lam_is_positive]) (by linarith [h.lam_is_positive])

theorem le_good_regime_parameter_bounds : log_ratio_expr s.sc_v_eq_inv_log_j_sq ≤ s.sc_v_eq_inv_log_j_sq := by
  obtain ⟨h0, h1⟩ := h.eta_le_s_neg_three
  have hd : 0 < 1 - s.sc_v_eq_inv_log_j_sq / 4 := by linarith
  rw [log_ratio_expr]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [div_sub_one hd.ne', div_le_iff₀ hd]
  nlinarith

end good_regime_structure

def choice_admissibility (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ s.t ^ 2
theorem eventually_for_large_C0 (n : ℕ) (h₀ : 10 ≤ C₀) :
    ∀ᶠ s : Sc in filter_at_infinity, ∀ k ≤ 2 * n + 51, choice_admissibility s (s.S_bound n C₀ k) :=
  (log_bound_eventually_good_regime_eventual_bounds_5 n (by omega) (2 * n + 51)).mono fun _ h k hk => h k hk

theorem dominates_ex_le (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by
  unfold ex; omega

theorem ex_at_least_one (n j : ℕ) : 1 ≤ ex n j := by
  unfold ex; omega

theorem counting_function_monotone_in_k {s : Sc} (h : 1 ≤ s.pred_B n C₀) {k k' : ℕ} (hk : k ≤ k') :
    s.S_bound n C₀ k ≤ s.S_bound n C₀ k' :=
  Nat.add_le_add_right (Nat.pow_le_pow_right h hk) 2

theorem eventually_satisfies_good_regime_eventual_bounds (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in filter_at_infinity, ∀ k l, 1 ≤ k →
    parameter_size_constraints_complexity_degree_bounds s n C₀ (lift_vec_to_O (crt_push_filter (s.S_bound n C₀ k) l)) := by
  filter_upwards [eventually_satisfies_probabilistic_independence_bounds n (C₀ := C₀) (by omega)] with s approximation_implies_eventually_probabilistic_independence_bounds k l hk
  exact approximation_implies_eventually_probabilistic_independence_bounds _ _ ((Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _))
    (shift_preserves_property_good_regime_eventual_bounds (Nat.le_add_left 2 _) l)

theorem eventually_exists_E (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in filter_at_infinity, ∀ k l, 1 ≤ k → ∀ p : divisibility_constraints_full C₀ s.J,
    ∃ E : product_finite_type → ZMod ((p.1 : ℕ) ^ n), zmod_equidistribution_main s E (lift_vec_to_O (crt_push_filter (s.S_bound n C₀ k) l)) := by
  filter_upwards [eventually_satisfies_good_regime_eventual_bounds n h₀, parameter_size_constraints_complexity_degree_bounds.hat] with s approximation_implies_eventually_probabilistic_independence_bounds hat k l hk p using hat (approximation_implies_eventually_probabilistic_independence_bounds k l hk) p

theorem eventually_bound_on_G (n : ℕ) : ∀ᶠ s : Sc in filter_at_infinity, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p}
    (T : flat_sequence W n s.lam s.sc_v_eq_inv_log_j_sq), ∀ j ≤ n, ∀ E, uniform_random_variable E → norm_from_origin (T.G j E) ≤ 1 := by
  filter_upwards [eventually_property_good_regime_eventual_bounds_5, t_eventually_ge_const n] with s h hn p _ _ W T j hj E hE
  have h0 : 0 ≤ log_ratio_expr s.sc_v_eq_inv_log_j_sq := by
    rw [log_ratio_expr]; apply Real.log_nonneg
    rw [le_div_iff₀ (by linarith [h.eta_le_s_neg_three.2])]; linarith [h.eta_le_s_neg_three.1]
  have hη : (j : ℝ) * log_ratio_expr s.sc_v_eq_inv_log_j_sq ≤ 1 :=
    calc (j : ℝ) * log_ratio_expr s.sc_v_eq_inv_log_j_sq ≤ s.t * s.sc_v_eq_inv_log_j_sq := by
          gcongr; exacts [h.good_regime_t_positive.le, (Nat.cast_le.2 hj).trans hn, h.le_good_regime_parameter_bounds]
      _ = s.t⁻¹ := by rw [Sc.sc_v_eq_inv_log_j_sq, ← Sc.t]; field_simp [h.good_regime_t_positive.ne']
      _ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [h.t])
  nlinarith [(T.norm_moment_bound j hj E hE).1, norm_nonneg_normed_cone_structure_3 (T.G j E)]

section Cone
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]
omit [katet_metric_space X] in
theorem norm_triangle_ineq_norm_group_action_properties (x y : X) : norm_from_origin x ≤ norm_from_origin y + dist x y := by
  rw [norm_from_origin, norm_from_origin, add_comm]; exact dist_triangle x y 0

theorem norm_subadditive_norm_group_action_properties (x y : X) : norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y := by
  nlinarith [norm_sq_expansion x y, inner_le_norm_mul_norm_normed_cone_structure_3 x y, le_abs_self (inner_product_form x y), norm_nonneg_normed_cone_structure_3 (x ⊞₂ y),
    norm_nonneg_normed_cone_structure_3 x, norm_nonneg_normed_cone_structure_3 y]

variable [MulAction equiv_relabeling_as_monodromy_matrix X] [IsIsometricSMul equiv_relabeling_as_monodromy_matrix X] [SMulCommClass equiv_relabeling_as_monodromy_matrix ℝ≥0 X]
theorem holds_for_shifted {Γ : Type} (Z : product_finite_type → Γ) (u : X) : stabilizer_of_coloring Z (preserves_truncation Z u) :=
  katet_metric_space.proj_mem ((fixed_set_of_cocycle_nonempty_closed Z).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed Z).2) u

theorem holds_for_zero_good_regime_eventual_bounds {Γ : Type} (Z : product_finite_type → Γ) : stabilizer_of_coloring Z (0 : X) :=
  fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g

end Cone

variable (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem eventually_rat_approximation_step_good_regime_eventual_bounds_3 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in filter_at_infinity, ∀ {q : ℕ} [NeZero q] (W : product_finite_type → ZMod q)
    (u : A.M.F) (R D : ℝ), uniform_random_variable W → choice_admissibility s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * s.t ^ 2 + 1) (D + s.lam ^ C') ∧
      norm_from_origin v ≤ norm_from_origin u + s.lam * s.t / 20 + 2 ∧ weight_exception_sum_bound (s.sc_inv_lam_pow_c 1) fun p : divisibility_constraints_full C₀ s.J =>
        dist (A.field_map p.1 v) (A.field_map p.1 u ⊞₂ s.lam_eq • kernel_quotient_path_construction (A.res p.1) W) ≤ 2 := by
  obtain ⟨complex_valued_function, hF0⟩ := eventually_rational_approximation_lattice hA 2
  obtain ⟨box_combined_bound, hB0⟩ := binary_sum_rational_existence hA h₀ (c + 3)
  refine ⟨complex_valued_function + box_combined_bound + 2, ?_⟩
  filter_upwards [hF0, hB0, eventually_property_good_regime_eventual_bounds_5, J_dominates_const_times_lam_pow 1 (complex_valued_function + 1)] with s hF hB h left_kernel_of_one_minus_eps q _ W u R D hW hq hu hR hD
  clear hF0 hB0
  have hl := h.lam_is_positive
  have hH : H W ≤ s.t ^ 2 / 400 := by rw [hW.H, ZMod.card]; unfold choice_admissibility at hq; linarith
  obtain ⟨w, hw, downward_map⟩ := hF W hW.1 (by nlinarith)
  have theta_series_eq := hw.smul hA s.lam_eq
  rw [h.lam_eq, ← pow_succ'] at theta_series_eq
  have linear_le_tower : s.lam * s.sc_inv_lam_pow_c 2 = s.sc_inv_lam_pow_c 1 := by unfold Sc.sc_inv_lam_pow_c; field_simp
  have h_finite_place_log : norm_from_origin (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant W) ≤ s.t / 20 := by
    nlinarith [norm_sq_W_eq_H (W := A.toadmissible_structure_entropy_decomposition_determinant) hW.1, norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant W), h.good_regime_t_positive]
  obtain ⟨v, boolean_component_weight, triangular_matrix, mv⟩ := hB u _ R _ D _ hu theta_series_eq (hR.trans (h.two_pow_q_leq_C (by omega)))
    (by nlinarith [h.lam_t_sq_bound, h.two_pow_q_leq_C (show 2 ≤ c + 3 by omega)])
    (hD.trans h.J_le_J_cubed_good_regime_parameter_bounds_4) (by linarith [h.J_le_J_cubed_good_regime_parameter_bounds_4])
  have t1 := h.bounded_by_one_good_regime_parameter_bounds_3 1
  have bound_on_bind_one_pow_lie_lattice_entry_bounds := h.antitone_good_regime_parameter_bounds_3 (show 1 ≤ c + 3 by omega)
  refine ⟨v, boolean_component_weight.mono le_rfl ?_, ?_, mv.mono bound_on_bind_one_pow_lie_lattice_entry_bounds fun p hp => ?_⟩
  · linarith [h.sum_lambda_powers_bounded (show complex_valued_function + 1 < complex_valued_function + box_combined_bound + 2 by omega) (show box_combined_bound < complex_valued_function + box_combined_bound + 2 by omega)]
  · have e1 := norm_triangle_ineq_norm_group_action_properties v (u ⊞₂ s.lam_eq • w)
    have e2 := norm_subadditive_norm_group_action_properties u (s.lam_eq • w)
    rw [norm_smul_nnreal, h.lam_eq] at e2
    have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_left
      ((norm_triangle_ineq_norm_group_action_properties w (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant W)).trans (add_le_add h_finite_place_log downward_map)) hl.le
    nlinarith
  · have bounded_height_and_index_main_implication : dist (A.field_map p.1 (s.lam_eq • w)) (s.lam_eq • kernel_quotient_path_construction (A.res p.1) W) ≤ s.sc_inv_lam_pow_c 1 := by
      rw [matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul, ← projection_commutes_with_local_section p.1 hW.1, normed_smul_metric_space.dist_smul_nnreal, h.lam_eq, ← linear_le_tower]
      exact mul_le_mul_of_nonneg_left ((restriction_is_contraction _ _ _).trans downward_map) hl.le
    have e := op_lipschitz (A.field_map p.1 u) (A.field_map p.1 (s.lam_eq • w)) (A.field_map p.1 u)
      (s.lam_eq • kernel_quotient_path_construction (A.res p.1) W)
    rw [dist_self, zero_add] at e
    linarith [dist_triangle (A.field_map p.1 v) (A.field_map p.1 u ⊞₂ A.field_map p.1 (s.lam_eq • w))
      (A.field_map p.1 u ⊞₂ s.lam_eq • kernel_quotient_path_construction (A.res p.1) W)]

theorem eventually_inductive_step_good_regime_eventual_bounds_3 (r k c : ℕ) (hk : 1 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in filter_at_infinity, ∀ (𝒮 : approximation_data_field_sieve_construction A n C₀ s)
    {Γ : Type} (Z : product_finite_type → Γ) {q : ℕ} [NeZero q] (W : product_finite_type → ZMod q) (y : A.M.F)
    (yo : ∀ p, (𝒮 p).W.M.F), Loc Z → uniform_random_variable W → choice_admissibility s q →
    IsRat d y (s.lam ^ k) (s.lam ^ c) → ∃ w, IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C') ∧
      weight_exception_sum_bound (2 * s.sc_inv_lam_pow_c 1) fun p =>
        dist (A.field_map p.1 w) ((𝒮 p).core_morphism_map (preserves_truncation Z (s.density_x r • yo p ⊞₂ s.lam_eq • kernel_quotient_path_construction (𝒮 p).W W))) ≤
          s.t ^ r * dist (A.field_map p.1 y) ((𝒮 p).core_morphism_map (yo p)) + 3 := by
  obtain ⟨C1, eval_sum_result⟩ := eventually_rat_approximation_step_good_regime_eventual_bounds_3 hA h₀ (k + 1)
  obtain ⟨galois_ring_of_integers, h_pow_le_pow_48⟩ := existence_of_good_approximant_probabilistic_independence_bounds (n := n) hA h₀ (k + 1)
  refine ⟨c + C1 + galois_ring_of_integers + 3, ?_⟩
  filter_upwards [eval_sum_result, h_pow_le_pow_48, eventually_property_good_regime_eventual_bounds_5, lam_dominates_const_times_t_pow 100 r, J_dominates_const_times_lam_pow 1 (c + C1 + 2)]
    with s h1 h2 h hr left_kernel_of_one_minus_eps 𝒮 Γ Z q _ W y yo one_point_weighted_sum_probabilistic_independence_bounds hW hq hy
  clear eval_sum_result h_pow_le_pow_48
  have hl := h.lam_is_positive
  have hρ := hy.smul hA (s.density_x r)
  rw [h.density_x r] at hρ
  have hrk (m : ℕ) : s.t ^ r * s.lam ^ m ≤ s.lam ^ (m + 1) / 100 := by
    rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_right hr (pow_pos hl m).le, pow_pos hl m]
  have hm := h.sum_lambda_powers_bounded (show c + 1 < c + C1 + 2 by omega) (show C1 < c + C1 + 2 by omega)
  have hB : s.t ^ r * s.lam ^ c + s.lam ^ C1 ≤ s.lam ^ (c + C1 + 2) := by
    linarith [hrk c, h.lam_pow_at_least_one (c + 1)]
  obtain ⟨v, boolean_component_weight, -, mv⟩ := h1 W (s.density_x r • y) _ _ hW hq hρ
    (by linarith [hrk k, h.lam_pow_at_least_one (k + 1)]) (by linarith [h.lam_pow_at_least_one C1])
  have hL : s.lam ≤ s.lam ^ (k + 1) := by simpa using h.two_pow_q_leq_C (show 1 ≤ k + 1 by omega)
  have hR : s.t ^ r * s.lam ^ k + s.lam * s.t ^ 2 + 1 + 1 ≤ s.lam ^ (k + 1) := by
    nlinarith [hrk k, h.lam_t_sq_bound, h.two_pow_q_leq_C (show 2 ≤ k + 1 by omega), h.lambda_at_least_100]
  obtain ⟨w, hw, -, complement_wrt_subalgebra_sup⟩ := h2 𝒮 Z v _ _ (fun p => s.density_x r • yo p ⊞₂ s.lam_eq • kernel_quotient_path_construction (𝒮 p).W W) one_point_weighted_sum_probabilistic_independence_bounds boolean_component_weight
    (by linarith [h.lam_pow_at_least_one (k + 1)]) (by linarith [h.J_le_two_J_squared_good_regime_parameter_bounds_3, h.lam_pow_at_least_one C1])
  have joint_vanishing_ideal := h.antitone_good_regime_parameter_bounds_3 (show 1 ≤ k + 1 by omega)
  refine ⟨w, hw.mono (by linarith) ?_, (mv.and_complexity complement_wrt_subalgebra_sup).mono (by linarith) fun p ⟨hb, hp⟩ => ?_⟩
  · linarith [h.sum_lambda_powers_bounded (show c + C1 + 2 < c + C1 + galois_ring_of_integers + 3 by omega)
      (show galois_ring_of_integers < c + C1 + galois_ring_of_integers + 3 by omega)]
  · rw [dense_embedding_data.additive_probabilistic_independence_bounds, dense_embedding_data.nnonneg_smul, dense_embedding_data.nnonneg_smul, dense_embedding_data.localized_construction (𝒮 p) hW.1] at hp
    have e := op_lipschitz (A.field_map p.1 (s.density_x r • y)) (s.lam_eq • kernel_quotient_path_construction (A.res p.1) W)
      (s.density_x r • (𝒮 p).core_morphism_map (yo p)) (s.lam_eq • kernel_quotient_path_construction (A.res p.1) W)
    rw [dist_self, add_zero, matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul, normed_smul_metric_space.dist_smul_nnreal, h.density_x] at e
    rw [matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul] at hb
    linarith [dist_triangle (A.field_map p.1 v)
      (s.density_x r • A.field_map p.1 y ⊞₂ s.lam_eq • kernel_quotient_path_construction (A.res p.1) W)
      (s.density_x r • (𝒮 p).core_morphism_map (yo p) ⊞₂ s.lam_eq • kernel_quotient_path_construction (A.res p.1) W), h.bounded_by_one_good_regime_parameter_bounds_3 (k + 1)]

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_data_field_galois_approximation
