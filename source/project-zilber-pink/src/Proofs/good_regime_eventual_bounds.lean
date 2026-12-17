module

public import Proofs.rational_approximation_6
public import Proofs.good_regime_bounds
import Proofs.submodule_coloring_predicate

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes (good_state_structure good_state_ae log_bound_eventually_good_regime_eventual_bounds_5 shift_preserves_property_good_regime_eventual_bounds)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (good_curve_structure eventually_rational_approximation_of_loc binary_sum_rational_existence projection_commutes_with_local_section map_is_lipschitz_one_lattice_configuration_box_element)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Sc
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.Sc (inv_sq sc_inv_lam_pow_c)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Sc
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
open normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ}

namespace good_state_structure
open _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes.good_state_structure
variable {s : Sc} (h : good_state_structure s)
include h
theorem lam_eq : (s.lam_eq : ℝ) = s.lam := Real.coe_toNNReal _ h.lam_pos_parameter_bounds_inequalities.le

theorem t_pow_r_eq (r : ℕ) : (s.t_pow_r_eq r : ℝ) = s.t ^ r := Real.coe_toNNReal _ (pow_nonneg h.good_state_pos.le r)

theorem in_unit_interval_good_regime_parameter_bounds : 0 < s.inv_sq ∧ s.inv_sq ≤ 1 := by
  have ht : 1 ≤ s.t := by linarith [h.t]
  exact ⟨by unfold Sc.inv_sq; positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)⟩

theorem bound_by_lam : (epsilon_bound_v2 s.inv_sq s.lam : ℝ) ≤ 2 * s.lam := by
  rw [epsilon_bound_v2, Real.coe_toNNReal', hi_expand]
  exact max_le (by nlinarith [h.in_unit_interval_good_regime_parameter_bounds, h.lam_pos_parameter_bounds_inequalities]) (by linarith [h.lam_pos_parameter_bounds_inequalities])

theorem le_good_regime_parameter_bounds : log_ratio_expr s.inv_sq ≤ s.inv_sq := by
  obtain ⟨h0, h1⟩ := h.in_unit_interval_good_regime_parameter_bounds
  have hd : 0 < 1 - s.inv_sq / 4 := by linarith
  rw [log_ratio_expr]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [div_sub_one hd.ne', div_le_iff₀ hd]
  nlinarith

end good_state_structure

def choice_admissibility (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ s.t ^ 2
theorem eventually_for_large_C0 (n : ℕ) (h₀ : 10 ≤ C₀) :
    ∀ᶠ s : Sc in good_filter, ∀ k ≤ 2 * n + 51, choice_admissibility s (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k) :=
  (log_bound_eventually_good_regime_eventual_bounds_5 n (by omega) (2 * n + 51)).mono fun _ h k hk => h k hk

theorem ex_plus_one_le_2n_plus_51 (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by
  unfold ex; omega

theorem ex_at_least_one (n j : ℕ) : 1 ≤ ex n j := by
  unfold ex; omega

theorem counting_function_monotone_in_k {s : Sc} (h : 1 ≤ s.lift_to_extended_index n C₀) {k k' : ℕ} (hk : k ≤ k') :
    s.weight_function_sieve_bilinear_intersection_axioms n C₀ k ≤ s.weight_function_sieve_bilinear_intersection_axioms n C₀ k' :=
  Nat.add_le_add_right (Nat.pow_le_pow_right h hk) 2

theorem eventually_satisfies_good_regime_eventual_bounds (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in good_filter, ∀ k l, 1 ≤ k →
    parameter_size_constraints_complexity_degree_bounds s n C₀ (inv_apply_2 (submodule_finite_support_basis (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k) l)) := by
  filter_upwards [eventually_X_satisfies_property n (C₀ := C₀) (by omega)] with s nilpotent_vector_in_span k l hk
  exact nilpotent_vector_in_span _ _ ((Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _))
    (shift_preserves_property_good_regime_eventual_bounds (Nat.le_add_left 2 _) l)

theorem eventually_exists_E (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in good_filter, ∀ k l, 1 ≤ k → ∀ p : product_dimension_structure C₀ s.J,
    ∃ E : saturation_set → ZMod ((p.1 : ℕ) ^ n), zmod_equidistribution_main s E (inv_apply_2 (submodule_finite_support_basis (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k) l)) := by
  filter_upwards [eventually_satisfies_good_regime_eventual_bounds n h₀, parameter_size_constraints_complexity_degree_bounds.hat] with s nilpotent_vector_in_span hat k l hk p using hat (nilpotent_vector_in_span k l hk) p

theorem eventually_bound_on_G (n : ℕ) : ∀ᶠ s : Sc in good_filter, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p}
    (T : flat_sequence W n s.lam s.inv_sq), ∀ j ≤ n, ∀ E, proper_analytic_action_data E → p_adic_norm_formula (T.G j E) ≤ 1 := by
  filter_upwards [good_state_ae, eventually_c_le_t n] with s h hn p _ _ W T j hj E hE
  have h0 : 0 ≤ log_ratio_expr s.inv_sq := by
    rw [log_ratio_expr]; apply Real.log_nonneg
    rw [le_div_iff₀ (by linarith [h.in_unit_interval_good_regime_parameter_bounds.2])]; linarith [h.in_unit_interval_good_regime_parameter_bounds.1]
  have hη : (j : ℝ) * log_ratio_expr s.inv_sq ≤ 1 :=
    calc (j : ℝ) * log_ratio_expr s.inv_sq ≤ s.t * s.inv_sq := by
          gcongr; exacts [h.good_state_pos.le, (Nat.cast_le.2 hj).trans hn, h.le_good_regime_parameter_bounds]
      _ = s.t⁻¹ := by rw [Sc.inv_sq, ← Sc.t]; field_simp [h.good_state_pos.ne']
      _ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [h.t])
  nlinarith [(T.norm_moment_bound j hj E hE).1, norm_nonneg_normed_cone_structure_3 (T.G j E)]

section Cone
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]
omit [katet_metric_space X] in
theorem triangle_ineq_x (x y : X) : p_adic_norm_formula x ≤ p_adic_norm_formula y + dist x y := by
  rw [p_adic_norm_formula, p_adic_norm_formula, add_comm]; exact dist_triangle x y 0

theorem add_subadditive_norm (x y : X) : p_adic_norm_formula (x ⊞₂ y) ≤ p_adic_norm_formula x + p_adic_norm_formula y := by
  nlinarith [norm_sq_expansion x y, inner_le_norm_mul_norm_normed_cone_structure_3 x y, le_abs_self (fin_sum_inclusion x y), norm_nonneg_normed_cone_structure_3 (x ⊞₂ y),
    norm_nonneg_normed_cone_structure_3 x, norm_nonneg_normed_cone_structure_3 y]

variable [MulAction equiv_relabeling_as_monodromy_matrix X] [IsIsometricSMul equiv_relabeling_as_monodromy_matrix X] [SMulCommClass equiv_relabeling_as_monodromy_matrix ℝ≥0 X]
theorem holds_for_shifted {Γ : Type} (Z : saturation_set → Γ) (u : X) : stabilizer_of_coloring Z (preserves_truncation Z u) :=
  katet_metric_space.proj_mem ((fixed_set_of_cocycle_nonempty_closed Z).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed Z).2) u

theorem holds_for_zero_good_regime_eventual_bounds {Γ : Type} (Z : saturation_set → Γ) : stabilizer_of_coloring Z (0 : X) :=
  fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g

end Cone

variable (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem eventually_rat_approximation_step_good_regime_eventual_bounds_3 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in good_filter, ∀ {q : ℕ} [NeZero q] (W : saturation_set → ZMod q)
    (u : A.M.F) (R D : ℝ), proper_analytic_action_data W → choice_admissibility s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * s.t ^ 2 + 1) (D + s.lam ^ C') ∧
      p_adic_norm_formula v ≤ p_adic_norm_formula u + s.lam * s.t / 20 + 2 ∧ weight_exception_sum_bound (s.sc_inv_lam_pow_c 1) fun p : product_dimension_structure C₀ s.J =>
        dist (A.field_map p.1 v) (A.field_map p.1 u ⊞₂ s.lam_eq • gamma_condition (A.res p.1) W) ≤ 2 := by
  obtain ⟨complex_valued_function, hF0⟩ := eventually_rational_approximation_of_loc hA 2
  obtain ⟨box_combined_bound, hB0⟩ := binary_sum_rational_existence hA h₀ (c + 3)
  refine ⟨complex_valued_function + box_combined_bound + 2, ?_⟩
  filter_upwards [hF0, hB0, good_state_ae, lam_pow_a_le_j_eventually 1 (complex_valued_function + 1)] with s hF hB h left_kernel_of_one_minus_eps q _ W u R D hW hq hu hR hD
  clear hF0 hB0
  have hl := h.lam_pos_parameter_bounds_inequalities
  have hH : H W ≤ s.t ^ 2 / 400 := by rw [hW.H, ZMod.card]; unfold choice_admissibility at hq; linarith
  obtain ⟨w, hw, downward_map⟩ := hF W hW.1 (by nlinarith)
  have theta_series_eq := hw.smul hA s.lam_eq
  rw [h.lam_eq, ← pow_succ'] at theta_series_eq
  have linear_le_tower : s.lam * s.sc_inv_lam_pow_c 2 = s.sc_inv_lam_pow_c 1 := by unfold Sc.sc_inv_lam_pow_c; field_simp
  have h_finite_place_log : p_adic_norm_formula (gamma_condition A.toadmissible_structure_entropy_decomposition_determinant W) ≤ s.t / 20 := by
    nlinarith [norm_sq_W_eq_H (W := A.toadmissible_structure_entropy_decomposition_determinant) hW.1, norm_nonneg_normed_cone_structure_3 (gamma_condition A.toadmissible_structure_entropy_decomposition_determinant W), h.good_state_pos]
  obtain ⟨v, boolean_component_weight, dvd_map, mv⟩ := hB u _ R _ D _ hu theta_series_eq (hR.trans (h.two_pow_q_leq_C (by omega)))
    (by nlinarith [h.lam_t_sq_bound, h.two_pow_q_leq_C (show 2 ≤ c + 3 by omega)])
    (hD.trans h.J_le_J_cubed_good_regime_parameter_bounds_4) (by linarith [h.J_le_J_cubed_good_regime_parameter_bounds_4])
  have t1 := h.g_le_one 1
  have sum_bounded_by_next_growth := h.antitone_good_regime_parameter_bounds_3 (show 1 ≤ c + 3 by omega)
  refine ⟨v, boolean_component_weight.mono le_rfl ?_, ?_, mv.mono sum_bounded_by_next_growth fun p hp => ?_⟩
  · linarith [h.nat_sum_power_bound (show complex_valued_function + 1 < complex_valued_function + box_combined_bound + 2 by omega) (show box_combined_bound < complex_valued_function + box_combined_bound + 2 by omega)]
  · have e1 := triangle_ineq_x v (u ⊞₂ s.lam_eq • w)
    have e2 := add_subadditive_norm u (s.lam_eq • w)
    rw [norm_smul_nnreal, h.lam_eq] at e2
    have g_inverse_lipschitz := mul_le_mul_of_nonneg_left
      ((triangle_ineq_x w (gamma_condition A.toadmissible_structure_entropy_decomposition_determinant W)).trans (add_le_add h_finite_place_log downward_map)) hl.le
    nlinarith
  · have bounded_height_and_index_main_implication : dist (A.field_map p.1 (s.lam_eq • w)) (s.lam_eq • gamma_condition (A.res p.1) W) ≤ s.sc_inv_lam_pow_c 1 := by
      rw [matroid_structure_entropy_decomposition_determinant_3.proj_smul_x, ← projection_commutes_with_local_section p.1 hW.1, normed_smul_metric_space.dist_smul_nnreal, h.lam_eq, ← linear_le_tower]
      exact mul_le_mul_of_nonneg_left ((map_is_lipschitz_one_lattice_configuration_box_element _ _ _).trans downward_map) hl.le
    have e := shift_preserves_distance_orthogonal_shift_algebra (A.field_map p.1 u) (A.field_map p.1 (s.lam_eq • w)) (A.field_map p.1 u)
      (s.lam_eq • gamma_condition (A.res p.1) W)
    rw [dist_self, zero_add] at e
    linarith [dist_triangle (A.field_map p.1 v) (A.field_map p.1 u ⊞₂ A.field_map p.1 (s.lam_eq • w))
      (A.field_map p.1 u ⊞₂ s.lam_eq • gamma_condition (A.res p.1) W)]

theorem eventually_inductive_step_good_regime_eventual_bounds_3 (r k c : ℕ) (hk : 1 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in good_filter, ∀ (𝒮 : compatible_family_truncated_gauge_approximation A n C₀ s)
    {Γ : Type} (Z : saturation_set → Γ) {q : ℕ} [NeZero q] (W : saturation_set → ZMod q) (y : A.M.F)
    (yo : ∀ p, (𝒮 p).W.M.F), Loc Z → proper_analytic_action_data W → choice_admissibility s q →
    IsRat d y (s.lam ^ k) (s.lam ^ c) → ∃ w, IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C') ∧
      weight_exception_sum_bound (2 * s.sc_inv_lam_pow_c 1) fun p =>
        dist (A.field_map p.1 w) ((𝒮 p).core_morphism_map (preserves_truncation Z (s.t_pow_r_eq r • yo p ⊞₂ s.lam_eq • gamma_condition (𝒮 p).W W))) ≤
          s.t ^ r * dist (A.field_map p.1 y) ((𝒮 p).core_morphism_map (yo p)) + 3 := by
  obtain ⟨C1, eval_sum_result⟩ := eventually_rat_approximation_step_good_regime_eventual_bounds_3 hA h₀ (k + 1)
  obtain ⟨main_rank_bound, h_pow_le_pow_30⟩ := existence_of_good_approximant_probabilistic_independence_bounds (n := n) hA h₀ (k + 1)
  refine ⟨c + C1 + main_rank_bound + 3, ?_⟩
  filter_upwards [eval_sum_result, h_pow_le_pow_30, good_state_ae, aeval_bind1_substitution_eq 100 r, lam_pow_a_le_j_eventually 1 (c + C1 + 2)]
    with s h1 h2 h hr left_kernel_of_one_minus_eps 𝒮 Γ Z q _ W y yo one_point_weighted_sum_probabilistic_independence_bounds hW hq hy
  clear eval_sum_result h_pow_le_pow_30
  have hl := h.lam_pos_parameter_bounds_inequalities
  have hρ := hy.smul hA (s.t_pow_r_eq r)
  rw [h.t_pow_r_eq r] at hρ
  have hrk (m : ℕ) : s.t ^ r * s.lam ^ m ≤ s.lam ^ (m + 1) / 100 := by
    rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_right hr (pow_pos hl m).le, pow_pos hl m]
  have hm := h.nat_sum_power_bound (show c + 1 < c + C1 + 2 by omega) (show C1 < c + C1 + 2 by omega)
  have hB : s.t ^ r * s.lam ^ c + s.lam ^ C1 ≤ s.lam ^ (c + C1 + 2) := by
    linarith [hrk c, h.q_pow_ge_one (c + 1)]
  obtain ⟨v, boolean_component_weight, -, mv⟩ := h1 W (s.t_pow_r_eq r • y) _ _ hW hq hρ
    (by linarith [hrk k, h.q_pow_ge_one (k + 1)]) (by linarith [h.q_pow_ge_one C1])
  have hL : s.lam ≤ s.lam ^ (k + 1) := by simpa using h.two_pow_q_leq_C (show 1 ≤ k + 1 by omega)
  have hR : s.t ^ r * s.lam ^ k + s.lam * s.t ^ 2 + 1 + 1 ≤ s.lam ^ (k + 1) := by
    nlinarith [hrk k, h.lam_t_sq_bound, h.two_pow_q_leq_C (show 2 ≤ k + 1 by omega), h.tower_one_lower_bound]
  obtain ⟨w, hw, -, complement_wrt_subalgebra_sup⟩ := h2 𝒮 Z v _ _ (fun p => s.t_pow_r_eq r • yo p ⊞₂ s.lam_eq • gamma_condition (𝒮 p).W W) one_point_weighted_sum_probabilistic_independence_bounds boolean_component_weight
    (by linarith [h.q_pow_ge_one (k + 1)]) (by linarith [h.J_le_two_J_sq, h.q_pow_ge_one C1])
  have real_commutation_property := h.antitone_good_regime_parameter_bounds_3 (show 1 ≤ k + 1 by omega)
  refine ⟨w, hw.mono (by linarith) ?_, (mv.tower_le_prod complement_wrt_subalgebra_sup).mono (by linarith) fun p ⟨hb, hp⟩ => ?_⟩
  · linarith [h.nat_sum_power_bound (show c + C1 + 2 < c + C1 + main_rank_bound + 3 by omega)
      (show main_rank_bound < c + C1 + main_rank_bound + 3 by omega)]
  · rw [dense_embedding_data.additive_probabilistic_independence_bounds, dense_embedding_data.nnonneg_smul, dense_embedding_data.nnonneg_smul, dense_embedding_data.localized_construction (𝒮 p) hW.1] at hp
    have e := shift_preserves_distance_orthogonal_shift_algebra (A.field_map p.1 (s.t_pow_r_eq r • y)) (s.lam_eq • gamma_condition (A.res p.1) W)
      (s.t_pow_r_eq r • (𝒮 p).core_morphism_map (yo p)) (s.lam_eq • gamma_condition (A.res p.1) W)
    rw [dist_self, add_zero, matroid_structure_entropy_decomposition_determinant_3.proj_smul_x, normed_smul_metric_space.dist_smul_nnreal, h.t_pow_r_eq] at e
    rw [matroid_structure_entropy_decomposition_determinant_3.proj_smul_x] at hb
    linarith [dist_triangle (A.field_map p.1 v)
      (s.t_pow_r_eq r • A.field_map p.1 y ⊞₂ s.lam_eq • gamma_condition (A.res p.1) W)
      (s.t_pow_r_eq r • (𝒮 p).core_morphism_map (yo p) ⊞₂ s.lam_eq • gamma_condition (A.res p.1) W), h.g_le_one (k + 1)]

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
