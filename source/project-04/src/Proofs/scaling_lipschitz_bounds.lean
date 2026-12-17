import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.compatible_shift_sequences

theorem scaling_lipschitz_bound_main_implication_chain_2_2 {A : adelic_structure} (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.pl q).scale_selection ((m : ℝ≥0) • x)) ((A.pl q).scale_selection ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.pl q).norm_map_lipschitz_and_bilinear_bounds _ _).1.trans ?_
  rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance (A.pl q).sub_unit_has_trivial_valuation x y) (Nat.cast_nonneg m)

theorem inverse_scaling_distance_identity {A : adelic_structure} {k : ℕ} (hk : k ≠ 0) (x z : A.M.F) :
    dist x ((k : ℝ≥0)⁻¹ • z) = (k : ℝ)⁻¹ * dist ((k : ℝ≥0) • x) z := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, NNReal.coe_inv, NNReal.coe_natCast]

theorem inverse_scaling_distance_bound {A : adelic_structure} {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) : dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [inverse_scaling_distance_identity (by omega) x z, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul from_membership he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

theorem prop_m_holds_main_implication_chain_2 : prop_m_implies_standard_approximation_step_bound := by
  intro trivial_opaque_structure_instance prop_d_main_chain prop_a_implies_approximation prop_i_approx_dist A d n K hK σ _ _ Z z α γ a y hc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h_composition_holds, composition_of_relations_via_group_element_holds⟩ := trivial_opaque_structure_instance.var
  have hN := hK.num
  obtain ⟨h, h_weights_transform, h_intro_86⟩ := hK.step Z z α γ a y hc
  obtain ⟨B, hB, h_intro_86⟩ := h_intro_86
  refine ⟨B, hB, fun q hqW h_choose_property m sieve_nonzero_cond left_kernel_of_one_minus_eps => ?_⟩
  have reduce_polynomial_identity_to_S := h_intro_86 q hqW h_choose_property m
  have hq : (1 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt
  have h_pow_eq_exp_log : (((q : ℕ) ^ m : ℕ) : ℝ) = Real.exp (m * Real.log (q : ℕ)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith), Nat.cast_pow]
  set u : ℕ := (q : ℕ) ^ m with hu
  have h_j_bound_5 : 2 * |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ K.π / (K.Q : ℝ) ^ 20 := by
    have h1 : |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ Real.exp (-K.growth_rate_param) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), h_pow_eq_exp_log, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-K.growth_rate_param) ≤ K.π / (K.Q : ℝ) ^ 60 := by
      rw [le_div_iff₀ (hN.q_pow_pos 60), mul_comm]
      exact hN.normalized_squared_norm.2.1
    have h3 := hN.scaled_power_inequality_parameter_bounds_inequalities hN.normalized_squared_norm.1.le (show 20 < 60 by norm_num)
    have h4 : 0 ≤ K.π / (K.Q : ℝ) ^ 60 := div_nonneg hN.normalized_squared_norm.1.le (hN.q_pow_pos 60).le
    rw [mul_assoc]
    linarith
  have h_trans_basis_2 := hc.indexed_family_indep
  have h_cone_extension := h_composition_holds Z z 0 h_trans_basis_2 α γ hc.ne (u : ℤ)
  obtain ⟨g, hg⟩ := composition_of_relations_via_group_element_holds Z (elementary_row_equiv Z α γ 1 (u : ℤ)) z 0 _ h_trans_basis_2 h_cone_extension
  have eval_linear_fiber_at_infinity : exists_nonvanishing_homogeneous (transformed_process g Z) (elementary_row_equiv Z α γ 1 (u : ℤ)) (K.π / (K.Q : ℝ) ^ 20) := by
    unfold exists_nonvanishing_homogeneous at hg ⊢
    linarith
  have hπ : K.π / (K.Q : ℝ) ^ 20 ≤ K.π := div_le_self hN.normalized_squared_norm.1.le (hN.q_pow_ge_one 20)
  have h_twisted_complement_2 : exists_nonvanishing_homogeneous (transformed_process g Z) (elementary_row_equiv Z α γ 1 (u : ℤ)) K.π := by
    unfold exists_nonvanishing_homogeneous at eval_linear_fiber_at_infinity ⊢
    linarith
  have happ : ack_le_add_iter (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) Z = elementary_row_equiv Z α γ 1 (u : ℤ) := by
    funext β ω
    by_cases hβ : β = α
    · subst hβ
      simp [ack_le_add_iter, elementary_row_equiv, hu]
    · simp [ack_le_add_iter, elementary_row_equiv, hβ]
  refine ⟨g, happ ▸ eval_linear_fiber_at_infinity, ?_⟩
  have from_membership : 1 ≤ K.k := le_trans (by norm_num) hN.nodes.1
  have he1 : 1 ≤ K.scaled_lambda 60 := hN.w_ge_one_bounded le_rfl
  have hL := prop_d_main_chain K hN σ
  have bounded_submodule_family := prop_a_implies_approximation K hN Z (elementary_row_equiv Z α γ 1 (u : ℤ)) z g h_trans_basis_2 hc.sigma_tendsto_at_top hc.card
  have hcc : 1 + 2 ≤ K.Q ^ 59 := le_trans (by norm_num) (hN.q_lower_bound.trans (Nat.le_self_pow (by norm_num) _))
  have hy : K.compatible_valuation_pair Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * K.scaled_lambda 60) 100 1 :=
    hL.card_is_finite Z a y (K.scaled_lambda 60) 100 hc.card_is_finite hc.valuation_subalgebra_mul_closed
  have h_row_equiv_eq : elementary_row_equiv Z α γ 1 ((0 : ℕ) : ℤ) = Z := by
    funext β ω
    by_cases hβ : β = α
    · subst hβ
      simp [elementary_row_equiv]
    · simp [elementary_row_equiv, hβ]
  have h0 : K.compatible_valuation_pair Z ((K.k : ℝ≥0) • a) (h 0) (K.k * (2 * K.scaled_lambda 60)) 98 2 := by
    have := h_weights_transform 0 (by simpa using (Real.exp_pos K.J).le)
    rwa [h_row_equiv_eq] at this
  have d0 := prop_i_approx_dist K hN Z _ _ _ _ _ _ 100 98 1 2 bounded_submodule_family.2.1 hy h0 (by norm_num) (by norm_num) hcc
  have e_two_arg_function : dist y ((K.k : ℝ≥0)⁻¹ • h 0) ≤ 4 * K.scaled_lambda 60 := by
    refine inverse_scaling_distance_bound from_membership he1 ?_
    have := d0.1
    rw [d0.2.2.2.2, sub_zero] at this
    exact (le_abs_self _).trans this
  have hu_le : (u : ℝ) ≤ Real.exp K.J := by
    rw [h_pow_eq_exp_log]
    exact Real.exp_le_exp.2 left_kernel_of_one_minus_eps
  have hU := h_weights_transform u hu_le
  have hgy : K.compatible_valuation_pair (elementary_row_equiv Z α γ 1 (u : ℤ)) ((K.k : ℝ≥0) • a) (g • ((K.k : ℝ≥0) • y)) (K.k * K.scaled_lambda 60) 99 1 :=
    hL.off _ _ _ _ _ _ _ h_twisted_complement_2 (hL.mv Z _ _ _ _ _ g h_trans_basis_2.1 hy)
  have d1 := prop_i_approx_dist K hN (elementary_row_equiv Z α γ 1 (u : ℤ)) _ _ _ _ _ _ 99 98 1 2 (bounded_submodule_family.2.2 h_twisted_complement_2) hgy hU
    (by norm_num) (by norm_num) hcc
  have hcomm : g • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g • y) := A.action_commutes_with_smul g _ y
  have A1 : dist (g • y) ((K.k : ℝ≥0)⁻¹ • h u) ≤ 4 * K.scaled_lambda 60 := by
    refine inverse_scaling_distance_bound from_membership he1 ?_
    have := d1.1
    rw [d1.2.2.2.2, sub_zero, hcomm] at this
    exact (le_abs_self _).trans this
  have norm_sq_eq_4 : g • (A.pl q).scale_selection ((m : ℝ≥0) • y) = (A.pl q).scale_selection ((m : ℝ≥0) • (g • y)) := by
    rw [← (A.embed_equivariant q g ((m : ℝ≥0) • y) 0 ((A.pl q).scale_selection 0)).1]
    exact congrArg _ (A.action_commutes_with_smul g _ y)
  have e1 := (scaling_lipschitz_bound_main_implication_chain_2_2 q m (g • y) ((K.k : ℝ≥0)⁻¹ • h u)).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have eval_rename_sum_inr_eq_aeval_map := (scaling_lipschitz_bound_main_implication_chain_2_2 q m y ((K.k : ℝ≥0)⁻¹ • h 0)).trans
    (mul_le_mul_of_nonneg_left e_two_arg_function (Nat.cast_nonneg m))
  rw [dist_comm] at eval_rename_sum_inr_eq_aeval_map reduce_polynomial_identity_to_S
  have mul_le_mul_bound := mul_le_mul_of_nonneg_left (hN.w_strict_shrink (show 59 < 60 by norm_num)) (Nat.cast_nonneg (α := ℝ) m)
  have mem_map_witness : 0 ≤ (m : ℝ) * K.scaled_lambda 60 := mul_nonneg (Nat.cast_nonneg m) (hN.w_pos 60).le
  rw [norm_sq_eq_4]
  calc _ ≤ _ := dist_triangle4 _ ((A.pl q).scale_selection ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h u))
        ((A.pl q).scale_selection ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h 0)) _
    _ ≤ m * (4 * K.scaled_lambda 60) + m * K.scaled_lambda 60 + m * (4 * K.scaled_lambda 60) := add_le_add (add_le_add e1 reduce_polynomial_identity_to_S) eval_rename_sum_inr_eq_aeval_map
    _ ≤ m * K.scaled_lambda 59 := by linarith

end bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
