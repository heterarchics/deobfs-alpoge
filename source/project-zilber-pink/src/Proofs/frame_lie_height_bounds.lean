import Proofs.theta_series_torus_lattice
import Proofs.polynomial_growth
import Proofs.gaussian_sum_frame_bounds

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule
open Matrix Complex NumberField matrix_quadratic_form_bounds matrix_quadratic_form_bounds.gaussian_sum_period_domain
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence definable_x equivariance_condition_height_bounds_and_theta_series_approximation)
open bilinear_form_shift_operator (alternating_bilinear_form_siegel_parabolic_covering evaluate_over_D apply_group_element_at_index structure_morphism_data)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem frame_implies_standard_rational_evaluation (f : Frame) : standard_and_rational_evaluation := period_domain_gaussian_sum_triple_product f.complexification_tensor_lift_2 f.base_exists_all_c (D1_lt_d f.complexification_tensor_lift_2)
theorem frame_implies_special_submonoid (f : Frame) : h_main_conjunction := submatrix_is_type_A f.base_exists_all_c f.field_aut_compat f.aut_trans_group_action (frame_implies_standard_rational_evaluation f) (bilinear_form_shift_operator.connected_component_from_hypothesis_group_action_analytic_solution bilinear_form_shift_operator.index_type_main_holds)
theorem frame_implies_divisor_coefficient_bound (f : Frame) : polynomial_bound_lie_element := existence_bound_lie_auxiliary f.gram_det f.bounded_lie_approx_2 bilinear_form_shift_operator.Z.integer_matrix_one
theorem frame_implies_comprehensive_lie_solution (f : Frame) : derivation_commutator_bounds := T.main_hypotheses_implication_lie_lattice_entry_bounds f.complexification_tensor_lift_2 f.pade_approx_main f.analytic_coord_subalg f.gram_det f.galois_gl_finite_fiber_4 f.field_descent_valuation_4 f.lie_decomp
theorem height_monotonicity_and_lattice_bounds_lie_algebra_height_and_submodule : bilinear_form_shift_operator.flattening_exists := bilinear_form_shift_operator.Z.total_scale bilinear_form_shift_operator.height_one_real bilinear_form_shift_operator.Z.integer_matrix_one
theorem lie_subalgebra_height_and_index_bound_lie_algebra_height_and_submodule : bilinear_form_shift_operator.valuation_integrality_spectral := bilinear_form_shift_operator.bounded_height_and_index_main_implication bilinear_form_shift_operator.axiom_approximation_compatibility_holds bilinear_form_shift_operator.Z.integer_matrix_one height_monotonicity_and_lattice_bounds_lie_algebra_height_and_submodule bilinear_form_shift_operator.lie_subalgebra_divisibility_bound_bilinear_form_shift_operator_2 bilinear_form_shift_operator.e2 (bilinear_form_shift_operator.g_inverse_lipschitz bounded_integrality_of_pairing_holds bilinear_form_shift_operator.complex_sum_bounded_by) (bilinear_form_shift_operator.eventually_property_c_at_top bilinear_form_shift_operator.complex_sum_bounded_by bilinear_form_shift_operator.height_one_real bilinear_form_shift_operator.single_index)

theorem monotone_in_Y_bound {ι : Type} {U : Set (Matrix ι ι ℚ)} {X Y : ℝ} (h : bilinear_form_shift_operator.choice_admissibility U X) (le : X ≤ Y) : bilinear_form_shift_operator.choice_admissibility U Y :=
  h.trans (Submodule.span_mono fun _ h => ⟨h.1, h.2.imp fun _ h => ⟨h.1, fun i j => (h.2 i j).trans le⟩⟩)

theorem ext_implies_bounded_coefficient_existence : ext_implies_lie_algebra_height_and_submodule_2 := by
  intro ⟨f, _, _, _, _, _, _⟩ g c c0
  have le_H_plus_one_times_pi := f.gram_det
  have field_descent_valuation_3 := f.field_descent_valuation_4
  have period_domain_gaussian_sum_triple_product := frame_implies_standard_rational_evaluation f
  have d0 := bilinear_form_shift_operator.zero_linear_map
  have d3 := bilinear_form_shift_operator.D.option_indexed_height_bound
  have g2 := pair_with_shift f.complexification_tensor_lift_2 f.symplectic_inverse bilinear_form_shift_operator.f_i_nonzero
  have eta2_over_eta3_cubed := eta2_over_eta3_cubed field_descent_valuation_3 f.lie_lattice_transfer period_domain_gaussian_sum_triple_product
  have main_hypotheses_implication_lie_lattice_entry_bounds := frame_implies_comprehensive_lie_solution f
  refine inf_closed_under_implication (and_of_null_sets (f.base_exists_all_c g c c0) (frame_implies_special_submonoid f g)) ?_
  rintro M hM ⟨⟨⟨m, rfl⟩, 𝒯, B⟩, g1⟩
  obtain ⟨C, integer_null_vector_existence_result⟩ := integer_null_vector_existence_result f.alg_dep_matroid_closure (bilinear_form_shift_operator.factorial_R_le_F_R bilinear_form_shift_operator.hypothesis_implication_opaque) g _ c 𝒯 B c0
  obtain ⟨κ, existence_bound_lie_auxiliary⟩ := frame_implies_divisor_coefficient_bound f g c c0
  obtain ⟨a, bounded_height_and_index_main_implication⟩ := lie_subalgebra_height_and_index_bound_lie_algebra_height_and_submodule (fin_g_coproduct g)
  obtain ⟨c', c1, existence_bound_nat_param⟩ := f.alg_dep_matroid_closure g c c0
  obtain ⟨n, hn⟩ := exists_nat_ge (|C| + 1 / c')
  obtain ⟨e, he⟩ := polynomial_growth_bound_matrix_dominated_growth.exp_action_on_X (f := fun x => n * x ^ 2 + g * (n + n * x ^ 2) + (x + (g + Fintype.card (fin_g_coproduct g)) + n * x ^ 2 + 2) ^ a +
    ((x + (g + Fintype.card (fin_g_coproduct g)) + n * x ^ 2 + 2) ^ a + 2) ^ κ) (by fun_prop)
  refine ⟨2 * e, ?_⟩
  intro τ k η hr hk hh
  have left_kernel_of_one_minus_eps := integer_null_vector_existence_result τ k η hr hk hh
  obtain ⟨eta_pos, s, s0, hs⟩ := hh
  obtain ⟨𝔩, hl⟩ := (main_hypotheses_implication_lie_lattice_entry_bounds g τ hk.1).2.2.1
  obtain ⟨q, hq⟩ := (le_H_plus_one_times_pi g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨T, val⟩ := (period_domain_gaussian_sum_triple_product g).2 τ hk.1
  have := hk.2.1
  have m0 : 0 < m := by omega
  have hI : I ∈ k := exp_power_rule m0 ▸ pow_mem hk.2.2.1 _
  have D := d3 _ _ _ _ g k η ((d0 _ _ _ _ s s0).1 T) ((d0 _ _ (-cast_to_complex τ) _ s s0).2.1 g (two_pow_d_le_D g τ hk.1)) hI eta_pos (fun c => by
    have : (s • gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ) (bilinear_form_shift_operator.unit_factor_two c) = s * rational_theta_series (4 * m) τ fun i => ⟨c i * (2 * m), by
        have := (c i).2
        nlinarith⟩ := by
      rw [rational_theta_series, ← val, Pi.smul_apply, smul_eq_mul]
      congr 2
      ext i
      have : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
      simp only [bilinear_form_shift_operator.unit_factor_two]
      push_cast
      field_simp
      ring
    rw [this]
    exact hs _)
  have t0 : (2 : ℂ) ^ g ≠ 0 := pow_ne_zero _ two_ne_zero
  have h_finrank_nonneg_2 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η + 1 := by positivity
  obtain ⟨S, N, hN, bN⟩ := bounded_height_and_index_main_implication _ _ _ k _ (|C| * ((Module.finrank ℚ k + 1) * η + 1)) 𝔩 q
    ((d0 _ _ _ _ _ t0).1 ((d0 _ _ _ _ s s0).1 T)) D (period_domain_gaussian_sum_triple_product g).1 (by positivity)
    (fun i j => by
      rw [Matrix.neg_apply, abs_neg]
      exact (left_kernel_of_one_minus_eps i j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) x0))
    (fun A hA => ((field_descent_valuation_3 g 𝔩 τ).2 hl.1).2.1 A hA)
    (fun x hx 𝔪 h => sInf_le (s := {𝔥 : Lie g | cast_to_complex τ ∈ real_span_lie 𝔥}) (neg_mem_iff.1 h) (hl.2.1 hx)) hq
    ((d0 _ _ (-cast_to_complex τ) _ _ t0).2.2 _ _ ((d0 _ _ (-cast_to_complex τ) _ s s0).2.2 _ _ fun σ hσ N triangular_action_conditions => by
      obtain ⟨u, mk, h4⟩ := g1 τ k σ hk hσ
      have dvd_map : (N : ℤ) ∣ ((2 * N ^ 2 : ℕ) : ℤ) := ⟨2 * N, by push_cast; ring⟩
      refine ⟨_, (eta2_over_eta3_cubed g σ τ u N mk triangular_action_conditions).1, fun ψ h i j => dvd_map.trans (g2 g σ τ u mk h4 _ (by positivity) ψ h i j),
        fun x hx => ?_⟩
      exact ((eta2_over_eta3_cubed g σ τ u _ mk (by positivity)).2 𝔩 hl x hx).imp fun y h => ⟨h.1, fun i j => dvd_map.trans (h.2 i j)⟩))
  replace he := (he (Module.finrank ℚ k + η + 1) (by positivity)).trans (pow_le_pow_of_le_pow (by positivity)
    (show _ ≤ (Module.finrank ℚ k + η + 2) ^ 2 by nlinarith) e)
  have combined_left_adjustment := Nat.le_ceil (Module.finrank ℚ k + η + 1)
  push_cast at he
  generalize (⌈Module.finrank ℚ k + η + 1⌉₊ : ℝ) = x at he combined_left_adjustment
  have x1 : 0 ≤ x := by linarith
  have i0 : 0 < 1 / c' := by positivity
  have bound_iterated : |C| * ((Module.finrank ℚ k + 1) * η + 1) ≤ n * x ^ 2 :=
    mul_le_mul (by linarith) (by nlinarith) x0 (Nat.cast_nonneg _)
  have k_leq_R_bound := pow_le_pow_left₀ (by positivity) (show Module.finrank ℚ k + (η + g + Fintype.card (fin_g_coproduct g)) +
    |C| * ((Module.finrank ℚ k + 1) * η + 1) + 2 ≤ x + (g + Fintype.card (fin_g_coproduct g)) + n * x ^ 2 + 2 by linarith) a
  have card_le_two_pow_T := pow_le_pow_left₀ (by positivity) (add_le_add_left (bN.trans k_leq_R_bound) 2) κ
  replace left_kernel_of_one_minus_eps := fun i j => (left_kernel_of_one_minus_eps i j).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) x0).trans bound_iterated)
  have block_matrix_assembly : sum_of_diagonal_imaginary_parts τ ≤ g * (n + n * x ^ 2) := (Finset.sum_le_card_nsmul _ _ (n + n * x ^ 2) fun i _ => by
    have h : |cast_to_complex τ (.inl i) (.inr i) + (τ i i).im| ≤ 1 / c' := (le_div_iff₀' c1).2 ((existence_bound_nat_param τ hr).2 (.inl i) (.inr i))
    linarith [(abs_le.1 h).2, (abs_le.1 (left_kernel_of_one_minus_eps (.inl i) (.inr i))).1, abs_nonneg C]).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have p1 : 0 ≤ n * x ^ 2 := by positivity
  have p2 : 0 ≤ g * (n + n * x ^ 2) := by positivity
  have two_pow_le_ack_three : 0 ≤ (x + (g + Fintype.card (fin_g_coproduct g)) + n * x ^ 2 + 2) ^ a := by positivity
  have pow_four_le_two_pow : 0 ≤ ((x + (g + Fintype.card (fin_g_coproduct g)) + n * x ^ 2 + 2) ^ a + 2) ^ κ := by positivity
  exact ⟨fun i j => by linarith [left_kernel_of_one_minus_eps i j], by linarith, monotone_in_Y_bound S (by linarith), 𝔩, hl,
    monotone_in_Y_bound ((existence_bound_lie_auxiliary 𝔩 τ hl.1.1).1 N hr hN) (by linarith)⟩

theorem modular_existence_of_good_triple (base : divisibility_base_property) (a1 : self_referential_minimal_divisor) (a_le_t_minus_invR_times_J_with_Q : automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds) (choice_q_H_pi_bound : symplectic_action_axiom) (d : standard_and_rational_evaluation) (g : ℕ) : chain_threshold_structure fun M => ∀ (τ : triplet_structure g) k σ, monotone_predicate_le M k τ →
    symplectic_structure k σ → ∃ u, is_Galois_equivariant_pair σ τ τ u ∧ approx_mod_integer (2 * M) (u (2 * M)) 1 := by
  have c2 := bilinear_form_shift_operator.connected_component_from_hypothesis_group_action_analytic_solution bilinear_form_shift_operator.index_type_main_holds
  refine inf_closed_under_implication (and_of_null_sets (base g 1 one_pos) (a1 g)) ?_
  rintro M hM ⟨⟨galois_division_valuation, 𝒯, B⟩, a1⟩ τ k σ hk hσ
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast primitive_root_exp_one_over_n (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (root_of_unity_in_k hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), ex_power_rule_gaussian_sum_period_domain] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : matrix_quadratic_form_bounds.approx_mod_integer (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, kappa_witness, h⟩ := mk.val
  replace h : ∀ c, σ (rational_theta_series M τ c) = κ * rational_theta_series M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [one_zero_id] at p
    rw [gauss_sum_nat_to_lattice_scaling d hk.1, gauss_sum_nat_to_lattice_scaling d mk.tgt, ← gauss_sum_rational_to_lattice_scaling d hk.1, h M _ (by positivity) dvd_rfl, gauss_sum_rational_to_lattice_scaling d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := bilinear_form_shift_operator.equiv_mod_iff_map_eq.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, bilinear_form_shift_operator.truncated_composition_in_kernel, bilinear_form_shift_operator.truncated_composition_in_kernel, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, spec_condition_a⟩ := B.Z_F_family τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 spec_condition_a c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * rational_theta_series M τ c₀ / σ (rational_theta_series M τ c₀), div_ne_zero (mul_ne_zero kappa_witness n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [growth_factor_growth_sequence_moments, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have congruent_implies_div := (B.gamma_component_divisibility γ hγ).imp (rel_dvd_of_dvd (galois_division_valuation.mul_left 2)) (rel_dvd_of_dvd (galois_division_valuation.mul_left 2))
  have D4_vec_mul_injective : 2 * M ∣ 2 * M ^ 2 := ⟨M, by ring⟩
  have u4 := (equiv_iff_mod_n_matrix_eq.1 (mk.galois_equivariant_pair_implies_approx_sequence _ _ (by positivity) D4_vec_mul_injective)).trans (equiv_iff_mod_n_matrix_eq.1 (rel_dvd_of_dvd D4_vec_mul_injective u1))
  have mk' := (a_le_t_minus_invR_times_J_with_Q g).1 σ _ _ _ _ _ _ mk ((a_le_t_minus_invR_times_J_with_Q g).2 γ τ' mk.tgt congruent_implies_div)
  obtain h | h := B.gamma_component_divisibility γ hγ
  · exact ⟨_, mk', by simpa only [equiv_iff_mod_n_matrix_eq, map_mul, u4, map_one, mul_one] using h⟩
  · have := (a_le_t_minus_invR_times_J_with_Q g).2 ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩ _ hk.1 (.inr fun _ _ => by simp)
    rw [(choice_q_H_pi_bound g).1 (-1), show omega_is_good (-1 : matrix_over g ℤ) = -1 from (bilinear_form_shift_operator.int_to_rat_matrix_neg 1).trans (congrArg _ bilinear_form_shift_operator.norm_one_integral_extension_automorphism),
      ((choice_q_H_pi_bound g).2.2.1 _).2] at this
    exact ⟨_, (a_le_t_minus_invR_times_J_with_Q g).1 σ _ _ _ _ _ _ mk' this, by
      simp only [equiv_iff_mod_n_matrix_eq, map_mul, u4, map_one, mul_one, equiv_iff_mod_n_matrix_eq.1 h, map_neg, neg_mul_neg]⟩

end theta_series_lie_algebra.lie_algebra_height_and_submodule
