import Proofs.normed_base_field
import Proofs.valuation_approximation_2

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

theorem sixteenth_root_power_identity {f : ℝ} (pair_zero_eq_encode_decode_state : 0 ≤ f) (h : f ^ 16 = 1 / 2) (q : ℝ) (m : ℕ) (e : q * (16 : ℕ) = m) : f ^ m = pair_lift_map q :=
  (pow_left_inj₀ (pow_nonneg pair_zero_eq_encode_decode_state m) (function_positivity q).le (by norm_num : 16 ≠ 0)).1 (by
    rw [power_identity_half q 16 m e, ← h, ← pow_mul, ← pow_mul, mul_comm])

theorem main_result_conjunction_implies_opaque : conjunction_implies_opaque_result_def := by
  rintro hSp K F _ _ _ _ _ _ D a la h2 hR ⟨α, v₁, v₂, ρ, s, hα, h1, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩
  haveI := hR.field_is
  obtain ⟨C, hx, hz, hp, hz', h12⟩ := hR.exists_constants_matching_data h2
  have s1 : element_a2_minus_one a = (C.z - 1 : unit_ball_subring_valuation_derivation_core K (a 1)) := by rw [element_a2_minus_one, ← hz]; rfl
  have s2 : element_a0_minus_a1 a = (C.x - twentieth_root_of_J K (a 1) : unit_ball_subring_valuation_derivation_core K (a 1)) := by rw [element_a0_minus_a1, ← hx]; rfl
  have norm_of_two_eq_half : ‖v₂‖ ≤ max ‖v₁‖ ‖ρ‖ := by
    have := IsUltrametricDist.norm_add_le_max v₁ (v₂ - v₁)
    rw [add_sub_cancel, norm_sub_rev] at this
    exact this.trans (max_le_max le_rfl h4)
  have h_norm_inv : ‖ρ‖ < 1 := lt_of_not_ge fun b => by
    have g23_has_valuation_one := (IsUltrametricDist.norm_add_le_max 1 v₂).trans
      (max_le (norm_one.le.trans b) (norm_of_two_eq_half.trans (max_le (h3.le.trans b) le_rfl)))
    have product_le_exponential := congrArg norm h5
    rw [norm_pow, norm_mul, norm_mul] at product_le_exponential
    have card_le_two_pow_threshold : ‖α‖ * ‖v₁‖ < 1 := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (h1.trans h3) h3.le
    nlinarith [mul_le_mul_of_nonneg_left g23_has_valuation_one (mul_nonneg (norm_nonneg α) (norm_nonneg v₁))]
  have degree_triple := norm_of_two_eq_half.trans_lt (max_lt h3 h_norm_inv)
  have mul_le_scaled_3 := h7.valuation_lt_r h2 one_pos
  have lift : ∀ c : K, ‖c‖ ≤ 1 → ∃ g : unit_ball_subring_valuation_derivation_core K (a 1), element_in_image_of_embedding g ∧ (g : F) = algebraMap K F c ∧ cross_pair_norm g = ‖c‖ :=
    fun c h => ⟨unit_ball_embedding c h, unit_ball_embedding_is_integral _ _, rfl, norm_of_unit_ball_embedding _ _⟩
  obtain ⟨μ, h_homogeneous_dynamics, h_mu_eq, h_mu_no_fixed⟩ := lift v₁ h3.le
  obtain ⟨ν, h_card_bound_9, f_def, h_lift_degree⟩ := lift v₂ degree_triple.le
  obtain ⟨r, cr, scaled_lambda, galois_topology_filter⟩ := lift ρ h_norm_inv.le
  obtain ⟨β, cβ, eβ, nβ⟩ := lift α (h1.trans h3).le
  obtain ⟨S, rfl⟩ : ∃ S : unit_ball_subring_valuation_derivation_core K (a 1), (S : F) = s := ⟨⟨s, (pow_le_one_iff_of_nonneg (approximation_norm_nonneg _) two_ne_zero).1 (by
    rw [← valuation_pow_eq_pow_valuation_derivation_core]; simpa using ad mul_le_scaled_3.le valuation_t_le_one)⟩, rfl⟩
  have hS : cross_pair_norm (S ^ 2 - twentieth_root_of_J K (a 1)) < 1 := mul_le_scaled_3
  have e1 : β ^ 4 = 2 := Subtype.ext ((show (β : F) ^ 4 = 2 by rw [eβ, ← map_pow, hα, map_ofNat]).trans
    (map_ofNat (unit_ball_subring_valuation_derivation_core K (a 1)).subtype 2).symm)
  have e2 : r ^ 2 = β * μ * (1 + ν) := Subtype.ext (show (r : F) ^ 2 = β * μ * (1 + ν) by
    rw [scaled_lambda, eβ, h_mu_eq, f_def, ← map_pow, h5, map_mul, map_mul, map_add, map_one])
  have ratio_bilinear_derivation_difference : C.z - 1 = μ * twentieth_root_of_J K (a 1) + ν + r * S := Subtype.ext (by rw [← s1, reduction_coordinate_height_dichotomy, ← h_mu_eq, ← f_def, ← scaled_lambda]; rfl)
  have bounded_rational_projection_from_linear_map : cross_pair_norm (ν - μ) ≤ cross_pair_norm r := by
    rw [galois_topology_filter]; refine le_trans (le_of_eq ?_) h4
    rw [norm_sub_rev, ← approximation_norm_of_embedding (t := a 1), map_sub, ← h_mu_eq, ← f_def]; rfl
  have bounded_height_and_index_main_implication : cross_pair_norm (C.x - twentieth_root_of_J K (a 1) - (C.z - 1)) ≤ cross_pair_norm r := by rw [s1, s2] at z_sub_x_ne_zero; rw [galois_topology_filter]; exact z_sub_x_ne_zero.valuation_lt_r
  have hβ : cross_pair_norm β < cross_pair_norm μ := by rwa [nβ, h_mu_no_fixed]
  have hμ : cross_pair_norm μ < 1 := by rwa [h_mu_no_fixed]
  have hr : cross_pair_norm r ≤ cross_pair_norm μ := (square_order_strict_monotone (((congrArg cross_pair_norm e2).trans_le (valuation_mul_le_left _ _)).trans_lt (norm_mul_lt_sq_of_lt_le hβ le_rfl))).le
  have m1 : cross_pair_norm (C.z - 1) ≤ cross_pair_norm μ := (congrArg cross_pair_norm (by linear_combination ratio_bilinear_derivation_difference)).trans_le
    (valuation_add_le_max_valuation_derivation_core_2 (valuation_add_le_max_valuation_derivation_core_2 (valuation_mul_le_left μ (1 + twentieth_root_of_J K (a 1))) (bounded_rational_projection_from_linear_map.trans hr)) ((valuation_mul_le_left r S).trans hr))
  have implication_chain_2 : cross_pair_norm (2 : unit_ball_subring_valuation_derivation_core K (a 1)) < cross_pair_norm (μ ^ 4) := by
    rw [← e1, norm_pow_valuation_derivation_core, norm_pow_valuation_derivation_core]; exact pow_lt_pow_left₀ hβ (norm_nonneg_valuation_derivation_core _) four_ne_zero
  obtain ⟨φ, b, δ, N⟩ := C.index_shift_fn h_homogeneous_dynamics implication_chain_2.le m1 ((congrArg cross_pair_norm (by ring)).trans_le (valuation_add_le_max_valuation_derivation_core_2 (bounded_height_and_index_main_implication.trans hr) m1))
  obtain ⟨π, dynamical_system, rfl⟩ := N.homogeneous_dynamical_system.H_sq_root two_pos
  have hπ : cross_pair_norm π < 1 := by
    have := (h_homogeneous_dynamics.pow 4).valuation_lt_of_unit_mul ((congrArg cross_pair_norm N.two.symm).trans_lt implication_chain_2)
    rw [← pow_mul, norm_pow_valuation_derivation_core] at this
    exact lt_of_pow_lt_pow_left₀ _ zero_le_one (by rwa [one_pow])
  have nonzero_weight_existence_main_implication_chains_2 : r ^ 8 = (μ * π ^ 2) ^ 8 * (1 + ν) ^ 4 := by
    rw [show r ^ 8 = (r ^ 2) ^ 4 by ring, e2]; linear_combination μ ^ 4 * (1 + ν) ^ 4 * (e1 + N.two)
  have h_weight_3 := norm_le_of_pow_norm_le (by norm_num) ((congrArg cross_pair_norm nonzero_weight_existence_main_implication_chains_2).trans_le (valuation_mul_le_left _ _))
  obtain ⟨j, moment_generating_function, -⟩ := (h_homogeneous_dynamics.mul N.homogeneous_dynamical_system).factor_unit_valuation_le h_weight_3
  obtain ⟨w, embed_torsion, option_indexed_sequence, -⟩ := (h_homogeneous_dynamics.mul N.homogeneous_dynamical_system).factor_unit_valuation_le (bounded_rational_projection_from_linear_map.trans h_weight_3)
  replace option_indexed_sequence := option_indexed_sequence (h_card_bound_9.sub_2 h_homogeneous_dynamics)
  have opaque_ten_hypothesis_implication_chain : j ^ 2 ^ 3 = (1 + ν) ^ 4 :=
    mul_left_cancel₀ (pow_ne_zero 8 (mul_ne_zero N.mu_is_nonzero N.phi_is_nonzero)) (by rw [← nonzero_weight_existence_main_implication_chains_2, moment_generating_function]; ring)
  have idempotent_commutes_with_a : b = 1 + twentieth_root_of_J K (a 1) + π ^ 2 * (j * S + w) :=
    mul_left_cancel₀ N.mu_is_nonzero (by linear_combination ratio_bilinear_derivation_difference - N.hz + embed_torsion + S * moment_generating_function)
  obtain ⟨R, -⟩ := C.red [] trivial
  have shift_preserves_span_pair : mem_gauss_valuation_set 1 (j * S) := by
    have := N.ga
    have e : b - 1 - twentieth_root_of_J K (a 1) - π ^ 2 * w = π ^ 2 * (j * S) := by linear_combination idempotent_commutes_with_a
    obtain ⟨y, hy, -, gy⟩ := N.homogeneous_dynamical_system.factor_unit_valuation_le ((congrArg cross_pair_norm e).trans_le (valuation_mul_le_left _ _))
    rw [mul_left_cancel₀ N.phi_is_nonzero (e.symm.trans hy)]; exact gy 1 (by gg)
  obtain ⟨b', c, r', n, Q, M⟩ := N.submodule_map_by_matrix hμ hπ dynamical_system option_indexed_sequence shift_preserves_span_pair idempotent_commutes_with_a ((R.ker _).2 fun v => by
    have a1 := congrArg (R.ρ v) opaque_ten_hypothesis_implication_chain
    have a2 := R.z hS v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2 ⊢
    rw [R.z (h_lift_degree.trans_lt degree_triple), add_zero, one_pow] at a1
    rw [data_struct.iterated_frobenius (R.G v) 3 (R.ρ v j) 1 (by rw [a1, one_pow]), one_mul, a2])
  have l1 : C.z - 1 - μ * (1 + twentieth_root_of_J K (a 1)) = μ * (π * (π * (j * S + w))) := by linear_combination N.hz + μ * idempotent_commutes_with_a
  have height_2_decomposition : C.x - twentieth_root_of_J K (a 1) - μ * (1 + twentieth_root_of_J K (a 1)) = μ * (π * (π * (j * S + w + δ))) := by
    linear_combination N.hx + μ * idempotent_commutes_with_a
  have height_2_forces_zero : ∀ {y z : unit_ball_subring_valuation_derivation_core K (a 1)}, y = μ * (π * z) → cross_pair_norm y < cross_pair_norm μ := fun e =>
    (congrArg cross_pair_norm e).trans_lt (h_homogeneous_dynamics.lower_tail_sup N.mu_is_nonzero ((valuation_mul_le_left _ _).trans_lt hπ))
  have decompose_height4_element : ∀ {y z : unit_ball_subring_valuation_derivation_core K (a 1)}, y - μ * (1 + twentieth_root_of_J K (a 1)) = μ * (π * z) →
      Lt_relation K (a 1) ((y : F) ^ 2 - (algebraMap K F v₁ * (1 + a 1)) ^ 2) (‖v₁‖ ^ 2) := fun {y z} e => by
    rw [← h_mu_no_fixed, ← h_mu_eq, ← norm_pow_valuation_derivation_core]
    exact implies_valuation_lt ((congrArg cross_pair_norm (show y ^ 2 - (μ * (1 + twentieth_root_of_J K (a 1))) ^ 2 = _ by
      linear_combination (y - μ * (1 + twentieth_root_of_J K (a 1))) * e)).trans_lt
      (norm_mul_lt_sq_of_lt_le (height_2_forces_zero e) (valuation_mul_le_left μ (π * z + 2 * (1 + twentieth_root_of_J K (a 1))))))
  obtain ⟨f1, f2, ⟨k, k', ⟨k₀, eval2_hom_from_base⟩, ⟨k₁, vertex_budget_sum⟩, parametric_hypotheses_imply_cardinality_bound⟩, ⟨i, ⟨i₀, block_index_injection⟩, pair_four_eq_and⟩, l, l', ⟨l₀, el⟩, ⟨l₁, p_adic_hensellifting⟩, pair_five_eq_ex, G_property_6, G_property_7⟩ :=
    M.fin fun k k' m ⟨k₀, eval2_hom_from_base⟩ ⟨k₁, vertex_budget_sum⟩ cm m0 a1 a2 => by
      obtain ⟨m₀, -, nm⟩ := cm.val
      have p1 := norm_pos_of_ne_zero_valuation_derivation_core N.mu_is_nonzero
      obtain ⟨c, hc⟩ := hSp K F D a la h2 hR v₁ 0 k₀ k₁ (cross_pair_norm (μ * m)) (norm_pos_of_ne_zero_valuation_derivation_core (mul_ne_zero N.mu_is_nonzero m0)) h3 (by simp)
        (by rw [map_zero, zero_mul, add_zero, s1]; exact decompose_height4_element l1)
        (by rw [map_zero, zero_mul, zero_mul, add_zero, s2]; exact decompose_height4_element height_2_decomposition)
        (by rw [← h12, ← eval2_hom_from_base, ← hx]; exact Le_implies_valuation_le a1) (by rw [← hz', ← vertex_budget_sum, ← hz]; exact Le_implies_valuation_le a2)
        (norm_pos_iff.1 (p1.trans_eq h_mu_no_fixed))
      rw [h_homogeneous_dynamics.valuation_mul_nonneg, ← h_mu_no_fixed, mul_div_cancel_left₀ _ p1.ne', nm, ← hp, ← hx, ← hz] at hc
      have g23_has_valuation_one := hc.valuation_lt_r.trans nm.ge
      have product_le_exponential := valuation_sub_le_valuation_derivation_core (norm_le_one_valuation_derivation_core C.p) (g23_has_valuation_one.trans (norm_le_one_valuation_derivation_core m))
      have card_le_two_pow_threshold : valuation_lt_r K (a 1) ((C.x : F) * C.z) = 1 := ((congrArg cross_pair_norm (mul_one (C.x * C.z)).symm).trans (C.unit_mul_preserves_order fun R v => by
        rw [map_mul, M.rho_x_equals_T, M.rho_z_equals_one, mul_one]; exact valuation_structure_valuation_derivation_core.t_ne_zero_lemma (R.theta_diff_in_valuation_subring v))).trans norm_of_one
      rw [sub_sub_cancel, mul_assoc, embed_equivariant, card_le_two_pow_threshold, mul_one] at product_le_exponential
      exact ⟨unit_ball_embedding c product_le_exponential, unit_ball_embedding_is_integral _ _, g23_has_valuation_one⟩
  rw [norm_pow_valuation_derivation_core] at f1 parametric_hypotheses_imply_cardinality_bound pair_four_eq_and G_property_7
  rw [sixteenth_root_power_identity (norm_nonneg_valuation_derivation_core _) f1 (7 / 4) 28 (by norm_num)] at parametric_hypotheses_imply_cardinality_bound
  rw [sixteenth_root_power_identity (norm_nonneg_valuation_derivation_core _) f1 (3 / 2) 24 (by norm_num)] at pair_four_eq_and
  rw [sixteenth_root_power_identity (norm_nonneg_valuation_derivation_core _) f1 (1 / 2) 8 (by norm_num)] at G_property_7
  have two : ((2 : unit_ball_subring_valuation_derivation_core K (a 1)) : F) = 2 := map_ofNat (unit_ball_subring_valuation_derivation_core K (a 1)).subtype 2
  refine ⟨⟨⟨v₁, ?_, ?_, ?_⟩, ⟨_, h7⟩, ⟨k₀, k₁, ?_⟩, i₀, ?_⟩, l₀, l₁, ?_, ?_, ?_⟩
  · rw [← approximation_norm_of_embedding (t := a 1), map_sub, map_pow, map_ofNat, ← h_mu_eq, ← two]; exact f2
  · rw [s1, ← h_mu_no_fixed, ← h_mu_eq]; exact implies_valuation_lt (height_2_forces_zero l1)
  · rw [s2, ← h_mu_no_fixed, ← h_mu_eq]; exact implies_valuation_lt (height_2_forces_zero height_2_decomposition)
  · rw [← hz, ← eval2_hom_from_base, ← vertex_budget_sum]; exact Le_implies_valuation_le parametric_hypotheses_imply_cardinality_bound
  · rw [← hp, ← hx, ← hz, ← block_index_injection]; exact Le_implies_valuation_le pair_four_eq_and
  · rw [← approximation_norm_of_embedding (t := a 1), map_sub, map_one, ← el]; exact pair_five_eq_ex
  · rw [← approximation_norm_of_embedding (t := a 1), map_sub, map_pow, map_ofNat, ← p_adic_hensellifting, ← two]; exact G_property_6
  · rw [← hx, ← hz, ← el, ← p_adic_hensellifting]; exact Le_implies_valuation_le G_property_7

end bounded_height_framework.valuation_derivation_core
