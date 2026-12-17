import Proofs.weight_decomposition_nilpotent
import Proofs.valuation_property_template

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix
open L (parabolic_automorphism_structure)
section decidable_eq_a
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K]
variable [CharZero K]
end decidable_eq_a
section section_name_79
variable {R : Type} [Ring R]
end section_name_79
section h_section_26
variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l}
  (d : bounded_valuation_data L l c a β B δ w t)
end h_section_26
section h_decidable_eq
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] {v : Val K}
end h_decidable_eq
section section_name_43
variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l}
  (d : bounded_valuation_data L l c a β B δ w t)
end section_name_43
section h_section_67
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K]
end h_section_67
section h_section_3
variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l}
  (d : bounded_valuation_data L l c a β B δ w t)
end h_section_3
section section_name_21
variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l}
  (d : bounded_valuation_data L l c a β B δ w t)
end section_name_21
section w_section_2
variable {R : Type} [Ring R]
end w_section_2
section section_name_96
variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l}
  (d : bounded_valuation_data L l c a β B δ w t)
end section_name_96
section h_section_16
variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l}
  (d : bounded_valuation_data L l c a β B δ w t)
end h_section_16
section section_label_3
variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l}
  (d : bounded_valuation_data L l c a β B δ w t)
end section_label_3
theorem conditional_property_transfer [fast_growing_bounds_algebraic.T.Sc] (h_witness_74 : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.frobenius_lift_theta_axioms_bundle) (hU : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.filtered_lifting_statement) (hE : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.unipotent_surjection_statement) (hG : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.axiom_set_for_main_theorem) : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.step_5_property := by
  intro c
  obtain ⟨complex_valued_function, hCF⟩ := h_witness_74 c
  obtain ⟨closure_weighted_set, h_approx_9⟩ := hU c
  obtain ⟨extend_graph_with_multiplicities, hCE⟩ := hE c
  obtain ⟨shifted_distance_log_sum_bound, h_obtained_16⟩ := hG c
  refine ⟨2 * (extend_graph_with_multiplicities + shifted_distance_log_sum_bound + complex_valued_function + closure_weighted_set + 4), fun C hC => ⟨0, fun n L l _ a β B δ w t d => ?_⟩⟩
  have hF := hCF n L ℚ_[l] (p_adic_val l) _ d.ok.1
  have hU' := h_approx_9 n L ℚ_[l] (p_adic_val l) _ d.ok.1
  have h_k_exists_3 := hCE n L ℚ_[l] (p_adic_val l) _ d.ok.1
  have hg : spectral_decomposition_property_weight_decomposition_proximity L l β shifted_distance_log_sum_bound c := h_obtained_16 n L ℚ_[l] (p_adic_val l) _ d.ok.1
  intro k hk
  have h_last_bound_4 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have h_l_ne_one : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := l_pow_at_least_one β
  have corollary_Q : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  have h_pow_bound_27 : (0 : ℝ) < (l : ℝ) ^ (C * β) := pow_pos h_last_bound_4 _
  obtain ⟨h_ker_finrank_eq, h_second_constraint, -, h_multiple_constraint, multiple_constraints⟩ := element_in_multiple_constraints d hk
  obtain ⟨h_alg_map_mem, from_membership, hki⟩ := contraction_group_element_properties h_ker_finrank_eq
  obtain ⟨h_proximity_bound, h_proximity_3⟩ := group_element_proximity_bound h_ker_finrank_eq
  obtain ⟨⟨l_maps_to_zero, h_pair_5⟩, orthogonality_condition, commutes_result⟩ := group_element_diagonalizable_and_commutes h_alg_map_mem
  have hce := centralizer_of_set_element_commutes h_second_constraint
  have h_commute_10 : d.e * k⁻¹.1 = k⁻¹.1 * d.e := hce.2 _ (by simp)
  have h_nk_plus_k_bound : w.1 * k.1 = k.1 * w.1 := hce.1 _ (by simp)
  have b_is_homogeneous : OpSubgroupStructure (p_adic_val l) ((l : ℝ) ^ β) d.h := d.extract_witness_from_existential_bounded_field_degree_framework.1 d.h (by simp)
  have h_not_in_ideal_2 : d.h ∈ LinearMap.range d.e.mulVecLin := (range_mulVecLin_fixed_point d).2 d.ty.1.mem.1
  have hz := d.ty.1.level_c_preservation.1
  have h_r_ne_zero : |((l : ℝ) ^ (C * β))⁻¹| = ((l : ℝ) ^ (C * β))⁻¹ := abs_of_pos (inv_pos.2 h_pow_bound_27)
  have hz2 : bounded_representation_data L c (k⁻¹.1 *ᵥ d.h) := group_action_preserves_height_bound (g := k⁻¹) h_pair_5 hz
  have h_in_range : k⁻¹.1 *ᵥ d.h ∈ LinearMap.range d.e.mulVecLin := (range_mulVecLin_fixed_point d).2 (by
    rw [mulVec_mulVec, h_commute_10, ← mulVec_mulVec, d.ty.1.mem.1])
  have degree_le_x : k.1 *ᵥ (k⁻¹.1 *ᵥ d.h) = d.h := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have h_fderiv_dot : OpSubgroupStructure (p_adic_val l) (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) (k⁻¹.1 *ᵥ d.h - d.h) := by
    have := h_proximity_3.fin_enum_to_poly_ring b_is_homogeneous (abs_nonneg _) corollary_Q
    rw [h_r_ne_zero, sub_mulVec, one_mulVec] at this; exact this
  have hr0 : (0 : ℝ) ≤ ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have hrs : ((l : ℝ) ^ (a + C * β))⁻¹ ≤ ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β :=
    (inv_anti₀ h_pow_bound_27 (pow_le_pow_right₀ l_at_least_one_weight_decomposition_proximity_2 (by omega))).trans (le_mul_of_one_le_right (by positivity) hb1)
  have quadratic_form_bound_by_rank : ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β ≤ (l : ℝ) ^ β :=
    mul_le_of_le_one_left corollary_Q (inv_le_one_of_one_le₀ (one_le_pow₀ l_at_least_one_weight_decomposition_proximity_2))
  have h_pow_le_pow_14 : ((l : ℝ) ^ β) ^ complex_valued_function ≤ (l : ℝ) ^ (C * β) := by
    rw [← pow_mul]; exact pow_le_pow_right₀ l_at_least_one_weight_decomposition_proximity_2 (by rw [mul_comm C β]; exact Nat.mul_le_mul_left β (by omega))
  have commutator_in_r : ((l : ℝ) ^ β) ^ complex_valued_function * ((l : ℝ) ^ (a + C * β))⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ (pow_pos h_last_bound_4 _), one_mul]
    exact h_pow_le_pow_14.trans_lt (pow_lt_pow_right₀ h_l_ne_one (by have := d.ok.2; omega))
  have h_last_intro_3 : ∀ i, witt_congruence_pair (p_adic_val l) ((l : ℝ) ^ (a + C * β))⁻¹
      (LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i) (lo L d.h i) ∧
      Module.finrank ℚ_[l] ↥(LinearMap.range d.e.mulVecLin ⊓ lo L d.h i) ≤
        Module.finrank ℚ_[l] ↥(LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i) := fun i => by
    refine ⟨fun x hx s hs hxs => ?_, ?_⟩
    · have hkx : k.1 *ᵥ x ∈ lo L d.h i := by
        have := group_action_preserves_lower_weight_space l_maps_to_zero (Submodule.mem_inf.1 hx).2; rwa [degree_le_x] at this
      obtain ⟨y, hy, unique_derivation_implies_homogeneous_irreducibility, h_y_decomp⟩ := contraction_approximation_in_low_space (inv_mem h_multiple_constraint) i _ hkx s hs (by simpa using from_membership.fin_enum_to_poly_ring hxs zero_le_one hs)
      refine ⟨y, hy, unique_derivation_implies_homogeneous_irreducibility, ?_⟩
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec, abs_of_nonneg hr0] at h_y_decomp; exact h_y_decomp
    · have hinj : Function.Injective k⁻¹.1.mulVecLin := fun u v huv => by
        have := congrArg k.1.mulVecLin huv
        simpa [mulVec_mulVec] using this
      have hle : (LinearMap.range d.e.mulVecLin ⊓ lo L d.h i).map k⁻¹.1.mulVecLin ≤
          LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
        refine Submodule.mem_inf.2 ⟨(range_mulVecLin_fixed_point d).2 ?_, group_action_preserves_lower_weight_space h_pair_5 hx2⟩
        simp only [Matrix.mulVecLin_apply]
        rw [mulVec_mulVec, h_commute_10, ← mulVec_mulVec, (range_mulVecLin_fixed_point d).1 hx1]
      rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)]
      exact Submodule.finrank_mono hle
  obtain ⟨u, u', hu, hu', h_infimum⟩ := (hF _ d.h (k⁻¹.1 *ᵥ d.h) _ _ hz b_is_homogeneous (range_mulVecLin_is_sub_ideal d) h_not_in_ideal_2 hr0 hrs quadratic_form_bound_by_rank).1
    (range_mulVecLin_no_center d) hz2 h_in_range h_fderiv_dot commutator_in_r h_last_intro_3

  have h_power_bound_17 : ((l : ℝ) ^ β) ^ complex_valued_function * ((l : ℝ) ^ (a + C * β))⁻¹ ≤ (l : ℝ) ^ β := commutator_in_r.le.trans hb1
  have h_coeff_eq_11 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ complex_valued_function * ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have r_le_lambda_sq : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ complex_valued_function * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) := by positivity
  have h_valuation_bound_13 : ((l : ℝ) ^ β) ^ complex_valued_function * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) ≤ (l : ℝ) ^ β := by
    rw [← mul_assoc]; exact mul_le_of_le_one_left corollary_Q (by rw [mul_inv_le_iff₀ h_pow_bound_27, one_mul]; exact h_pow_le_pow_14)
  have growth_parameters_bound : OpSubgroupStructure (p_adic_val l) ((l : ℝ) ^ β) (-d.h) := fun i => by simpa using b_is_homogeneous i
  have map_cast_mul := (hU' _ d.h _ hz b_is_homogeneous (range_mulVecLin_is_sub_ideal d) h_not_in_ideal_2 h_coeff_eq_11 h_power_bound_17).2 u hu
  have h_prob_indep_4 := (hU' _ (-d.h) _ (weight_negation_preservation hz) growth_parameters_bound (range_mulVecLin_is_sub_ideal d) (neg_mem h_not_in_ideal_2) r_le_lambda_sq h_valuation_bound_13).2 u' hu'
  have h_preimage_mem := (hU' _ d.h _ hz b_is_homogeneous (range_mulVecLin_is_sub_ideal d) h_not_in_ideal_2 h_coeff_eq_11 h_power_bound_17).2 u⁻¹ map_cast_mul.2.2.1
  have unitary_apply := (hU' _ (-d.h) _ (weight_negation_preservation hz) growth_parameters_bound (range_mulVecLin_is_sub_ideal d) (neg_mem h_not_in_ideal_2) r_le_lambda_sq h_valuation_bound_13).2 u'⁻¹ h_prob_indep_4.2.2.1
  have huG : u ∈ G L ℚ_[l] := h_k_exists_3.1 map_cast_mul.1
  have h_u_in_gal : u' ∈ G L ℚ_[l] := h_k_exists_3.1 h_prob_indep_4.1
  have h_g_dominates : k * u * u' ∈ G L ℚ_[l] := mul_mem (mul_mem h_alg_map_mem huG) h_u_in_gal
  have hgh : (k * u * u').1 *ᵥ d.h = d.h := by
    rw [mul_assoc, Units.val_mul, ← mulVec_mulVec, ← h_infimum, degree_le_x]
  have hwk : w * k = k * w := Units.ext (by simpa using h_nk_plus_k_bound)
  have e1 : w * (k * u * u') = k * (w * u) * u' := by
    rw [show w * (k * u * u') = (w * k) * u * u' by group, hwk]; group
  have e2 : k * (w * u) * u' = k * u * (w * u') := by rw [decomposition_element_commutes_w d h_k_exists_3.2.1 hu]; group
  have g_inverse_lipschitz : k * u * (w * u') = k * u * u' * w := by rw [decomposition_element_commutes_w d h_k_exists_3.2.1 hu']; group
  have h_approx_bound_19 : w * (k * u * u') = (k * u * u') * w := e1.trans (e2.trans g_inverse_lipschitz)
  have w_nhds_subset : ((l : ℝ) ^ β) ^ (closure_weighted_set + complex_valued_function + 1) * ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β ≤ ‖(3 : ℚ_[l])‖ := by
    have := exponential_decay_bound_weight_decomposition_proximity d (closure_weighted_set + complex_valued_function + 2) C (by omega)
    rw [div_eq_mul_inv] at this
    exact le_trans (le_of_eq (by ring)) this
  have hε0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ (closure_weighted_set + complex_valued_function + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by positivity
  have epsilon_n_eq_one : ((l : ℝ) ^ β) ^ (closure_weighted_set + complex_valued_function + 1) * ((l : ℝ) ^ (C * β))⁻¹ ≤ 1 :=
    (le_mul_of_one_le_right hε0 hb1).trans (w_nhds_subset.trans (norm_of_three_bounded (l := l)).2)
  have epsilon_minus_one_mem : ((l : ℝ) ^ β) ^ closure_weighted_set * (((l : ℝ) ^ β) ^ complex_valued_function * ((l : ℝ) ^ (a + C * β))⁻¹) ≤
      ((l : ℝ) ^ β) ^ (closure_weighted_set + complex_valued_function + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by
    calc _ ≤ ((l : ℝ) ^ β) ^ closure_weighted_set * (((l : ℝ) ^ β) ^ complex_valued_function * ((l : ℝ) ^ (C * β))⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (inv_anti₀ h_pow_bound_27 (pow_le_pow_right₀ l_at_least_one_weight_decomposition_proximity_2 (by omega))) (by positivity)) (by positivity)
      _ ≤ _ := by
          rw [show ((l : ℝ) ^ β) ^ (closure_weighted_set + complex_valued_function + 1) * ((l : ℝ) ^ (C * β))⁻¹ =
            ((l : ℝ) ^ β) ^ closure_weighted_set * (((l : ℝ) ^ β) ^ complex_valued_function * ((l : ℝ) ^ (C * β))⁻¹) * (l : ℝ) ^ β by ring]
          exact le_mul_of_one_le_right (by positivity) hb1
  have hε2 : ((l : ℝ) ^ β) ^ closure_weighted_set * (((l : ℝ) ^ β) ^ complex_valued_function * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β)) =
      ((l : ℝ) ^ β) ^ (closure_weighted_set + complex_valued_function + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by ring
  have h_eps_cubed_le_eps : |((l : ℝ) ^ (C * β))⁻¹| ≤ ((l : ℝ) ^ β) ^ (closure_weighted_set + complex_valued_function + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by
    rw [h_r_ne_zero]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb1)
  have hu1 := matrix_norm_bound_monotone map_cast_mul.2.1 epsilon_minus_one_mem
  have unit_factorization_cond : lifting_condition_integrality_embedding_bounded (p_adic_val l) (((l : ℝ) ^ β) ^ (closure_weighted_set + complex_valued_function + 1) * ((l : ℝ) ^ (C * β))⁻¹) (u'.1 - 1) := by
    have := h_prob_indep_4.2.1; rw [hε2] at this; exact this
  have h_one_le_k := matrix_norm_bound_monotone h_proximity_bound h_eps_cubed_le_eps
  have hku : lifting_condition_integrality_embedding_bounded (p_adic_val l) (((l : ℝ) ^ β) ^ (closure_weighted_set + complex_valued_function + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u).1 - 1) := by
    rw [Units.val_mul]; simpa using approx_product_bound from_membership hu1 h_one_le_k hε0 hε0
  have hg1 : lifting_condition_integrality_embedding_bounded (p_adic_val l) (((l : ℝ) ^ β) ^ (closure_weighted_set + complex_valued_function + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u * u').1 - 1) := by
    rw [Units.val_mul (k * u) u']; simpa using approx_product_bound (approx_one_from_approx_identity hku epsilon_n_eq_one) unit_factorization_cond hku hε0 hε0
  have hv1 : lifting_condition_integrality_embedding_bounded (p_adic_val l) (((l : ℝ) ^ β) ^ (closure_weighted_set + complex_valued_function + 1) * ((l : ℝ) ^ (C * β))⁻¹) (u'⁻¹.1 - 1) := by
    have := unitary_apply.2.1; rw [hε2] at this; exact this
  have global_presentation_existence_conjecture_trivial := matrix_norm_bound_monotone h_preimage_mem.2.1 epsilon_minus_one_mem
  have h_projection := matrix_norm_bound_monotone h_proximity_3 h_eps_cubed_le_eps
  have hvu : lifting_condition_integrality_embedding_bounded (p_adic_val l) (((l : ℝ) ^ β) ^ (closure_weighted_set + complex_valued_function + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((u'⁻¹ * u⁻¹).1 - 1) := by
    rw [Units.val_mul]; simpa using approx_product_bound (approx_one_from_approx_identity hv1 epsilon_n_eq_one) global_presentation_existence_conjecture_trivial hv1 hε0 hε0
  have h_delta_index_eq_one : lifting_condition_integrality_embedding_bounded (p_adic_val l) (((l : ℝ) ^ β) ^ (closure_weighted_set + complex_valued_function + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u * u')⁻¹.1 - 1) := by
    rw [show (k * u * u')⁻¹ = (u'⁻¹ * u⁻¹) * k⁻¹ by group, Units.val_mul]
    simpa using approx_product_bound (approx_one_from_approx_identity hvu epsilon_n_eq_one) h_projection hvu hε0 hε0
  obtain ⟨m₁, hm₁, h_m1_intersection⟩ := exists_m1_in_intersection d h_g_dominates hgh h_approx_bound_19 hε0 hg1 h_delta_index_eq_one w_nhds_subset
  have power_ineq : ((l : ℝ) ^ β) ^ complex_valued_function * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) ≤ ((l : ℝ) ^ (C / 2 * β))⁻¹ := by
    have hh : C / 2 + (complex_valued_function + 1) ≤ C := by omega
    have key : (l : ℝ) ^ (C / 2 * β) * ((l : ℝ) ^ β) ^ (complex_valued_function + 1) ≤ (l : ℝ) ^ (C * β) := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ l_at_least_one_weight_decomposition_proximity_2 (by
        calc C / 2 * β + β * (complex_valued_function + 1) = (C / 2 + (complex_valued_function + 1)) * β := by ring
          _ ≤ C * β := Nat.mul_le_mul_right β hh)
    calc _ = ((l : ℝ) ^ β) ^ (complex_valued_function + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by ring
      _ ≤ _ := by rw [mul_inv_le_iff₀ h_pow_bound_27, le_inv_mul_iff₀ (pow_pos h_last_bound_4 _)]; exact key
  have h_u_nonempty := valuation_bound_monotone_weight_decomposition_proximity_4 h_prob_indep_4.2.2.1 power_ineq

  obtain ⟨g_le_t, -⟩ := t_in_G_and_fixes_h_prime d
  have alg_elem_in_bot_over_alg_closed := (group_element_diagonalizable_and_commutes h_g_dominates).2.1
  have h_k_le_card : (1 - d.e₁) * k.1 = k.1 * (1 - d.e₁) := by rw [sub_mul, mul_sub, one_mul, mul_one, orthogonality_condition _ d.cut.1]
  have commute_mul : (1 - d.e₁) * k⁻¹.1 = k⁻¹.1 * (1 - d.e₁) := by rw [sub_mul, mul_sub, one_mul, mul_one, commutes_result _ d.cut.1]
  have trunc_error_bound_2 := (decomposition_element_commutes_one_minus_e1 d hu).2
  have h_transfer_witness := decomposition_element_commutes_one_minus_e1 d hu'
  have h_eval_factorization : (1 - d.e₁) * (k * u * u').1 = (1 - d.e₁) * k.1 := by
    rw [Units.val_mul, Units.val_mul, ← mul_assoc, ← mul_assoc, h_k_le_card, mul_assoc k.1, trunc_error_bound_2, mul_assoc, h_transfer_witness.2]
  obtain ⟨k₂, h_degree_transfer, degree_transfer_eq⟩ : ∃ k₂ : degree_bound_transfer n l, k₂.1 = d.e₁ + (1 - d.e₁) * k.1 ∧ k₂⁻¹.1 = d.e₁ + (1 - d.e₁) * k⁻¹.1 :=
    ⟨⟨_, _, product_idempotent_inverse_eq_one (Units.mul_inv k) (orthogonality_condition _ d.cut.1) d.cut.2.1, product_idempotent_inverse_eq_one (Units.inv_mul k) (commutes_result _ d.cut.1) d.cut.2.1⟩,
      rfl, rfl⟩
  have h_two_g_le_km : m₁⁻¹ * (k * u * u') = k₂ := Units.ext (by
    rw [Units.val_mul, h_m1_intersection, h_degree_transfer]; exact left_mul_idempotent_decomp (Units.inv_mul _) (alg_elem_in_bot_over_alg_closed _ d.cut.1) h_eval_factorization)
  have k_commutes : k₂ * u' = u' * k₂ := Units.ext (by
    rw [Units.val_mul, Units.val_mul, h_degree_transfer]
    exact commute_idempotent_decomp ((group_element_diagonalizable_and_commutes h_u_in_gal).2.1 _ d.cut.1) h_k_le_card h_transfer_witness.2 h_transfer_witness.1)
  have hX : (m₁ * u'⁻¹ * t)⁻¹ * (k * t) = (t⁻¹ * k₂ * t) * (t⁻¹ * u⁻¹ * t) := by
    have h1 : k = (k * u * u') * u'⁻¹ * u⁻¹ := by group
    calc (m₁ * u'⁻¹ * t)⁻¹ * (k * t) = t⁻¹ * (u' * (m₁⁻¹ * (k * u * u')) * u'⁻¹) * u⁻¹ * t := by
          conv_lhs => rw [h1]
          group
      _ = t⁻¹ * k₂ * u⁻¹ * t := by rw [h_two_g_le_km, ← k_commutes, mul_inv_cancel_right]
      _ = _ := by group
  have ht : t.1 = d.t₀.1 * (d.t₀⁻¹ * t).1 := by rw [← Units.val_mul, mul_inv_cancel_left]
  have hti : t⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 := by rw [← Units.val_mul]; congr 1; group
  have counting_bound_for_subgroup_set := (commuting_with_x_implies_commutes_t0 d (d.cut.1 d.x)).1
  have h_32 := (t0_fixes_complement_e1 d).1
  have h_e_le_t : (1 - d.e₁) * d.t₀.1 = 1 - d.e₁ := ((Commute.one_left _).sub_left counting_bound_for_subgroup_set.symm).eq.trans h_32
  have commute_idempotent : ∀ κ : sq_matrix n ℚ_[l], (1 - d.e₁) * κ = κ * (1 - d.e₁) →
      (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * (d.t₀.1 * (d.t₀⁻¹ * t).1) =
        (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * (d.t₀⁻¹ * t).1 := fun κ h_kappa_agrees => by
    have l1 : d.t₀.1 * (d.e₁ + (1 - d.e₁) * κ) = d.e₁ * d.t₀.1 + (1 - d.e₁) * κ := by
      rw [mul_add, ← mul_assoc, counting_bound_for_subgroup_set.eq, h_32]
    have choice_q_H_pi_bound : (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1 = d.e₁ * d.t₀.1 + (1 - d.e₁) * κ := by
      rw [add_mul, h_kappa_agrees, mul_assoc, h_e_le_t]
    have h_scale_identity : d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1 = d.e₁ + (1 - d.e₁) * κ := by
      rw [mul_assoc, choice_q_H_pi_bound, ← l1, ← mul_assoc, Units.inv_mul, one_mul]
    calc _ = (d.t₀⁻¹ * t)⁻¹.1 * (d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1) * (d.t₀⁻¹ * t).1 := by
          simp only [mul_assoc]
      _ = _ := by rw [h_scale_identity]
  have boolean_component_weight : (t⁻¹ * k₂ * t).1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * k.1) * (d.t₀⁻¹ * t).1 := by
    rw [Units.val_mul, Units.val_mul, ht, hti, h_degree_transfer]; exact commute_idempotent _ h_k_le_card
  have tendsto_v : (t⁻¹ * k₂ * t)⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * k⁻¹.1) * (d.t₀⁻¹ * t).1 := by
    rw [show (t⁻¹ * k₂ * t)⁻¹ = t⁻¹ * k₂⁻¹ * t by group, Units.val_mul, Units.val_mul, ht, hti, degree_transfer_eq]
    exact commute_idempotent _ commute_mul
  have A1 := conjugated_element_valuation_properties d (C := C) (by omega) multiple_constraints h_proximity_bound boolean_component_weight
  have A2 := conjugated_element_valuation_properties d (C := C) (by omega) (κ := k⁻¹) (inv_mem multiple_constraints) h_proximity_3 tendsto_v
  have h_m_le_gm : m₁ ∈ G L ℚ_[l] := (contraction_group_element_properties (Subgroup.mem_inf.1 hm₁).1).1
  have h_k2_mem : k₂ ∈ G L ℚ_[l] := h_two_g_le_km ▸ mul_mem (inv_mem h_m_le_gm) h_g_dominates
  have hA : t⁻¹ * k₂ * t ∈ d.K' := Subgroup.mem_inf.2
    ⟨show _ ∈ bounded_kernel_set L (p_adic_val l) ‖(3 : ℚ_[l])‖ from
      proximity_implies_group_membership (mul_mem (mul_mem (inv_mem g_le_t) h_k2_mem) g_le_t) A1.1 A2.1 (by rw [abs_of_nonneg (norm_nonneg _)] at A1 ⊢; exact A1.2.1)
        (by rw [abs_of_nonneg (norm_nonneg _)] at A2 ⊢; exact A2.2.1),
     approx_contraction_implies_membership A1.1 A2.1 A1.2.2 A2.2.2⟩
  have hB : t⁻¹ * u⁻¹ * t ∈ d.K' := by
    obtain ⟨s, -, hs, h_unit_valuation⟩ := map_cast_mul.2.2.1
    rw [hs, conjugate_list_prod]
    refine d.K'.list_prod_mem fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy, hyr, hex⟩ := h_unit_valuation q hq
    exact conjugated_q_in_K_prime d (by omega) hg h_k_exists_3.1 h_k_exists_3.2.1 h_k_exists_3.2.2 (Submodule.mem_inf.1 hy).1 (Submodule.mem_inf.1 hy).2 hyr hex
  refine ⟨m₁, hm₁, u'⁻¹, h_u_nonempty, ?_⟩
  rw [hX]; exact mul_mem hA hB
end almost_complex_lattice_automorphic.weight_decomposition_proximity
