module
public import Proofs.germ_approximation_existence
import Proofs.size_tower_growth_bounds
import Proofs.wronskian_valuation_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open Matrix bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.height_bound_roth_theorem.valuation_wronskian_and_bounds
open Fintype (card)

theorem germ_archimedean_from_axioms_height_bound_roth_theorem_2 : germ_archimedean_from_axioms_height_bound_roth_theorem_3 := by
  intro orbit_separation effective_transfer_property_holds field_ext_intro h_jacobian_comp h_dual_derivations hIB h_meromorphic_entries F _ _ 𝒢 a a' X L r N ι γ β _ _ _ ξ y I v u τ h_set_eq_singleton f hτ
    hfU hfind h_t_mem_invariant w C A B
  classical
  obtain ⟨hb2, hsa, h_val_compat_3, h_mem_closed_ball, hbasis, -, -, -, -, det_ratio_eq, -, -⟩ := h_set_eq_singleton
  have h_g_le_a : 𝒢.s ≤ a' := h_val_compat_3.1
  have h_le_3 : a' ≤ L := h_val_compat_3.2.1
  have hX : 2 ≤ X := h_val_compat_3.2.2.1
  have hX1 : 1 ≤ X := by omega
  have h_a_ne_zero : 0 < a' := a_prime_at_least_one hb2
  have h_exponent_le_aprime : tower_exponent_bound_height_bound_roth_theorem r a ≤ a' := bound_le_a_prime hb2
  have term_qcovee : a ≤ tower_exponent_bound_height_bound_roth_theorem r a := bound_at_least_a r a
  have hcard := hbasis.2
  simp only [Fintype.card_fin] at hcard
  have h_range_eq : r ≤ a' := by omega
  have h_card_le_3 : card β ≤ a' := by omega
  have h_card_le_7 : card ι ≤ a' := by have := h_mem_closed_ball.1; omega
  have h_boolean_weight : 𝒢.independent_pair_structure X L v :=
    ⟨hbasis.1.1.comp Sum.inl Sum.inl_injective, fun b i => hbasis.1.2 (Sum.inl b) i⟩
  have huF : 𝒢.independent_pair_structure X L u :=
    ⟨hbasis.1.1.comp Sum.inr Sum.inr_injective, fun b i => hbasis.1.2 (Sum.inr b) i⟩
  have h_sum_log_bound_2 := sum_bound_le_six_step a' L r h_range_eq
  obtain ⟨c1, hc1⟩ : ∃ c, c = threshold_power a' 1 := ⟨_, rfl⟩
  obtain ⟨c2, norm_inv_two_complex_le_one⟩ : ∃ c, c = threshold_power a' 2 := ⟨_, rfl⟩
  obtain ⟨matrix_divisibility_implies_subspace_preservation, hc3⟩ : ∃ c, c = threshold_power a' 3 := ⟨_, rfl⟩
  obtain ⟨four_element_fin_vector, h_c_sq_bound⟩ : ∃ c, c = threshold_power a' 4 := ⟨_, rfl⟩
  obtain ⟨main_result_104, h_c6_eq⟩ : ∃ c, c = threshold_power a' 6 := ⟨_, rfl⟩
  obtain ⟨good_pair_condition_algebraic_independence_heights_3, hR1⟩ : ∃ R, R = (r + 1) * threshold_power a' 1 := ⟨_, rfl⟩
  have valuation_compat_state_2 : (r + 6) * threshold_power a' 1 = good_pair_condition_algebraic_independence_heights_3 + 5 * c1 := by rw [hR1, hc1]; ring
  rw [valuation_compat_state_2] at h_sum_log_bound_2
  have h21 : c1 ≤ c2 := by rw [hc1, norm_inv_two_complex_le_one]; exact function_monotone_in_k a' (by norm_num)
  have h32 : c2 ≤ matrix_divisibility_implies_subspace_preservation := by rw [norm_inv_two_complex_le_one, hc3]; exact function_monotone_in_k a' (by norm_num)
  have h_t_pow : matrix_divisibility_implies_subspace_preservation ≤ four_element_fin_vector := by rw [hc3, h_c_sq_bound]; exact function_monotone_in_k a' (by norm_num)
  have h_c1_ge_one : 1 ≤ c1 := by rw [hc1]; exact binomial_coefficient_positivity a' 1
  rw [← hc1, ← norm_inv_two_complex_le_one, ← hc3, ← h_c_sq_bound, ← h_c6_eq] at h_sum_log_bound_2
  obtain ⟨h_zero_smul, l_pos⟩ : ∃ L', L' = L + c1 + matrix_divisibility_implies_subspace_preservation := ⟨_, rfl⟩
  obtain ⟨L1, complexification_tensor_lift_2⟩ : ∃ L', L' = h_zero_smul + c2 := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L', L' = L1 + c1 := ⟨_, rfl⟩
  obtain ⟨pade_approximation_main, pade_approx_main⟩ : ∃ L', L' = L2 + c1 := ⟨_, rfl⟩
  obtain ⟨commutes_with_ad, h_l_bound_5⟩ : ∃ L', L' = L + c1 + matrix_divisibility_implies_subspace_preservation + c2 + (good_pair_condition_algebraic_independence_heights_3 + 5 * c1) := ⟨_, rfl⟩
  have h_has_fderiv_3 : ∀ L' k, L ≤ L' → L' + threshold_power a' k ≤ L + main_result_104 → 𝒢.valuation_compatibility_state_machine_expansion a' X L' k := fun L' k h1 h2 =>
    ⟨h_g_le_a, h_le_3.trans h1, hX, fun H hH hs => h_val_compat_3.2.2.2 H hH
      (monotone_in_Y_bound hX1 le_rfl (size_monotone_inductive_step_arithmetic (h_c6_eq ▸ h2)) hs)⟩
  have h_approx_monotone : ∀ {L' L'' : ℕ} {g : 𝒢.K}, L' ≤ L'' → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L' g → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L'' g :=
    fun h hg => 𝒢.germ_monotone_in_L hX1 le_rfl h hg
  have hD : ∀ (L' : ℕ) (d : Derivation ℚ 𝒢.K 𝒢.K) (g : 𝒢.K), L ≤ L' → L' + c2 ≤ L + main_result_104 →
      𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L' g → (∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L' (d (𝒢.T i))) → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L' + c2) (d g) :=
    fun L' d g h1 h2 hg hd =>
      norm_inv_two_complex_le_one ▸ (field_ext_intro F 𝒢 a' X L').2.2.2.2.2.1 g d (h_has_fderiv_3 L' 2 h1 (norm_inv_two_complex_le_one ▸ h2)) hg hd
  have hInv : ∀ (L' : ℕ) (g : 𝒢.K), L ≤ L' → L' + 1 ≤ L + main_result_104 → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L' g →
      𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L' + 1) g⁻¹ :=
    fun L' g h1 h2 hg => ((field_ext_intro F 𝒢 a' X L').2.2.2.2.1 g (h_has_fderiv_3 L' 0 h1 (by simpa [threshold_power] using h2))
      hg).2
  have hMul : ∀ (L' : ℕ) {g g' : 𝒢.K}, a' ≤ L' → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L' g → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L' g' →
      𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L' + c1) (g * g') :=
    fun L' _ _ h hg hg' => hc1 ▸ size_bound_mul 𝒢 (field_ext_intro F 𝒢 a' X L').2.2.2.1 h_g_le_a h_a_ne_zero h hX hg hg'
  have hSub : ∀ (L' : ℕ) {g g' : 𝒢.K}, a' ≤ L' → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L' g → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L' g' →
      𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L' + c1) (g - g') :=
    fun L' _ _ h hg hg' => hc1 ▸ size_bound_sub 𝒢 (field_ext_intro F 𝒢 a' X L').2.2.2.1 h_g_le_a h_a_ne_zero h hX hg hg'
  have hfA : ∀ m, f m ∈ 𝒢.z.A ∧ 𝒢.z.val (f m) ≠ 0 := fun m => ⟨(hfU.2 m).1.1, (hfU.2 m).2⟩
  have h_in_or_inv : ∀ l, ξ l ∈ 𝒢.z.A ∧ 𝒢.z.val (ξ l) ≠ 0 := fun l => ⟨(h_mem_closed_ball.2 l).1.1, (h_mem_closed_ball.2 l).2⟩
  have xi_ne_zero : ∀ l, ξ l ≠ 0 := fun l h => (h_in_or_inv l).2 (by rw [h]; exact val_zero_eq_zero_cost_monotonicity_and_valuation_properties _)
  have hfR : ∀ m, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X h_zero_smul (f m) := fun m => h_approx_monotone (by omega) ((hfU.2 m).1)
  have h_xi_in_r : ∀ l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X h_zero_smul (ξ l) := fun l => h_approx_monotone (by omega) (h_mem_closed_ball.2 l).1
  have h_valuation_subring_3 : ∀ b m, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L1 (u b (f m)) := fun b m =>
    complexification_tensor_lift_2 ▸ hD h_zero_smul _ _ (by omega) (by omega) (hfR m) fun i => h_approx_monotone (by omega) (huF.2 b i)
  have h_valuation_cond_3 : ∀ i l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L1 (v i (ξ l)) := fun i l =>
    complexification_tensor_lift_2 ▸ hD h_zero_smul _ _ (by omega) (by omega) (h_xi_in_r l) fun k => h_approx_monotone (by omega) (h_boolean_weight.2 i k)
  obtain ⟨If, hIf, h_transfer_4⟩ := effective_transfer_property_holds F (Fin N) β w (𝒢.z.val ∘ f) (𝒢.row_at_label u f) (fun m => (hfA m).2)
    hfind
  have lin_indep_from_wronskian := linear_independence_from_wronskian 𝒢 h_jacobian_comp (h_has_fderiv_3 L1 2 (by omega) (by rw [← norm_inv_two_complex_le_one]; omega))
    h_card_le_7 v ξ I h_valuation_cond_3 det_ratio_eq
  obtain ⟨index_map_3, transfer_holds, h_transfer_property⟩ := effective_transfer_property_holds F ι (Fin r) w (𝒢.z.val ∘ ξ) (𝒢.row_at_label v ξ) (fun l => (h_in_or_inv l).2)
    lin_indep_from_wronskian
  have differentiability_of_specific_matrix_map := wronskian_nonzero_valuation_wronskian_and_bounds 𝒢 u f If hfA (fun b m => (h_valuation_subring_3 b m).1) hIf
  have wronskian_nonzero_2 := wronskian_nonzero_valuation_wronskian_and_bounds 𝒢 v ξ index_map_3 h_in_or_inv (fun i l => (h_valuation_cond_3 i l).1) transfer_holds
  obtain ⟨theta_operator_algebra, surj_witness⟩ := h_dual_derivations F 𝒢 a' X (L + threshold_power a' 1) β (f ∘ If) u
    (h_has_fderiv_3 _ 3 (by omega) (by rw [← hc1, ← hc3]; omega)) ⟨h_card_le_3, fun b => hfU.2 (If b)⟩
    (𝒢.germ_deriv_approx_monotone hX1 le_rfl (by omega) huF) differentiability_of_specific_matrix_map
  obtain ⟨obtain_first, h_destruct_5, -, h_fourth_component_13, -, -⟩ := surj_witness
  obtain ⟨generator_map_coefficient_valuation_bounds, h_matrix_identity⟩ := h_dual_derivations F 𝒢 a' X L (Fin r) (ξ ∘ index_map_3) v (h_has_fderiv_3 L 3 le_rfl (by rw [← hc3]; omega))
    ⟨by simpa using h_range_eq, fun k => h_mem_closed_ball.2 (index_map_3 k)⟩ h_boolean_weight wronskian_nonzero_2
  obtain ⟨h_witness_2_3, h_obtain_component, -, h_fourth_component_2, h_obtain_elem, -⟩ := h_matrix_identity
  rw [← hc1, ← hc3] at obtain_first h_fourth_component_13
  rw [← hc3] at h_witness_2_3 h_fourth_component_2
  set valuation_function_type := scaled_submatrix (𝒢.z.val ∘ f) (𝒢.row_at_label u f) If with h_mul_vec_zero
  set inductive_step_bounded_approximation_arrays := scaled_submatrix (𝒢.z.val ∘ ξ) (𝒢.row_at_label v ξ) index_map_3 with h_eval_property
  have h_theta_map_eq : theta_operator_algebra.map 𝒢.z.val = valuation_function_type⁻¹ := h_destruct_5
  have h_map_eq_5 : generator_map_coefficient_valuation_bounds.map 𝒢.z.val = inductive_step_bounded_approximation_arrays⁻¹ := h_obtain_component
  set u' : β → Derivation ℚ 𝒢.K 𝒢.K := fun b => ∑ b', theta_operator_algebra b b' • u b' with hu'
  set transpose_J_identity : Fin r → Derivation ℚ 𝒢.K 𝒢.K := fun k => ∑ i, generator_map_coefficient_valuation_bounds k i • v i with h_vec_mul_zero
  set W : Fin r → ι → 𝒢.K := fun k l => transpose_J_identity k (ξ l) / ξ l with h_span_2
  set h : β → ι → 𝒢.K := fun b l =>
    u' b (ξ l) / ξ l - ∑ k, u' b (ξ (index_map_3 k)) / ξ (index_map_3 k) * W k l with h_sum_eq_9
  have hW : ∀ i l, v i (ξ l) / ξ l = ∑ k, v i (ξ (index_map_3 k)) / ξ (index_map_3 k) * W k l :=
    fun i l => derivation_matrix_decomposition_valuation_wronskian_and_bounds v generator_map_coefficient_valuation_bounds ξ index_map_3 xi_ne_zero h_obtain_elem i l
  have h_val_cond : ∀ b m, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L1 (u' b (f m)) := fun b m =>
    complexification_tensor_lift_2 ▸ hD h_zero_smul _ _ (by omega) (by omega) (hfR m) fun i => l_pos ▸ h_fourth_component_13.2 b i
  have h_valuation_conditions_5 : ∀ b l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L1 (u' b (ξ l)) := fun b l =>
    complexification_tensor_lift_2 ▸ hD h_zero_smul _ _ (by omega) (by omega) (h_xi_in_r l) fun i => l_pos ▸ h_fourth_component_13.2 b i
  have valuation_subring_closure_valuation_geometric_conditions : ∀ k l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L1 (transpose_J_identity k (ξ l)) := fun k l =>
    complexification_tensor_lift_2 ▸ hD h_zero_smul _ _ (by omega) (by omega) (h_xi_in_r l) fun i => h_approx_monotone (by omega) (h_fourth_component_2.2 k i)
  have hfI : ∀ m, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L1 (f m)⁻¹ := fun m =>
    h_approx_monotone (by omega) (hInv h_zero_smul _ (by omega) (by omega) (hfR m))
  have h_valuation_cond_2 : ∀ l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L1 (ξ l)⁻¹ := fun l =>
    h_approx_monotone (by omega) (hInv h_zero_smul _ (by omega) (by omega) (h_xi_in_r l))
  have h_g_le_n_2 : ∀ b m, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L2 (u' b (f m) / f m) := fun b m => by
    rw [div_eq_mul_inv, hL2]; exact hMul L1 (by omega) (h_val_cond b m) (hfI m)
  have q_ne_zero_x : ∀ b l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L2 (u' b (ξ l) / ξ l) := fun b l => by
    rw [div_eq_mul_inv, hL2]; exact hMul L1 (by omega) (h_valuation_conditions_5 b l) (h_valuation_cond_2 l)
  have noetherian_implies_local_constancy : ∀ k l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L2 (W k l) := fun k l => by
    simp only [h_span_2]; rw [div_eq_mul_inv, hL2]; exact hMul L1 (by omega) (valuation_subring_closure_valuation_geometric_conditions k l) (h_valuation_cond_2 l)
  have h_valuation_subring : ∀ b l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X commutes_with_ad (h b l) := fun b l => by
    have h1 : ∀ k, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X pade_approximation_main (u' b (ξ (index_map_3 k)) / ξ (index_map_3 k) * W k l) := fun k => by
      rw [pade_approx_main]; exact hMul L2 (by omega) (q_ne_zero_x b (index_map_3 k)) (noetherian_implies_local_constancy k l)
    have h2 := germ_sum_extension 𝒢 (fun L' => (field_ext_intro F 𝒢 a' X L').2.2.2.1) h_g_le_a h_a_ne_zero hX
      (fun k => u' b (ξ (index_map_3 k)) / ξ (index_map_3 k) * W k l) Finset.univ pade_approximation_main (by omega)
      fun k _ => h1 k
    rw [Finset.card_univ, Fintype.card_fin, ← hR1] at h2
    have h3 := hSub (pade_approximation_main + good_pair_condition_algebraic_independence_heights_3) (by omega) (h_approx_monotone (by omega) (q_ne_zero_x b l)) h2
    exact h_approx_monotone (by omega) h3
  have h_u_in_g : ∀ b m, u b (f m) ∈ 𝒢.z.A := fun b m => (h_valuation_subring_3 b m).1
  have h_u_b_in_g : ∀ b l, u b (ξ l) ∈ 𝒢.z.A := fun b l =>
    (complexification_tensor_lift_2 ▸ hD h_zero_smul _ _ (by omega) (by omega) (h_xi_in_r l) fun i => h_approx_monotone (by omega) (huF.2 b i)).1
  have v_in_g_set : ∀ i l, v i (ξ l) ∈ 𝒢.z.A := fun i l => (h_valuation_cond_3 i l).1
  have hrf : 𝒢.row_at_label u' f = valuation_function_type⁻¹ * 𝒢.row_at_label u f := by
    rw [← h_theta_map_eq]; exact 𝒢.germ_matrix_deriv_wronskian theta_operator_algebra u f (fun b b' => (obtain_first b b').1) h_u_in_g
  have h_sum_equiv : 𝒢.row_at_label u' ξ = valuation_function_type⁻¹ * 𝒢.row_at_label u ξ := by
    rw [← h_theta_map_eq]; exact 𝒢.germ_matrix_deriv_wronskian theta_operator_algebra u ξ (fun b b' => (obtain_first b b').1) h_u_b_in_g
  have hrv : 𝒢.row_at_label transpose_J_identity ξ = inductive_step_bounded_approximation_arrays⁻¹ * 𝒢.row_at_label v ξ := by
    rw [← h_map_eq_5]; exact 𝒢.germ_matrix_deriv_wronskian generator_map_coefficient_valuation_bounds v ξ (fun k i => (h_witness_2_3 k i).1) v_in_g_set
  have coeff_eval_eq : ∀ b m, 𝒢.z.val (u' b (f m) / f m) = (valuation_function_type⁻¹ * 𝒢.row_at_label u f) b m / (𝒢.z.val ∘ f) m :=
    fun b m => by
      rw [(valuation_div_quotient 𝒢.z 𝒢.isLocal (h_val_cond b m).1 (hfA m).1 (hfA m).2).2, ← hrf]; rfl
  have hqv : ∀ b l, 𝒢.z.val (u' b (ξ l) / ξ l) = (valuation_function_type⁻¹ * 𝒢.row_at_label u ξ) b l / 𝒢.z.val (ξ l) :=
    fun b l => by
      rw [(valuation_div_quotient 𝒢.z 𝒢.isLocal (h_valuation_conditions_5 b l).1 (h_in_or_inv l).1 (h_in_or_inv l).2).2, ← h_sum_equiv]; rfl
  have aeval_sum_elim_eq_2 : ∀ k l, 𝒢.z.val (W k l) = (inductive_step_bounded_approximation_arrays⁻¹ * 𝒢.row_at_label v ξ) k l / (𝒢.z.val ∘ ξ) l := fun k l => by
    simp only [h_span_2]
    rw [(valuation_div_quotient 𝒢.z 𝒢.isLocal (valuation_subring_closure_valuation_geometric_conditions k l).1 (h_in_or_inv l).1 (h_in_or_inv l).2).2, ← hrv]; rfl
  have h_log_height_eq_2 : ∀ b l, 𝒢.z.val (h b l) = (valuation_function_type⁻¹ * 𝒢.row_at_label u ξ) b l / 𝒢.z.val (ξ l) -
      ∑ k, (valuation_function_type⁻¹ * 𝒢.row_at_label u ξ) b (index_map_3 k) / 𝒢.z.val (ξ (index_map_3 k)) *
        ((inductive_step_bounded_approximation_arrays⁻¹ * 𝒢.row_at_label v ξ) k l / 𝒢.z.val (ξ l)) := fun b l => by
    have hm : ∀ k, u' b (ξ (index_map_3 k)) / ξ (index_map_3 k) * W k l ∈ 𝒢.z.A := fun k =>
      𝒢.z.A.mul_mem (q_ne_zero_x b (index_map_3 k)).1 (noetherian_implies_local_constancy k l).1
    simp only [h_sum_eq_9]
    rw [val_map_sub 𝒢.z (q_ne_zero_x b l).1 (val_phi_finset_sum 𝒢.z _ _ fun k _ => hm k).1,
      (val_phi_finset_sum 𝒢.z _ _ fun k _ => hm k).2, hqv]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [valuation_val_mul 𝒢.z (q_ne_zero_x b (index_map_3 k)).1 (noetherian_implies_local_constancy k l).1, hqv, aeval_sum_elim_eq_2]
    rfl
  set C' : Fin r → F := -((fun k => ((Rat.cast ∘ C) ᵥ* 𝒢.row_at_label u ξ) (index_map_3 k) / 𝒢.z.val (ξ (index_map_3 k))) ᵥ*
    inductive_step_bounded_approximation_arrays⁻¹) with hC'
  have b_eq_sum_a_z_val : ∀ l, B C' l = ∑ b, A (If b) * 𝒢.z.val (h b l) := fun l => by
    have e := matrix_inverse_identity_valuation_wronskian_and_bounds (𝒢.z.val ∘ f) (𝒢.z.val ∘ ξ) (𝒢.row_at_label u f) (𝒢.row_at_label u ξ) (𝒢.row_at_label v ξ) If
      index_map_3 hIf (Rat.cast ∘ C) l
    simp only [Function.comp_apply] at e
    simp only [B, A, h_log_height_eq_2]
    rw [← h_eval_property] at e
    rw [← h_mul_vec_zero] at e
    exact e
  have hgb : ∀ b m, w (𝒢.z.val (u' b (f m) / f m)) ≤ 1 := fun b m => by rw [coeff_eval_eq]; exact h_transfer_4 b m
  have h_bound_108 : ∀ k l, w (𝒢.z.val (W k l)) ≤ 1 := fun k l => by rw [aeval_sum_elim_eq_2]; exact h_transfer_property k l
  have forall_valuation_subring : ∀ O : ValuationSubring (AlgebraicClosure 𝒢.K),
      (∀ q : ℚ, (q : AlgebraicClosure 𝒢.K) ∈ O) →
      ∀ j : ℕ, 0 < j → j ≤ tower_exponent_bound_height_bound_roth_theorem r a → O.valuation (j : AlgebraicClosure 𝒢.K) = 1 :=
    fun O hQ j hj _ => by
      have h1 : (j : AlgebraicClosure 𝒢.K) ∈ O := by simp
      have h2 : (j : AlgebraicClosure 𝒢.K)⁻¹ ∈ O := by simpa using hQ (j : ℚ)⁻¹
      have hj0 : (j : AlgebraicClosure 𝒢.K) ≠ 0 := by exact_mod_cast hj.ne'
      have h_coeff_eq_13 := (O.valuation_le_one_iff _).mpr h1
      have h2' := (O.valuation_le_one_iff _).mpr h2
      refine le_antisymm h_coeff_eq_13 (not_lt.mp fun hlt => ?_)
      have := mul_lt_one_of_lt_of_le hlt h2'
      rw [← map_mul, mul_inv_cancel₀ hj0, map_one] at this
      exact lt_irrefl _ this
  refine ⟨fun d hd hA => ⟨C', fun l => ?_⟩, fun q hq hnq hna hwq hA => ⟨C', fun l => ?_⟩⟩
  ·
    have hbound : ∀ b, w (𝒢.z.val (h b l)) ≤ (X : ℝ) ^ ((d + 1) * size (commutes_with_ad + threshold_power a' 4)) := by
      intro b
      set y' : Fin N ⊕ (Fin r × ι) → 𝒢.K :=
        Sum.elim (fun m => u' b (f m) / f m) (fun p => W p.1 p.2) with hy'
      have hint : IsIntegral (Algebra.adjoin ℚ (Set.range y')) (h b l) :=
        integral_via_valuation_subrings_2 y' (h b l) fun O hQ hO =>
          derivation_quotient_integral_closure 𝒢 h_t_mem_invariant xi_ne_zero orbit_separation (u' b) index_map_3 W hW O (forall_valuation_subring O hQ)
            (fun m => hO (Sum.inl m)) (fun k l' => hO (Sum.inr (k, l'))) l
      have hμ : card (Fin N ⊕ (Fin r × ι)) ≤ a' := by
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        exact linear_bound_under_constraints (by simpa using hfU.1) h_mem_closed_ball.1 (by omega) hb2
      refine hIB F 𝒢 a' X commutes_with_ad d _ y' (h b l) w h_g_le_a (by omega) hX hμ ?_ (h_valuation_subring b l) hint hd ?_
      · rintro (m | ⟨k, l'⟩)
        · exact h_approx_monotone (by omega) (h_g_le_n_2 b m)
        · exact h_approx_monotone (by omega) (noetherian_implies_local_constancy k l')
      · rintro (m | ⟨k, l'⟩)
        · exact hgb b m
        · exact h_bound_108 k l'
    have hS : card β * X ^ ((d + 1) * size (commutes_with_ad + threshold_power a' 4)) ≤
        (X ^ size (L + threshold_power a' 6)) ^ (d + 1) := by
      set S := size (commutes_with_ad + threshold_power a' 4)
      have h1 : card β ≤ X ^ S := n_le_X_pow_size hX (by rw [← h_c_sq_bound]; omega)
      have h2 : 2 * S ≤ size (L + threshold_power a' 6) :=
        (two_size_le_size_succ _).trans (size_monotone_inductive_step_arithmetic (by rw [← h_c_sq_bound, ← h_c6_eq]; omega))
      calc card β * X ^ ((d + 1) * S) ≤ X ^ S * X ^ ((d + 1) * S) := Nat.mul_le_mul_right _ h1
        _ = X ^ (S + (d + 1) * S) := (pow_add _ _ _).symm
        _ ≤ X ^ ((d + 1) * size (L + threshold_power a' 6)) := Nat.pow_le_pow_right (by omega) (by
          have e0 : S ≤ (d + 1) * S := Nat.le_mul_of_pos_left S (Nat.succ_pos d)
          have e1 : (d + 1) * (2 * S) = (d + 1) * S + (d + 1) * S := by ring
          have e2 : (d + 1) * (2 * S) ≤ (d + 1) * size (L + threshold_power a' 6) := Nat.mul_le_mul_left _ h2
          omega)
        _ = (X ^ size (L + threshold_power a' 6)) ^ (d + 1) := by rw [← pow_mul, mul_comm]
    rw [b_eq_sum_a_z_val]
    calc w (∑ b, A (If b) * 𝒢.z.val (h b l)) ≤ ∑ b, w (A (If b) * 𝒢.z.val (h b l)) :=
          AbsoluteValue.sum_le _ _ _
      _ ≤ ∑ _b : β, (X : ℝ) ^ ((d + 1) * size (commutes_with_ad + threshold_power a' 4)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [map_mul]
          exact (mul_le_of_le_one_left (w.nonneg _) (hA (If b))).trans (hbound b)
      _ = (card β : ℝ) * (X : ℝ) ^ ((d + 1) * size (commutes_with_ad + threshold_power a' 4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := by exact_mod_cast hS
  ·
    obtain ⟨O, 𝒲, -, hO⟩ := h_meromorphic_entries 𝒢.K F 𝒢.z (tower_exponent_bound_height_bound_roth_theorem r a) q 0 w 𝒢.isLocal hq (by omega) hna hwq
      (by simp)
    have h_val_iff_mem : ∀ g ∈ 𝒢.z.A, (w (𝒢.z.val g) ≤ 1 ↔ algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) g ∈ O) :=
      fun g hg => (hO g hg).1
    have norm_le_one_2 : ∀ b, w (𝒢.z.val (h b l)) ≤ 1 := fun b =>
      (h_val_iff_mem _ (h_valuation_subring b l).1).mpr (derivation_quotient_integral_closure 𝒢 h_t_mem_invariant xi_ne_zero orbit_separation (u' b) index_map_3 W hW O 𝒲.nat
        (fun m => (h_val_iff_mem _ (h_g_le_n_2 b m).1).mp (hgb b m)) (fun k l' => (h_val_iff_mem _ (noetherian_implies_local_constancy k l').1).mp (h_bound_108 k l'))
        l)
    rw [b_eq_sum_a_z_val]
    refine nonarchimedean_sum_le_one_valuation_wronskian_and_bounds w hna _ _ fun b _ => ?_
    rw [map_mul]
    exact (mul_le_mul (hA (If b)) (norm_le_one_2 b) (w.nonneg _) zero_le_one).trans (one_mul 1).le

end bounded_height_framework_2.V.height_bound_roth_theorem
