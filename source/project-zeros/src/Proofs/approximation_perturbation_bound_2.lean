module

public import Proofs.diophantine_approximation_stability
public import Proofs.empty_module_18
public import Proofs.sieve_transcendence_existence
public import Proofs.frobenius_embedding_identities
public import Proofs.bounded_shift_congruence
public import Proofs.diophantine_approximation_data
public import Proofs.galois_field_decomposition
public import Proofs.twisted_prime_embedding
public import Proofs.lattice_approximation_bounds
public import Proofs.eigenvalue_count_regulator_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.sieve_major_arc_estimate
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem Z_satisfies_relation (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → quotient_valid_sections L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, product_finite_type → vec_mod_q E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.bounded_increment_path m r₁ F → E.bounded_increment_path m r₂ F' → E.distinct_indexed_pairs (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.good_norm_condition m (r₁ + r₂) Q →
      E.good_norm_condition m (r₁ + r₂) (Q * E.Υ ^ 2) → E.good_norm_condition m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, is_admissible_packing E.w E.sc m (q z)) → E.family_independence X → j₁ < E.alg_closure_zmod_p_unitary_approximation_setup → j₂ < E.alg_closure_zmod_p_unitary_approximation_setup →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∀ v : 𝓞 L, E.p.1.ι (τ • v) = 0 → E.p.1.ι (τ' • v) = 1 → NumberField.house (v : L) ≤ E.sc.T ^ 62 →
      dist (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q (Function.update X x (E.w.elementary_row_map 1 (X x) fun o => v * E.w.twisted_module_map 1 (X y) o))))
          (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q X)) ≤ (E.Z ^ k)⁻¹ ∧
      dist (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F' (t z).2)) q (Function.update X x (E.w.elementary_row_map 1 (X x) fun o => v * E.w.twisted_module_map 1 (X y) o))))
          (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F' (t z).2)) q (Function.update X x (E.w.elementary_row_map 1 (X x) fun o => (1 : 𝓞 L) * E.w.twisted_module_map 1 (X y) o)))) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨nat_matrix_to_real, hR⟩ := main_existence_of_diophantine_data hH κ
  obtain ⟨mod_Mprime_lift, hC⟩ := same_kernel_finite_set_existence (L := L)
  refine ⟨nat_matrix_to_real + mod_Mprime_lift + (k + 1) + 1, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 witt_map_eq hmn hr hF hF' h_mem_4 hxy htx h_bound_104 hle hQ hS1
    hS2 alg_dep_matroid_closure q_pair hqz h_sieve_bound_4 left_kernel_of_one_minus_eps hj₁ hj₂ hFi h_scaled_product_cont existence_of_differentiable_determinant_function v cons_le_sum_pairs hv1 h_tensor_table_evaluate
  have intro_hypothesis : ∀ c' : ℕ, c' ≤ nat_matrix_to_real + mod_Mprime_lift + (k + 1) + 1 → E.valid_encoding_structure_conditional_midpoint_protocol c' := fun _ h => hE.mono h
  have z_lower_bound_2 : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  obtain ⟨C, _, _, c₀, v₁, ul, unit_in_jacobson_radical_criterion, h_unit_slope_minus_one, card_eq_n, twisted_period_cond, hinj, -, hneg, -, h_coeff_bound_2⟩ :=
    hC E (intro_hypothesis mod_Mprime_lift (by omega)) τ τ rfl
  obtain ⟨C', _, _, c_prime, v₁', h_constant_bound, obtain_witness_2, conjugation_property, h_obtain_mid2, sum_f_eq_zero, coeff_zero_injective, -, h_not_ge, -, h_last_component_27⟩ :=
    hC E (intro_hypothesis mod_Mprime_lift (by omega)) τ' τ' rfl
  have hi : i + 1 ≤ r₁ := by have h := (hle x).1; rw [htx] at h; exact h
  have hj : j + 1 ≤ r₂ := by have h := (hle x).2; rw [htx] at h; exact h
  have hbF : ∀ n, n ≤ r₁ → ∀ σ j', F n σ j' ≤ m := fun n hn σ j' => hF.2.2 n hn σ j'
  have h_root_erase : ∀ n, n ≤ r₂ → ∀ σ j', F' n σ j' ≤ m := fun n hn σ j' => hF'.2.2 n hn σ j'
  have h_good_regime : ∀ (f : quotient_valid_sections L) (z : ι), (∀ σ j', f σ j' ≤ m) → E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word f) (q z) :=
    fun f z hf => E.bounded_multiplicity_implies_counting f hf hm1 hmn witt_map_eq (h_sieve_bound_4 z)
  have aux_height_data_4 : E.good_norm_condition m 0 Q := by
    obtain ⟨h1, h2, h3⟩ := hS1
    refine ⟨h1, le_trans ?_ h2, h3⟩
    have : 0 < E.P := E.p.1.P.prop.pos
    simp only [pow_zero, one_mul]
    exact Nat.le_mul_of_pos_left _ (pow_pos this _)
  obtain ⟨D, -, -, -, -, -, h_dual_deriv, -, -, -, obtain_last_component, hDF, -, -, -, h_extra_14, -⟩ :=
    hR E (intro_hypothesis nat_matrix_to_real (by omega)) m i F (fun z => E.mk_word (F (t z).1)) x y Q q X τ j₁ C c₀ ul {τ • v} hcard hm1 witt_map_eq hmn
      hxy hj₁ hFi (hbF (i + 1) hi) (by simp only [htx]) (by simp only [h_bound_104]) hQ q_pair hqz aux_height_data_4
      (fun z => h_good_regime _ z (hbF _ (hle z).1)) (by simp only [h_bound_104]; exact h_good_regime _ x (hbF i (by omega)))
      (by simp only [htx]; exact h_good_regime _ y (hbF (i + 1) hi)) left_kernel_of_one_minus_eps (by simp) unit_in_jacobson_radical_criterion card_eq_n twisted_period_cond hinj hneg h_coeff_bound_2
  obtain ⟨G, -, -, -, -, -, h_eval_zero_3, -, -, -, h_extra_property, h_option_equiv_eq, -, -, -, h_fifteenth_component, -⟩ :=
    hR E (intro_hypothesis nat_matrix_to_real (by omega)) m j F' (fun z => E.mk_word (F' (t z).2)) x y Q q X τ' j₂ C' c_prime h_constant_bound {τ' • v} hcard hm1
      witt_map_eq hmn hxy hj₂ h_scaled_product_cont (h_root_erase (j + 1) hj) (by simp only [htx]) (by simp only [h_bound_104]) hQ q_pair hqz aux_height_data_4
      (fun z => h_good_regime _ z (h_root_erase _ (hle z).2)) (by simp only [h_bound_104]; exact h_good_regime _ x (h_root_erase j (by omega)))
      (by simp only [htx]; exact h_good_regime _ y (h_root_erase (j + 1) hj)) left_kernel_of_one_minus_eps (by simp) obtain_witness_2 h_obtain_mid2 sum_f_eq_zero coeff_zero_injective h_not_ge h_last_component_27
  have nonvanishing_log_representation : ∀ u : 𝓞 L, NumberField.house (u : L) ≤ E.sc.T ^ 62 →
      Real.log (1 + NumberField.house (u : L)) ≤ (sieve_parameter_context.depth E.sc m).T ^ 2 := by
    intro u hu
    change Real.log (1 + NumberField.house (u : L)) ≤ E.sc.T ^ 2
    have h_sc_lower_bound : (100 : ℝ) ≤ E.sc.T := le_trans z_lower_bound_2 (le_trans (le_self_pow₀ (by linarith) (by omega))
      (intro_hypothesis (k + 1) (by omega)).2.1)
    have h0 : 0 ≤ NumberField.house (u : L) := NumberField.house_nonneg _
    have hpos : 0 < 1 + NumberField.house (u : L) := by linarith
    have h_lambda_shrink : (1 : ℝ) ≤ E.sc.T ^ 62 := one_le_pow₀ analytic_approx
    calc Real.log (1 + NumberField.house (u : L)) ≤ Real.log (E.sc.T ^ 63) := by
          apply Real.log_le_log hpos
          have : E.sc.T ^ 63 = E.sc.T * E.sc.T ^ 62 := by ring
          rw [this]; nlinarith
      _ = 63 * Real.log E.sc.T := by rw [Real.log_pow]; norm_num
      _ ≤ 63 * E.sc.T := by have := Real.log_le_sub_one_of_pos (by linarith : 0 < E.sc.T); linarith
      _ ≤ E.sc.T ^ 2 := by nlinarith
  have h_sum_bound_3 : 4 * E.sc.T ^ (-9 : ℤ) + 4 * E.sc.T ^ (-9 : ℤ) ≤ (E.Z ^ k)⁻¹ := by
    have h_set_eq_2 : E.Z ^ (k + 1) ≤ E.sc.T := (intro_hypothesis (k + 1) (by omega)).2.1
    have h_sub_ne_zero : E.sc.T ≤ E.sc.T ^ 9 := by simpa using pow_le_pow_right₀ analytic_approx (show 1 ≤ 9 by norm_num)
    have hpos : 0 < E.sc.T ^ 9 := by positivity
    have null_space_span_bound_bounded_integral_element : 0 < E.Z ^ k := pow_pos h_z_nonneg k
    rw [zpow_neg, zpow_ofNat, show 4 * (E.sc.T ^ 9)⁻¹ + 4 * (E.sc.T ^ 9)⁻¹ = 8 / E.sc.T ^ 9 by ring,
      div_le_iff₀ hpos, ← div_eq_inv_mul, le_div_iff₀ null_space_span_bound_bounded_integral_element]
    calc 8 * E.Z ^ k ≤ E.Z * E.Z ^ k := by nlinarith
      _ = E.Z ^ (k + 1) := by ring
      _ ≤ E.sc.T := h_set_eq_2
      _ ≤ E.sc.T ^ 9 := h_sub_ne_zero
  have d_def_2 : D.tolerance_epsilon = 4 * E.sc.T ^ (-9 : ℤ) := rfl
  have h_order_monotone : G.tolerance_epsilon = 4 * E.sc.T ^ (-9 : ℤ) := rfl
  have theta_ne_cn : ∀ v', D.theta_automorphic_forms.τ • v ≠ (D.cur.cN v' : 𝓞 L) := by
    intro v' h
    apply D.cur.cn_not_in_f v'
    rw [← h, hDF, h_dual_deriv]
    exact Finset.mem_singleton_self _
  obtain ⟨V₁, hV₁, combined_to_right_projection, hx₁⟩ := h_extra_14 v h_tensor_table_evaluate
  have h1 := lattice_approximation_and_height_bounds.lattice_search_data.distance_bound_via_v (D := D) v theta_ne_cn (nonvanishing_log_representation v h_tensor_table_evaluate) c₀
    (by rw [h_dual_deriv, obtain_last_component, unit_in_jacobson_radical_criterion, _root_.smul_zero, map_zero]; exact cons_le_sum_pairs) V₁ hV₁ combined_to_right_projection _ hx₁
  obtain ⟨V₂, hV₂, h_projection, hx₂⟩ := h_extra_14 (ul c₀) (h_coeff_bound_2 c₀)
  have h2 := lattice_approximation_and_height_bounds.lattice_search_data.distance_bound_via_v (D := D) (ul c₀) (by rw [← obtain_last_component]; exact D.off c₀)
    (nonvanishing_log_representation _ (h_coeff_bound_2 c₀)) c₀ (by rw [obtain_last_component]) V₂ hV₂ h_projection _ hx₂
  rw [unit_in_jacobson_radical_criterion, (show (E.w.elementary_row_map 1 (X x) fun o => (0 : 𝓞 L) * E.w.twisted_module_map 1 (X y) o) = X x by
    funext o j; simp [add_basis_repr_to_zmod, basis_repr_to_zmod]), Function.update_eq_self] at h2
  have h_theta_neq : ∀ v', G.theta_automorphic_forms.τ • v ≠ (G.cur.cN v' : 𝓞 L) := by
    intro v' h
    apply G.cur.cn_not_in_f v'
    rw [← h, h_option_equiv_eq, h_eval_zero_3]
    exact Finset.mem_singleton_self _
  obtain ⟨V₃, hV₃, hx_bound, hx₃⟩ := h_fifteenth_component v h_tensor_table_evaluate
  have h3 := lattice_approximation_and_height_bounds.lattice_search_data.distance_bound_via_v (D := G) v h_theta_neq (nonvanishing_log_representation v h_tensor_table_evaluate) v₁'
    (by rw [h_eval_zero_3, h_extra_property, conjugation_property, MulSemiringAction.smul_one, map_one]; exact hv1) V₃ hV₃ hx_bound _ hx₃
  obtain ⟨V₄, h_subspace, v4_property, integral_point_val⟩ := h_fifteenth_component (h_constant_bound v₁') (h_last_component_27 v₁')
  have h4 := lattice_approximation_and_height_bounds.lattice_search_data.distance_bound_via_v (D := G) (h_constant_bound v₁') (by rw [← h_extra_property]; exact G.off v₁')
    (nonvanishing_log_representation _ (h_last_component_27 v₁')) v₁' (by rw [h_extra_property]) V₄ h_subspace v4_property _ integral_point_val
  rw [conjugation_property] at h4
  refine ⟨?_, ?_⟩
  · calc _ ≤ _ := dist_triangle _ (D.def_height_bounds_and_constructions_2.support_pair (D.def_height_bounds_and_constructions_3 c₀)) _
      _ ≤ D.tolerance_epsilon + D.tolerance_epsilon := add_le_add (by rw [dist_comm]; exact h1) h2
      _ ≤ (E.Z ^ k)⁻¹ := by rw [d_def_2]; exact h_sum_bound_3
  · calc _ ≤ _ := dist_triangle _ (G.def_height_bounds_and_constructions_2.support_pair (G.def_height_bounds_and_constructions_3 v₁')) _
      _ ≤ G.tolerance_epsilon + G.tolerance_epsilon := add_le_add (by rw [dist_comm]; exact h3) h4
      _ ≤ (E.Z ^ k)⁻¹ := by rw [h_order_monotone]; exact h_sum_bound_3

end spectral_character_approximation.main_structure_spectral_character_approximation.sieve_major_arc_estimate

end
