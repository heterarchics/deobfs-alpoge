module

public import Proofs.diophantine_approximation_stability
public import Proofs.empty_module_18
public import Proofs.sieve_transcendence_existence
public import Proofs.frobenius_embedding_identities
public import Proofs.bounded_shift_congruence
public import Proofs.diophantine_approximation_data
public import Proofs.galois_field_decomposition
public import Proofs.lattice_pairing_reduction
public import Proofs.reduction_distance_bounds
public import Proofs.index_restriction_decomposition
public import Proofs.bilinear_form_independence_2
public import Proofs.isometry_predicate_property

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.frobenius_main_inequality_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace valuation_additivity_approximating_element

theorem valuation_additivity_on_sum (E : main_structure_spectral_character_approximation L) {n n' : E.w.W.M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') {σ : Type} (s : Finset σ)
    (u : σ → E.w.W.M.F) (hu : ∀ i ∈ s, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (u i)) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (span_of_finset_pairwise s u) ∧ inner_product_form n (span_of_finset_pairwise s u) = ∑ i ∈ s, inner_product_form n (u i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  have hl : ∀ i ∈ s.toList, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact ⟨h.between_const 0, by simp⟩
  | cons a l ih =>
    obtain ⟨hk, hip⟩ := ih fun i hi => hl i (by simp [hi])
    have ha := hl a (by simp)
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact ⟨h.between_add_closed ha hk, by rw [h.weight_self_box_sum ha hk, hip]⟩

theorem height_bound_with_inverse_power (k : ℕ) (E : main_structure_spectral_character_approximation L) (hE : E.valid_encoding_structure_conditional_midpoint_protocol (k + 8)) {m q : ℕ} [NeZero q] {a : bounded_measurable_function L}
    (ha : E.parameter_size_constraints_complexity_degree_bounds m a q) {X : product_finite_type → vec_mod_q E.w.D q} (hX : uniform_random_variable X) :
    inner_product_form (E.ℛ.sieve_map_definition a q X) (kernel_quotient_path_construction E.w.W X) ≤ automorphism_family_weight m a + (E.Z ^ k)⁻¹ := by
  have hcR : k + 8 ≤ E.nat_matrix_to_real := hE.1
  have hT : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m a := ⟨ha.1, ha.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, ha.2.2.2.1⟩
  have h1 := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.bilinear_form_approximation_2 E.ℛ (by omega) (by omega) hT ha.2.2.2.2 hX
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_threshold_le_t : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) hE.2.1
  have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.beta_T_bounds.1.1.1
  have he0 := E.sc.chain_edge_lengths_positive
  have h3 : E.sc.e * E.sc.T ^ E.nat_matrix_to_real ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), one_div]; exact he
  have h2 : E.sc.T ^ (k + 2) ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ (by linarith) (by omega)
  have h4 : E.Z ^ k ≤ E.sc.T ^ k := pow_le_pow_left₀ (by linarith) hZT _
  have h5 : E.sc.e * E.sc.T ^ 2 * E.Z ^ k ≤ 1 :=
    calc E.sc.e * E.sc.T ^ 2 * E.Z ^ k ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T ^ k := by gcongr
      _ = E.sc.e * E.sc.T ^ (k + 2) := by ring
      _ ≤ E.sc.e * E.sc.T ^ E.nat_matrix_to_real := by gcongr
      _ ≤ 1 := h3
  have key : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]; exact h5
  have := (abs_le.1 h1).2
  linarith

theorem existence_of_approximating_element_valuation_additivity_approximating_element (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (q : ι → ℕ)
    [∀ z, NeZero (q z)] (X : ∀ z, product_finite_type → vec_mod_q E.w.D (q z)) (left_kernel_of_one_minus_eps : E.family_independence X) (x : ι) :
    ∃ n : E.w.W.M.F, field_galois_approximation.field_surj_onto E.w.tomasking_structure (kernel_quotient_path_construction E.w.W (X x)) ∧ field_galois_approximation.field_surj_onto E.w.tomasking_structure n ∧
      step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (kernel_quotient_path_construction E.w.W (X x)) n ∧ ∀ a : ι → bounded_measurable_function L, (∀ z, E.parameter_size_constraints_complexity_degree_bounds m (a z) (q z)) →
        step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction E.w.W (X x)) n (E.product_construction_diophantine_approximation_main_10 a q X) ∧
        inner_product_form (kernel_quotient_path_construction E.w.W (X x)) (E.product_construction_diophantine_approximation_main_10 a q X) = inner_product_form (kernel_quotient_path_construction E.w.W (X x)) (E.ℛ.sieve_map_definition (a x) (q x) (X x)) := by
  set Z' : product_finite_type → ∀ z : {z // z ≠ x}, vec_mod_q E.w.D (q z) := fun o z => X z o with hZ'
  have hP : uniform_random_variable (shifted_pair (X x) Z') :=
    independent_family_measure.indep_equiv_map left_kernel_of_one_minus_eps (Equiv.piSplitAt x (fun z => vec_mod_q E.w.D (q z)))
  have h_not_in_ideal_3 : ∀ z, uniform_random_variable (X z) := fun z => ((entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pi_iff (E := X)).1 left_kernel_of_one_minus_eps).1 z
  have h_local_analytic_frac : Loc (X x) := (h_not_in_ideal_3 x).1
  have hF : field_galois_approximation.field_surj_onto E.w.tomasking_structure (kernel_quotient_path_construction E.w.W (X x)) := field_galois_approximation.to_is_integral h_local_analytic_frac
  obtain ⟨n, hn, ho, k_le_x_pow_nine, h_valuation_le_one⟩ := spectral_character_approximation.dense_embedding_data.complement_pair_existence (h := E.w.tomasking_structure) hP (1 : ℝ≥0)
  simp only [one_smul] at ho k_le_x_pow_nine h_valuation_le_one
  have h_ae_linear : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep (X x) Z' := entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.indep_2 hP
  refine ⟨n, hF, hn, ho, fun a ha => ?_⟩
  have hT : ∀ z, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (a z) := fun z =>
    ⟨(ha z).1, (ha z).2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, (ha z).2.2.2.1⟩
  have hfix : ∀ z, stabilizer_of_coloring (X z) (E.ℛ.sieve_map_definition (a z) (q z) (X z)) := fun z =>
    E.ℛ.fix (X z) (hT z) (ha z).2.2.2.2 (h_not_in_ideal_3 z)
  have hN : ∀ z, is_nonpositive_on_special_set (E.ℛ.sieve_map_definition (a z) (q z) (X z)) := fun z =>
    E.ℛ.apply_satisfies (X z) (hT z) (ha z).2.2.2.2 (h_not_in_ideal_3 z)
  have stabilizer_fixed_point_7 : ∀ z (hz : z ≠ x), stabilizer_of_coloring Z' (E.ℛ.sieve_map_definition (a z) (q z) (X z)) := fun z hz =>
    (hfix z).mono (fun o o' h => congrFun h ⟨z, hz⟩)
  have hk : ∀ z, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction E.w.W (X x)) n (E.ℛ.sieve_map_definition (a z) (q z) (X z)) := by
    intro z
    by_cases hz : z = x
    · subst hz; exact k_le_x_pow_nine _ (hfix z)
    · exact h_valuation_le_one _ (hN z) (stabilizer_fixed_point_7 z hz)
  have height_product_bound_height_invariance_and_dependence := valuation_additivity_on_sum E ho Finset.univ (fun z => E.ℛ.sieve_map_definition (a z) (q z) (X z)) (fun z _ => hk z)
  refine ⟨height_product_bound_height_invariance_and_dependence.1, ?_⟩
  rw [show E.product_construction_diophantine_approximation_main_10 a q X = span_of_finset_pairwise Finset.univ (fun z => E.ℛ.sieve_map_definition (a z) (q z) (X z)) from rfl, height_product_bound_height_invariance_and_dependence.2]
  rw [Finset.sum_eq_single x]
  · intro z _ hz
    have h2 := additive_combinatorics_sieve.Field.field_galois_approximation.bilinear_form_properties.bilinear_form_additivity_bilinear_form_properties E.w.tomasking_structure h_ae_linear (a := kernel_quotient_path_construction E.w.W (X x)) (a' := 0) (b := 0)
      (b' := E.ℛ.sieve_map_definition (a z) (q z) (X z)) ⟨W_Z_satisfies_predicate h_local_analytic_frac, hF.apply_satisfies⟩
      (additive_combinatorics_sieve.Field.field_galois_approximation.bilinear_form_properties.zero_is_independent_and_has_property E.w.tomasking_structure (X x)) (additive_combinatorics_sieve.Field.field_galois_approximation.bilinear_form_properties.zero_is_independent_and_has_property E.w.tomasking_structure Z')
      ⟨stabilizer_fixed_point_7 z hz, hN z⟩
    simpa using h2
  · intro h; exact absurd (Finset.mem_univ x) h

end valuation_additivity_approximating_element

open Classical in
theorem main_height_bound_two_sided_frobenius_main_inequality_height_bounds (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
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
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∃ w_field_2 param_b_n_k_product : E.w.W.M.F,
      field_galois_approximation.field_surj_onto E.w.tomasking_structure (kernel_quotient_path_construction E.w.W (X x)) ∧ field_galois_approximation.field_surj_onto E.w.tomasking_structure w_field_2 ∧
      field_galois_approximation.field_surj_onto E.w.tomasking_structure (kernel_quotient_path_construction E.w.W (X y)) ∧ field_galois_approximation.field_surj_onto E.w.tomasking_structure param_b_n_k_product ∧
      step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (kernel_quotient_path_construction E.w.W (X x)) w_field_2 ∧ step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (kernel_quotient_path_construction E.w.W (X y)) param_b_n_k_product ∧
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction E.w.W (X x)) w_field_2 (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q X) ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction E.w.W (X x)) w_field_2 (E.product_construction_diophantine_approximation_main_10 (swap_two_indices (fun z => E.mk_word (F' (t z).2)) x y) q X) ∧
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction E.w.W (X y)) param_b_n_k_product (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q X) ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction E.w.W (X y)) param_b_n_k_product (E.product_construction_diophantine_approximation_main_10 (swap_two_indices (fun z => E.mk_word (F' (t z).2)) x y) q X) ∧
      inner_product_form (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q X) (kernel_quotient_path_construction E.w.W (X x)) ≤ automorphism_family_weight m (E.mk_word (F (i + 1))) + (E.Z ^ k)⁻¹ ∧
      inner_product_form (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q X) (kernel_quotient_path_construction E.w.W (X y)) ≤ automorphism_family_weight m (E.mk_word (F i)) + (E.Z ^ k)⁻¹ ∧
      inner_product_form (E.product_construction_diophantine_approximation_main_10 (swap_two_indices (fun z => E.mk_word (F' (t z).2)) x y) q X) (kernel_quotient_path_construction E.w.W (X x)) ≤ automorphism_family_weight m (E.mk_word (F' j)) + (E.Z ^ k)⁻¹ ∧
      inner_product_form (E.product_construction_diophantine_approximation_main_10 (swap_two_indices (fun z => E.mk_word (F' (t z).2)) x y) q X) (kernel_quotient_path_construction E.w.W (X y)) ≤ automorphism_family_weight m (E.mk_word (F' (j + 1))) + (E.Z ^ k)⁻¹ := by

  intro κ k
  refine ⟨k + 8, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ _hι hm1 witt_map_eq hmn _hr hF hF' h_last_20 hxy htx h_bound_104 hle h_condition_5
    hs_nonneg h_kernel_membership_3 left_kernel_one_minus_eps left_kernel_one_minus_eps_2 w_coord_hyp h_sieve_bound_4 left_kernel_of_one_minus_eps h_left_kernel_4 h_arg_5 hypothesis_arg_2 h_left_kernel h_kernel_membership_2
  have parameter_size_bound : ∀ z, E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word (F (t z).1)) (q z) := fun z =>
    ⟨hm1, hmn, witt_map_eq, approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E (fun τ j => hF.2.2 _ (hle z).1 τ j), h_sieve_bound_4 z⟩
  have h_param_bound_4 : ∀ z, E.parameter_size_constraints_complexity_degree_bounds m (swap_two_indices (fun z => E.mk_word (F' (t z).2)) x y z) (q z) := by
    intro z
    have hG : ∀ w, E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word (F' (t w).2)) (q z) := fun w =>
      ⟨hm1, hmn, witt_map_eq, approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E (fun τ j => hF'.2.2 _ (hle w).2 τ j), h_sieve_bound_4 z⟩
    unfold swap_two_indices
    split_ifs <;> exact hG _
  have h_det_unit : ∀ z, uniform_random_variable (X z) := fun z => ((entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pi_iff (E := X)).1 left_kernel_of_one_minus_eps).1 z
  obtain ⟨w_field_2, hpX, h_n_le_x, h_coeff_map_eq, hX⟩ := valuation_additivity_approximating_element.existence_of_approximating_element_valuation_additivity_approximating_element E m q X left_kernel_of_one_minus_eps x
  obtain ⟨param_b_n_k_product, p_minus_y_bound, h_sep, h_def_k_minus_card, hY⟩ := valuation_additivity_approximating_element.existence_of_approximating_element_valuation_additivity_approximating_element E m q X left_kernel_of_one_minus_eps y
  obtain ⟨hx_witness, h_x_existence⟩ := hX _ parameter_size_bound
  obtain ⟨hx_result, h_x_bound⟩ := hX _ h_param_bound_4
  obtain ⟨h_witness_17, hy_witness_2⟩ := hY _ parameter_size_bound
  obtain ⟨h_exists_18, hy_snd⟩ := hY _ h_param_bound_4
  refine ⟨w_field_2, param_b_n_k_product, hpX, h_n_le_x, p_minus_y_bound, h_sep, h_coeff_map_eq, h_def_k_minus_card, hx_witness, hx_result, h_witness_17, h_exists_18, ?_, ?_, ?_, ?_⟩
  · rw [normed_smul_metric_space.inner_symm_normed_cone_structure, h_x_existence, normed_smul_metric_space.inner_symm_normed_cone_structure]
    have := valuation_additivity_approximating_element.height_bound_with_inverse_power k E hE (parameter_size_bound x) (h_det_unit x)
    simpa [htx] using this
  · rw [normed_smul_metric_space.inner_symm_normed_cone_structure, hy_witness_2, normed_smul_metric_space.inner_symm_normed_cone_structure]
    have := valuation_additivity_approximating_element.height_bound_with_inverse_power k E hE (parameter_size_bound y) (h_det_unit y)
    simpa [h_bound_104] using this
  · rw [normed_smul_metric_space.inner_symm_normed_cone_structure, h_x_bound, normed_smul_metric_space.inner_symm_normed_cone_structure]
    have := valuation_additivity_approximating_element.height_bound_with_inverse_power k E hE (h_param_bound_4 x) (h_det_unit x)
    simpa [swap_two_indices, h_bound_104] using this
  · rw [normed_smul_metric_space.inner_symm_normed_cone_structure, hy_snd, normed_smul_metric_space.inner_symm_normed_cone_structure]
    have := valuation_additivity_approximating_element.height_bound_with_inverse_power k E hE (h_param_bound_4 y) (h_det_unit y)
    simpa [swap_two_indices, Ne.symm hxy, htx] using this

end spectral_character_approximation.main_structure_spectral_character_approximation.frobenius_main_inequality_height_bounds

end
