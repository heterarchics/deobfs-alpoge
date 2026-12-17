module
public import Proofs.iterated_sequence_build
public import Proofs.diophantine_approximation_bound_5
public import Proofs.diophantine_approximation_bounds_3
public import Proofs.exponential_threshold_sequence_2
public import Proofs.eigenvalue_count_regulator_bounds
public import Proofs.galois_field_decomposition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.main_approximation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_sum_bound_main_approximation_bounds (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → quotient_valid_sections L) (n m F : ℕ) (Λ : ℝ) (q : ℕ) [NeZero q]
      (X : product_finite_type → vec_mod_q E.w.D q) (a : ι) (τ : L ≃ₐ[ℚ] L) (i : ℕ), E.good_family_conditions_diophantine_approximation_main_10 f n m F Λ → f a τ i ≠ 0 →
      is_admissible_packing E.w E.sc m q → E.size_condition_diophantine_approximation_main_10_3 m (2 * F) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → uniform_random_variable X →
      E.eta_times_n1_minus_one * ∑ j ∈ Finset.range (f a τ i), E.build_scaled_sequence (sum_family f) (E.galois_action_shift (τ, i)) (E.reverse_step_index i) j -
          E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.sieve_map_definition (E.mk_word (single_embedding_indicator τ i (f a τ i))) q X)
          (E.S.base_point (E.weighted_sum_motive (E.build_sequence_diophantine_approximation_main_10 (sum_family f) (E.galois_action_shift (τ, i))) F X)) := by
  classical
  intro k
  obtain ⟨k', c₁, h₁⟩ := local_contribution hH k
  obtain ⟨c₂, h₂⟩ := diophantine_approximation_existence_diophantine_approximation_main_10 hH k'
  refine ⟨max (max c₁ c₂) 1, fun E hE ι _ _ f n m F Λ q _ X a τ i hI bilinear_form_add_left_pointwise_product_bilinear_shift h_sieve_bound_4 h_domain h_upsilon_sq_bound hX => ?_⟩
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_prob_indep_bound_5 : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have index_lt_bound : i + E.m₁ < E.alg_closure_zmod_p_unitary_approximation_setup := hI.alg_closure_degree_bound a τ i bilinear_form_add_left_pointwise_product_bilinear_shift
  have h_dim_extension : i < E.alg_closure_zmod_p_unitary_approximation_setup := by omega
  have hmem : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup : Finset ((L ≃ₐ[ℚ] L) × ℕ)) :=
    Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 h_dim_extension⟩
  have hV : E.galois_action_shift (τ, i) ∈ E.product_of_G := by
    unfold product_of_G
    exact Finset.mem_image.2 ⟨(τ, i), hmem, rfl⟩
  have hf : ∀ τ' j, sum_family f τ' j ≠ 0 → j + E.m₁ < E.alg_closure_zmod_p_unitary_approximation_setup := by
    intro τ' j h
    unfold sum_family at h
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact hI.alg_closure_degree_bound b τ' j hb
  have wronskian_vanishing_membership : (E.P : ℝ) ≤ E.sc.T := by
    have hD : Nonempty E.w.D := E.w.ω.index_nonempty
    have hP1 : (1 : ℝ) ≤ E.P := by exact_mod_cast E.p.1.P.prop.one_lt.le
    have h1 : (E.P : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := le_self_pow₀ hP1 Fintype.card_ne_zero
    have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
    have h2 : E.Z ≤ E.Z ^ max (max c₁ c₂) 1 := le_self_pow₀ jac_det_field (by omega)
    exact h1.trans (E.pow_le.trans (h2.trans hE.2.1))
  have sieve_exists : f a τ i ≤ sum_family f τ i :=
    Finset.single_le_sum (fun b _ => Nat.zero_le (f b τ i)) (Finset.mem_univ a)
  have in_tsch_eval : f a τ i ≤ F := by
    calc f a τ i ≤ sum_family f τ i := sieve_exists
      _ ≤ E.fiber_sum (sum_family f) (E.galois_action_shift (τ, i)) := by
          unfold fiber_sum
          have exponential_inverse_for_level_two : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup).filter
              (fun x : (L ≃ₐ[ℚ] L) × ℕ => E.galois_action_shift x = E.galois_action_shift (τ, i)) := Finset.mem_filter.2 ⟨hmem, rfl⟩
          exact Finset.single_le_sum (f := fun x : (L ≃ₐ[ℚ] L) × ℕ => sum_family f x.1 x.2)
            (fun _ _ => Nat.zero_le _) exponential_inverse_for_level_two
      _ ≤ F := hI.flat_sum_bounded_by_M _
  have h_witness_27 : 1 ≤ m := le_trans hI.n_at_least_one hI.n_le_m
  obtain ⟨hpo, hnum⟩ := E.roundtrip_second_and_index_bound (τ, i) h_dim_extension
  set d := f a τ i with hd
  set V := E.galois_action_shift (τ, i) with h_eval_2
  let v : weight_function_type L := fun τ' j k => if τ' = τ ∧ j = i ∧ k < d then 1 else 0
  have smear_eq_sum_elim : E.weighted_step_function v = E.mk_word (single_embedding_indicator τ i d) := by
    funext τ' k μ
    unfold weighted_step_function mk_word single_embedding_indicator
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : τ' = τ <;> by_cases h2 : j = i <;> by_cases h3 : k < d <;> simp [v, h1, h2, h3]
  have pm_intertwining : ∀ τ' j, single_embedding_indicator τ i d τ' j ≤ m := by
    intro τ' j
    unfold single_embedding_indicator
    split_ifs
    · exact le_trans (hI.depth_le a τ i) hI.n_le_m
    · exact Nat.zero_le _
  have hpc : ∀ τ' j, single_embedding_indicator τ i d τ' j ≤ sum_family f τ' j := by
    intro τ' j
    unfold single_embedding_indicator
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact sieve_exists
    · exact Nat.zero_le _
  have h_good_regime : E.parameter_size_constraints_complexity_degree_bounds m (E.weighted_step_function v) q := by
    rw [smear_eq_sum_elim]; exact E.bounded_multiplicity_implies_counting _ pm_intertwining h_witness_27 hI.m_leq_D_n hI.m_le_z h_sieve_bound_4
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_kernel_bound_2 : (F : ℝ) ≤ E.Z ^ 3 := by
    have : (F : ℝ) ≤ m := by exact_mod_cast hI.h_f_le_m
    calc (F : ℝ) ≤ E.Z := this.trans hI.m_le_z
      _ ≤ E.Z ^ 3 := le_self_pow₀ jac_det_field (by norm_num)
  have chi_exists : E.closeness_condition m F (E.Z ^ k')⁻¹ (E.weighted_step_function v) :=
    h₂ E h_prob_indep_bound_5 m F v (single_embedding_indicator τ i d) h_witness_27 hI.m_le_z hI.m_leq_D_n h_kernel_bound_2 pm_intertwining h_good_regime.2.2.2.1
      (fun τ' j μ => le_of_eq (congrFun (congrFun (congrFun smear_eq_sum_elim τ') j) μ)) (fun V' => (E.eigenvalue_count_monotone_in_multiplicity hpc V').trans (hI.flat_sum_bounded_by_M V'))
  obtain ⟨hanti, -⟩ := E.antitone_and_nonneg (sum_family f) hV
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z :=
    Real.coe_toNNReal _ (mul_nonneg E.g.beta_pos_x.le (le_trans (by norm_num) jac_det_field))
  have h_sigma_le : ∀ j, E.build_sequence_diophantine_approximation_main_10 (sum_family f) V j ≤ E.g.β * E.Z := fun j =>
    (E.sum_bound_by_f_times_Lambda hI hV j).trans (hA ▸ hI.h_field_bound_2)
  have h_sigma_exists : ∀ j, F ≤ j → E.build_sequence_diophantine_approximation_main_10 (sum_family f) V j = 0 := fun j hj =>
    E.value_zero_beyond_threshold (sum_family f) hV ((hI.flat_sum_bounded_by_M V).trans hj)
  have finrank_pos_3 : E.eval_iterated (sum_family f) V (E.reverse_step_index i) ≠ 0 := by
    unfold eval_iterated
    rw [if_pos hnum, hpo]
    exact Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le (Nat.pos_of_ne_zero bilinear_form_add_left_pointwise_product_bilinear_shift) sieve_exists)
  obtain ⟨h_alpha_le_sigma, hα0, partial_val_result⟩ := E.partial_value_properties (sum_family f) hf wronskian_vanishing_membership hV hnum finrank_pos_3
  rw [hpo] at partial_val_result
  have hc := h₁ E h_approx_condition m m F q (E.build_sequence_diophantine_approximation_main_10 (sum_family f) V) (E.build_scaled_sequence (sum_family f) V (E.reverse_step_index i)) τ i v X h_witness_27
    le_rfl hI.h_f_le_m hI.m_le_z hI.m_leq_D_n h_dim_extension hanti h_sigma_le h_sigma_exists
    (fun j hj => hα0 j ((hI.flat_sum_bounded_by_M V).trans hj)) h_alpha_le_sigma partial_val_result h_good_regime chi_exists (E.double_F_counting_implies_F_counting h_domain) h_upsilon_sq_bound hX
  have hsum : ∑ j ∈ Finset.range F, E.build_scaled_sequence (sum_family f) V (E.reverse_step_index i) j * (v τ i j : ℝ) =
      ∑ j ∈ Finset.range d, E.build_scaled_sequence (sum_family f) V (E.reverse_step_index i) j := by
    rw [← Finset.sum_range_add_sum_Ico _ in_tsch_eval]
    have e1 : ∑ j ∈ Finset.range d, E.build_scaled_sequence (sum_family f) V (E.reverse_step_index i) j * (v τ i j : ℝ) =
        ∑ j ∈ Finset.range d, E.build_scaled_sequence (sum_family f) V (E.reverse_step_index i) j :=
      Finset.sum_congr rfl fun j hj => by simp [v, Finset.mem_range.1 hj]
    have e2 : ∑ j ∈ Finset.Ico d F, E.build_scaled_sequence (sum_family f) V (E.reverse_step_index i) j * (v τ i j : ℝ) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [v, not_lt.2 (Finset.mem_Ico.1 hj).1]
    rw [e1, e2, add_zero]
  rw [hsum, smear_eq_sum_elim] at hc
  exact hc

end spectral_character_approximation.main_structure_spectral_character_approximation.main_approximation_bounds

end
