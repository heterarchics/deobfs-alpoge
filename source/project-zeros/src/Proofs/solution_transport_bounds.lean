module
public import Proofs.frequency_window_major_arc
public import Proofs.product_reindexing_sieve
public import Proofs.log_sieve_bounds
public import Proofs.admissible_function_sieve
public import Proofs.free_lattice_independence
public import Proofs.equivariant_product_reindex
public import Proofs.product_reindex_identity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.bounded_index_compression

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

open Classical

theorem cast_congruence_trivial {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {σ : Type} {P : σ → grid_function_type} {good_bound_structure_approximation_hypotheses_valuation_definiti : ℕ} [NeZero good_bound_structure_approximation_hypotheses_valuation_definiti]
    {t t' : σ} (ht : t = t') (j : w.field_sieve_data sc good_bound_structure_approximation_hypotheses_valuation_definiti ((P t).iterative_join h η)) :
    (cast (congrArg (fun u => w.field_sieve_data sc good_bound_structure_approximation_hypotheses_valuation_definiti ((P u).iterative_join h η)) ht) j).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction = j.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction := by
  subst ht
  rfl

theorem transport_across_equiv_bounded_index_compression {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {σ σ' : Type} [Fintype σ] [DecidableEq σ]
    [Fintype σ'] [DecidableEq σ'] {P : σ → grid_function_type} {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ} (d : σ' ≃ σ)
    (s : approximation_data_admissible_function_sieve w sc h η P q D R o ε) :
    ∃ s' : approximation_data_admissible_function_sieve w sc h η (fun a => P (d a)) (fun a => q (d a)) D R o ε,
      ∀ lo U δ : ℝ, zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η P) s.y lo U δ →
        zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η fun a => P (d a)) s'.y lo U δ := by
  have hcard : Fintype.card σ' = Fintype.card σ := Fintype.card_congr d
  let g : Box (fun a => q (d a)) ≃ Box q := Equiv.piCongrLeft (fun α => ZMod (q α)) d
  have hgd : ∀ X : Box (fun a => q (d a)), (fun a => g X (d a)) = X := fun X =>
    funext fun a => Equiv.piCongrLeft_apply_apply _ _ _ _
  have z_val_g_eq_ite : ∀ (X : Box fun a => q (d a)) (α : σ), (g X α).val = (X (d.symm α)).val := by
    intro X α
    obtain ⟨a, rfl⟩ := d.surjective α
    have h1 : g X (d a) = X a := Equiv.piCongrLeft_apply_apply _ _ _ _
    rw [h1]
    have key : ∀ a' (ha : a' = a), (X a').val = (X a).val := by rintro _ rfl; rfl
    exact (key _ (d.symm_apply_apply a)).symm
  refine ⟨⟨fun a => s.ζ (d a), fun a => s.good (d a), matrix_word_data.preimage_2 g (matrix_word_data.equiv_is_valid g) s.y,
    matrix_word_data.predicate_preserved_under_map (matrix_word_data.equiv_is_valid g) s.rat, ?_⟩, ?_⟩
  · intro X hX
    have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun o => g (X o) := matrix_word_data.composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid g) X hX
    have h1 := s.Z_satisfies_relation _ one_point_weighted_sum_probabilistic_independence_bounds
    have h2 := pi_congr_equiv_invariance d (fun α => (s.ζ α).toapproximation_data_field_sieve_construction) _ one_point_weighted_sum_probabilistic_independence_bounds
    have h3 : (fun o a => g (X o) (d a)) = X := funext fun o => hgd (X o)
    rw [h3] at h2
    show dist (s.y.Y fun o => g (X o)) ((approximation_data_field_sieve_construction.iInf_mem_x fun a => (s.ζ (d a)).toapproximation_data_field_sieve_construction).Y X) ≤ _
    rw [← h2, hcard]
    exact h1
  · intro lo U δ hA Q' _ hQ' h_intro_var_8 J'
    let J : ∀ α, w.field_sieve_data sc (Q' (d.symm α)) ((P α).iterative_join h η) := fun α =>
      cast (congrArg (fun t => w.field_sieve_data sc (Q' (d.symm α)) ((P t).iterative_join h η)) (d.apply_symm_apply α))
        (J' (d.symm α))
    have left_kernel_of_one_minus_eps : ∀ α, (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction = (J' (d.symm α)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction := fun α =>
      cast_congruence_trivial (d.apply_symm_apply α) _
    have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q' (d.symm α) := fun α => by
      have h1 := hQ' (d.symm α)
      simp only [Equiv.apply_symm_apply] at h1
      exact h1
    have hA' := hA (fun α => Q' (d.symm α)) hQ (fun α => h_intro_var_8 (d.symm α)) J
    have h1 := le_map_index hA' (matrix_word_data.equiv_is_valid g)
    let ring_of_integers_equiv_primitive_recursive_computability : (∀ a, ZMod (Q' a)) ≃ ∀ α, ZMod (Q' (d.symm α)) :=
      (Equiv.piCongrLeft (fun a => ZMod (Q' a)) d.symm).symm
    have h2 := le_equiv_reindex h1 ring_of_integers_equiv_primitive_recursive_computability
    have box_extension_bound : corner_distance_structure (matrix_word_data.preimage_2 ring_of_integers_equiv_primitive_recursive_computability (matrix_word_data.equiv_is_valid ring_of_integers_equiv_primitive_recursive_computability) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
        (approximation_data_field_sieve_construction.iInf_mem_x fun a => (J' a).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) 0 := by
      intro A lex_value_group
      have h4 := pi_congr_equiv_invariance d.symm (fun a => (J' a).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) A lex_value_group
      have hpi : (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) = approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' (d.symm α)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction := by
        congr 1
        funext α
        exact left_kernel_of_one_minus_eps α
      show dist ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y fun o => ring_of_integers_equiv_primitive_recursive_computability (A o)) _ ≤ 0
      rw [hpi, h4]
      exact le_of_eq (dist_eq_zero.mpr rfl)
    have h3 := le_approximate_triangle h2 box_extension_bound
    rw [mul_zero, add_zero, ← hcard] at h3
    convert h3 using 1
    funext A X a
    obtain ⟨α, rfl⟩ := d.symm.surjective a
    show _ = (Equiv.piCongrLeft (fun a => ZMod (Q' a)) d.symm) (zmod_shift_add (ring_of_integers_equiv_primitive_recursive_computability A) (g X)) (d.symm α)
    rw [Equiv.piCongrLeft_apply_apply]
    show A (d.symm α) + ((X (d.symm α)).val : ZMod (Q' (d.symm α))) =
      ring_of_integers_equiv_primitive_recursive_computability A α + ((g X α).val : ZMod (Q' (d.symm α)))
    rw [z_val_g_eq_ite]
    rfl

theorem weighted_sum_nonneg_bounded_index_compression (η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) :
    0 ≤ ∑ α : Λ × Fin (m + 1), grid_function_type.wt (wrapped_shifted_frequency_grid m f α) η m 0 (log_threshold_exponent η) * e α.2 * Real.log 2 := by
  apply Finset.sum_nonneg
  intro α _
  refine mul_nonneg (mul_nonneg ?_ (Nat.cast_nonneg _)) (Real.log_nonneg (by norm_num))
  unfold grid_function_type.wt
  apply Finset.sum_nonneg
  intro j _
  apply Finset.sum_nonneg
  intro k hk
  obtain ⟨transition_matrix_existence, from_membership⟩ := Finset.mem_Ico.mp hk
  rcases le_or_gt η 0 with hη | hη
  · exfalso
    have hw : log_threshold_exponent η ≤ 0 := by
      unfold log_threshold_exponent
      apply Int.ceil_le.mpr
      push_cast
      exact div_nonpos_iff.mpr (Or.inl ⟨Real.log_nonneg (by norm_num), hη⟩)
    omega
  · apply mul_nonneg (NNReal.coe_nonneg _)
    rw [sub_nonneg]
    apply Real.exp_le_exp.mpr
    have : ((k : ℝ) + 1) * η = k * η + η := by ring
    linarith

theorem existence_of_enlarged_solution : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {qs : ℕ} [NeZero qs]
    {D R o ε S S₁ radius_val ν : ℝ} (e : ℕ → ℕ) (N : ℕ) {E ρ o' ε' : ℝ},
    zmod_equidistribution_main.sieve_condition sc → sc.e ≤ (sc.T ^ c)⁻¹ → zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (wrapped_shifted_frequency_grid m f α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → 0 < h →
    zc ≤ Real.log qs → Real.log qs ≤ z → 1 ≤ z → zc ≤ lo →
    (∀ s ≤ m, zc ≤ e s * Real.log 2) → (∀ s ≤ m, (2 : ℝ) ^ e s * sc.T ^ 4 ≤ qs) →
    matrix_word_data.parameter_constraints_predicate_height_bounds S S₁ radius_val → 1 ≤ N →
    (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ S₁ → (N : ℝ) ≤ S₁ →
    R ≤ S₁ / 2 → R ^ 2 ≤ N → 10 * Real.sqrt N * (ν + o + 1) * Real.log S₁ ≤ S₁ / 2 →
    N * D + S₁ ^ 5 * Real.log S ≤ S / 10 ^ 10 → 1 ≤ ν + o →
    Real.log qs + 40 * Real.log sc.T ≤ U → lo + (c + 60) * Real.log sc.T ≤ U →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    N * D + 3 * S₁ ^ 6 * Real.log S ≤ h * (N * Fintype.card (Λ × Fin (m + 1))) * E →
    10 * Real.sqrt N * (ν + o + 1) * Real.log S₁ +
        100 * Real.sqrt (N * Fintype.card (Λ × Fin (m + 1)) * z) * Real.log S₁ ≤
      ρ * Real.sqrt (N * Fintype.card (Λ × Fin (m + 1))) →
    Real.sqrt N * o + 1 / S₁ + 5 * radius_val ≤ o' → ε + 2 * o₁ sc ≤ ε' →
    ∀ s : approximation_data_admissible_function_sieve w sc h η (wrapped_shifted_frequency_grid m f) (fun _ => qs) D R o ε, y_common_value s.y ≤ ν →
      ∃ S' : main_construction_type w sc h η m (Λ := Fin N × Λ) (fun α => f α.2) e E ρ o' ε',
        ∀ δ : ℝ, zmod_equidistribution_main.lwe_rounding_error_bound sc (evaluate_weight_function h η m f) s.y lo U δ →
          zmod_equidistribution_main.lwe_rounding_error_bound sc (evaluate_weight_function h η m (Λ := Fin N × Λ) fun α => f α.2) S'.y lo (U - 20 * Real.log sc.T)
            (δ + 2 * o₁ sc) := by
  obtain ⟨c₁, hc₁⟩ := existence_of_enlarged_system
  obtain ⟨c₂, hc₂⟩ := existence_of_modified_solution_with_tighter_parameters
  refine ⟨max c₁ c₂, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Λ _ _ _ f qs _ D R o ε S S₁ radius_val ν e N E ρ o' ε' h_omega_tends_zero he hSup intro_hypothesis hh coeff_complex_height_bound
    hqz coordinate_satisfies_H linarith_step h_pos_im h_approx_3 sieve_card_bound hN1 h_case imag_lower_bound h_contradiction hRS h_s_eq hR1 h_last_hyp_2 h_one_le_nu tail_in_u eighth_arg hUT hDE hρ ho' hε' s h_sum_bound_5
  have hT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) h_omega_tends_zero.1
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg hT
  have ho₁ : 0 ≤ o₁ sc := by
    unfold o₁ zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_nonneg valuation_subring_integral.le _
  have one_le_s1 : (1 : ℝ) ≤ S₁ := by linarith [sieve_card_bound.h_height_lower_bound_2]
  have h_log_le_7 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [sieve_card_bound.s_lower_bound_2])
  have hS0 : 0 ≤ S := by linarith [sieve_card_bound.s_lower_bound_2]
  have ring_hom_row_transfer_2 : 0 ≤ S₁ ^ 5 * Real.log S := by positivity
  have h_one_le_n_2 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have omega1_relation : (0 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := Nat.cast_nonneg _
  have defect_bound : sc.e ≤ (sc.T ^ c₁)⁻¹ :=
    he.trans (inv_anti₀ (pow_pos valuation_subring_integral _) (pow_le_pow_right₀ hT (le_max_left _ _)))
  have h_le_max_right : sc.e ≤ (sc.T ^ c₂)⁻¹ :=
    he.trans (inv_anti₀ (pow_pos valuation_subring_integral _) (pow_le_pow_right₀ hT (le_max_right _ _)))
  have h_m_le_z : 0 ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z := mul_nonneg omega1_relation (by linarith)
  have hcz : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) * z := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h_one_le_n_2) h_m_le_z]
  have h_nonneg_product_15 : (N : ℝ) * D ≤ S / 10 ^ 10 := by linarith
  have hD : D ≤ S / 10 ^ 10 := by
    rcases le_or_gt 0 D with hD0 | hD0
    · nlinarith [mul_le_mul_of_nonneg_right h_one_le_n_2 hD0]
    · have : 0 ≤ S / 10 ^ 10 := by positivity
      linarith
  have h_c1_le_max : (c₁ : ℝ) ≤ ((max c₁ c₂ : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  have c2_le_max : (c₂ : ℝ) ≤ ((max c₁ c₂ : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
  have lo_plus_c_one : lo + (c₁ + 30) * Real.log sc.T ≤ U := by
    have := mul_le_mul_of_nonneg_right (show (c₁ : ℝ) + 30 ≤ (max c₁ c₂ : ℕ) + 60 by linarith) h_log_abs_norm
    linarith
  have h_upper_bound_5 : lo + (c₂ + 30) * Real.log sc.T ≤ U := by
    have := mul_le_mul_of_nonneg_right (show (c₂ : ℝ) + 30 ≤ (max c₁ c₂ : ℕ) + 60 by linarith) h_log_abs_norm
    linarith
  have term_hemrne : Real.log qs + 30 * Real.log sc.T ≤ U := by linarith
  obtain ⟨s1, s1_exists, -⟩ := hc₁ (P := wrapped_shifted_frequency_grid m f) (q := fun _ => qs) N h_omega_tends_zero defect_bound hSup intro_hypothesis (fun _ => coeff_complex_height_bound)
    (fun _ => hqz) coordinate_satisfies_H (hcz.trans h_case) sieve_card_bound hRS (hcz.trans imag_lower_bound) hD (fun _ => term_hemrne) lo_plus_c_one linarith_step hUT hN1 h_contradiction h_nonneg_product_15
    h_s_eq h_one_le_nu Fintype.card_pos s h_sum_bound_5
  have card_ge_two : (Fintype.card (Fin N × (Λ × Fin (m + 1))) : ℝ) = (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have power_two_bound : ∀ p : Fin N × (Λ × Fin (m + 1)), (power_of_two_from_index m e p.2 : ℝ) * sc.T ^ 4 ≤ ((fun _ => qs) p : ℕ) :=
    fun p => by
      simp only [power_of_two_from_index]
      push_cast
      exact h_approx_3 _ (Nat.lt_succ_iff.mp p.2.2.isLt)
  have log_power_of_two_bound : ∀ p : Fin N × (Λ × Fin (m + 1)), zc ≤ Real.log (power_of_two_from_index m e p.2) := fun p => by
    simp only [power_of_two_from_index]
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    exact h_pos_im _ (Nat.lt_succ_iff.mp p.2.2.isLt)
  have hpos : 0 < Fintype.card (Fin N × (Λ × Fin (m + 1))) :=
    Fintype.card_pos_iff.mpr ⟨(⟨0, hN1⟩, Classical.arbitrary Λ, 0)⟩
  obtain ⟨s2, -, h_s2_in_a⟩ := hc₂ (q' := fun p : Fin N × (Λ × Fin (m + 1)) => power_of_two_from_index m e p.2) h_omega_tends_zero h_le_max_right hSup
    (fun p => intro_hypothesis p.2) (fun _ => coeff_complex_height_bound) (fun _ => hqz) coordinate_satisfies_H (by rw [card_ge_two]; exact h_case) sieve_card_bound hR1
    (by rw [card_ge_two]; exact imag_lower_bound) h_last_hyp_2 (fun _ => term_hemrne) h_upper_bound_5 linarith_step hUT power_two_bound log_power_of_two_bound hpos s1
  obtain ⟨main_theorem_chain_2_main_implication_chains, h_transport_result⟩ := transport_across_equiv_bounded_index_compression (Equiv.prodAssoc (Fin N) Λ (Fin (m + 1))) s2
  have h_card_sum_4 : (Fintype.card ((Fin N × Λ) × Fin (m + 1)) : ℝ) = (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have h_pow_le_pow : S₁ ^ 5 * Real.log S ≤ S₁ ^ 6 * Real.log S :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_s1 (by norm_num)) h_log_le_7
  have hsum := weighted_sum_nonneg_bounded_index_compression η m (fun α : Fin N × Λ => f α.2) e
  obtain ⟨main_theorem_chain_3_main_implication_chains, h_matroid_closure_2⟩ := approximation_data_admissible_function_sieve.mono (D' := total_weight_bound_gap_condition_sieve_construction h η m (fun α : Fin N × Λ => f α.2) e E)
    (R' := ρ * Real.sqrt (Fintype.card ((Fin N × Λ) × Fin (m + 1)))) (o' := o') (ε' := ε')
    (by
      unfold total_weight_bound_gap_condition_sieve_construction
      rw [h_card_sum_4]
      have := mul_nonneg hh.le hsum
      linarith)
    (by
      rw [h_card_sum_4, card_ge_two]
      exact hρ)
    ho' (by linarith) (show approximation_data_admissible_function_sieve w sc h η (wrapped_shifted_frequency_grid m fun α : Fin N × Λ => f α.2) (power_of_two_from_index m e) _ _ _ _ from main_theorem_chain_2_main_implication_chains)
  refine ⟨main_theorem_chain_3_main_implication_chains, fun δ hA => ?_⟩
  have h1 : zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η fun p : Fin N × (Λ × Fin (m + 1)) => wrapped_shifted_frequency_grid m f p.2) s1.y lo U δ := by
    rw [s1_exists]
    exact box_condition_product_reindex hN1 hA
  have h3 := h_transport_result lo (U - 10 * Real.log sc.T) (δ + o₁ sc) (h_s2_in_a δ h1)
  have h4 : zmod_equidistribution_main.lwe_rounding_error_bound sc (evaluate_weight_function h η m fun α : Fin N × Λ => f α.2) main_theorem_chain_2_main_implication_chains.y lo (U - 10 * Real.log sc.T)
      (δ + o₁ sc) := h3
  rw [h_matroid_closure_2]
  exact mono_in_U_delta (by linarith) (by linarith) h4

end spectral_character_approximation.main_sieve_estimate.bounded_index_compression
