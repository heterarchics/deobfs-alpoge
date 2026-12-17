import Proofs.bilinear_form_invariance

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.global_zeta_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 normed_smul_metric_space

theorem step_function_bound_group_action_invariance (h5 : functor_preserves_fn) {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {k : ℕ} (E : bounded_matrix_family A k) {s : ℤ} {u G : ℕ}
    (hk : 2 ≤ k) (hs : s ≠ 0) (hu : (u : ℤ) ∣ s) (h0 : E.bounded_prime_predicate (0, 1)) (h1 : E.bounded_prime_predicate ((s : ℚ), 1))
    (ℓ : Nat.Primes) (W : Finset ℤ) :
    ∑ a ∈ W, translated_relation_scaled_measure.rel_translated_distance ℓ ((G : ℝ) * u.factorization ℓ) ((E.box_sum_over_finite_set (0, 1)).step a)
      ((E.box_sum_over_finite_set ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ padic_matrix_height_bounds.ratio_P_n_Nprime E ℓ := by
  set f : ℤ → ℝ := fun a => translated_relation_scaled_measure.rel_translated_distance ℓ ((G : ℝ) * u.factorization ℓ) ((E.box_sum_over_finite_set (0, 1)).step a)
    ((E.box_sum_over_finite_set ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hI0 : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.box_sum_over_finite_set (0, 1)) E.is_real_vector := by
    have h := E.tomatrix_step_function_data_structure.bound_at_infinity (p := ((0 : ℚ), (1 : ℚ))) (by simp)
    rwa [E.tomatrix_step_function_data_structure.step_id_on_valid h0] at h
  have hI1 : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.box_sum_over_finite_set ((s : ℚ), 1)) E.is_real_vector := by
    have h := E.tomatrix_step_function_data_structure.bound_at_infinity (p := ((s : ℚ), (1 : ℚ))) (by simp)
    rwa [E.tomatrix_step_function_data_structure.step_id_on_valid h1] at h
  have h_g_le_k : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.is_real_vector)).image (fun j : ℕ => (E.is_real_vector : ℤ) - j) with hI
  have hout : ∀ a, a ∉ I → f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.is_real_vector : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.is_real_vector : ℝ) := by exact_mod_cast h
      have e0 : (E.box_sum_over_finite_set (0, 1)).step (a : ℝ) = ⊤ := by
        have h' := (E.box_sum_over_finite_set (0, 1)).anti hc
        rw [hI0.2.1] at h'
        exact top_unique h'
      have e1 : (E.box_sum_over_finite_set ((s : ℚ), 1)).step ((a : ℝ) - G * k) = ⊤ := by
        have h' := (E.box_sum_over_finite_set ((s : ℚ), 1)).anti  (show (a : ℝ) - G * k ≤ -(E.is_real_vector : ℝ) by linarith)
        rw [hI1.2.1] at h'
        exact top_unique h'
      simp only [hf, translated_relation_scaled_measure.rel_translated_distance, e0,         e1, ring_like_structure_on_relation.holds_for_small_eta]
      rw [(A.pl ℓ).T.rel_zero_of_le le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.is_real_vector : ℤ) < a := by
        by_contra h'
        push_neg at h'
        apply ha
        rw [hI, Finset.mem_image]
        exact ⟨(E.is_real_vector - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      have hc : (E.is_real_vector : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e0 : (E.box_sum_over_finite_set (0, 1)).step (a : ℝ) = ⊥ := by
        have h' := (E.box_sum_over_finite_set (0, 1)).anti hc
        rw [hI0.2.2] at h'
        exact le_bot_iff.1 h'
      simp only [hf, translated_relation_scaled_measure.rel_translated_distance, e0, matroid_structure_entropy_decomposition_determinant_3.lattice_map_bot_is_bot]
      rw [(A.pl ℓ).T.rel_zero_of_le bot_le, ENNReal.toReal_zero]
  have boolean_component_weight : (padicValInt ℓ (u : ℤ) : ℝ) = (u.factorization ℓ : ℝ) := by
    rw [padicValInt.of_nat, Nat.factorization_def _ ℓ.2]
  have opaque_X_property_from_group_data : ∀ j ∈ Finset.range (2 * E.is_real_vector),
      f ((E.is_real_vector : ℤ) - j) ≤ A.local_relative_measure ℓ (padic_matrix_height_bounds.ev 0 (j + 1)) (E.atom_collection (j + 1)) := by
    intro j _
    have h_applied_10 := h5 A k E ℓ s (u : ℤ) j G hk hs hu h0 h1
    rw [boolean_component_weight] at h_applied_10
    have kernel_nonzero : A.local_relation_at_prime ℓ (padic_matrix_height_bounds.ev 0 (j + 1)) (E.atom_collection (j + 1)) ≠ ⊤ :=
      matroid_structure_entropy_decomposition_determinant_3.bilinear_pairing_finite ℓ (d.summable _ _ (matroid_structure_entropy_decomposition_determinant_3.field_element_membership E.tomatrix_step_function_data_structure E.fin (j + 1)))
    simp only [hf, translated_relation_scaled_measure.rel_translated_distance, matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal]
    push_cast
    exact ENNReal.toReal_mono kernel_nonzero h_applied_10
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ => ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.is_real_vector), f ((E.is_real_vector : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.is_real_vector), A.local_relative_measure ℓ (padic_matrix_height_bounds.ev 0 (j + 1)) (E.atom_collection (j + 1)) :=
        Finset.sum_le_sum opaque_X_property_from_group_data
    _ = padic_matrix_height_bounds.ratio_P_n_Nprime E ℓ := rfl

theorem lie_extension_from_implication_chain : implication_chain_to := by
  intro h1 h5 A d k E s u G L a₀ hk hs hu h0 hs1 hL
  set f : ℤ → ℝ := fun a => relation_path_of_length.truncated_log_weighted_sum A u G ((E.box_sum_over_finite_set (0, 1)).step a)
    ((E.box_sum_over_finite_set ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ full_point d E := by
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ measure_minkowski_constructions.mirror_pair_structure.support_function_set u, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            translated_relation_scaled_measure.rel_translated_distance ℓ ((G : ℝ) * u.factorization ℓ) ((E.box_sum_over_finite_set (0, 1)).step a)
              ((E.box_sum_over_finite_set ((s : ℚ), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, relation_path_of_length.truncated_log_weighted_sum, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ measure_minkowski_constructions.mirror_pair_structure.support_function_set u, Real.log ℓ * padic_matrix_height_bounds.ratio_P_n_Nprime E ℓ :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
            (step_function_bound_group_action_invariance h5 d E hk hs hu h0 hs1 ℓ _) (Real.log_natCast_nonneg _)
      _ = ∑ ℓ ∈ measure_minkowski_constructions.mirror_pair_structure.support_function_set u, padic_matrix_height_bounds.ratio_P_n_Nprime E ℓ * Real.log ℓ :=
          Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
      _ ≤ full_point d E := h1 A d k E h0 _
  have kernel_nonzero : (Finset.Ioc a₀ (a₀ + L)).Nonempty := ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le kernel_nonzero (f := fun a => (L : ℝ) * f a)
    (g := fun _ => full_point d E) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      have hc : ((a₀ + L - a₀).toNat : ℝ) = L := by simp
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [Finset.mem_Ioc] at ha
  exact ⟨a, ha.1, ha.2, hle⟩

end bounded_height_framework.E.global_zeta_properties
