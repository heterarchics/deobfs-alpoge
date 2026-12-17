import Proofs.valuation_derivation_zeta

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

theorem y_times_N_pow9_identity (y N : Γ) : y * N ^ 9 = N * y * (N * N * N * N) ^ 2 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem N_pow4_equals_N_times_N_cubed (N : Γ) : N * N * N * N = N * N ^ 3 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem cancel_right_le_of_nonzero {a b c : Γ} (h : a * c ≤ b * c) (hc : c ≠ 0) : a ≤ b := by
  have h2 := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at h2

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

theorem expansion_row1 (a c : Fin 4 → F) :
    three_by_three_determinant_minor D a c 1 = Matrix.det !![a 0, D (a 0), c 0; a 2, D (a 2), c 2; a 3, D (a 3), c 3] := by
  unfold three_by_three_determinant_minor; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem permutation_sign (x y : Fin 4 → F) :
    three_by_three_determinant_minor D ![x 1, x 0, x 3, x 2] ![y 1, y 0, y 3, y 2] 0 = -three_by_three_determinant_minor D x y 1 := by
  rw [wronskian_cofactor_0, expansion_row1]; simp [Matrix.det_fin_three] <;> ring
theorem permutation_sign_valuation_derivation_core (δ : F → F) (b : Fin 4 → F) : valuation_family_main_theorem.scaled_cross_difference D δ (valuation_family_main_theorem.four_permutations 1 b) 0 = -valuation_family_main_theorem.scaled_cross_difference D δ b 1 := by
  show 4 * three_by_three_determinant_minor D ![b 1, b 0, b 3, b 2] (δ ∘ ![b 1, b 0, b 3, b 2]) 0 = -(4 * three_by_three_determinant_minor D b (δ ∘ b) 1)
  rw [compose_map_array_distributes δ b 1 0 3 2, permutation_sign]; ring

theorem alternating_sum_zero (δ : F → F) (a : Fin 4 → F) :
    a 0 * valuation_family_main_theorem.scaled_cross_difference D δ a 0 - a 1 * valuation_family_main_theorem.scaled_cross_difference D δ a 1 + a 2 * valuation_family_main_theorem.scaled_cross_difference D δ a 2 - a 3 * valuation_family_main_theorem.scaled_cross_difference D δ a 3 = 0 := by
  simp only [valuation_family_main_theorem.scaled_cross_difference]
  rw [wronskian_cofactor_0, expansion_row1, wronskian_cofactor_2, wronskian_cofactor_3]
  simp [Matrix.det_fin_three] <;> ring

theorem la_equals_log_derivative_diff (a : Fin 4 → F) {i j : Fin 4} (hi : a i ≠ 0) (hj : a j ≠ 0) :
    la D a i j = D (a j) / a j - D (a i) / a i := by
  unfold la pairwise_wronskian
  first
  | (field_simp; ring)
  | field_simp
  | (rw [div_sub_div _ _ hj hi]; congr 1 <;> ring)

theorem equals_N_when_uniform (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ) (h : ∀ i, w (c i) = N) : norm_sup w c = N := by
  apply le_antisymm
  · show (Finset.univ.sup fun i => w (c i)) ≤ N
    exact Finset.sup_le fun i _ => (h i).le
  · calc N = w (c 0) := (h 0).symm
      _ ≤ norm_sup w c := each_entry_le_max_valuation w c 0
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem main_valuation_bound_with_root_of_unity [CharZero F] (w : Valuation F Γ) (δ : F → F) {a : Fin 4 → F} {ζ : F} {X : Γ}
    (h2 : w 2 < 1) (hz : ζ ^ 8 = -1) (s : valuation_family_main_theorem.sub_equiv_inductive D a) (hO : valuation_family_main_theorem.main_conjunction_structure D w δ a ζ X)
    (hu' : ∀ i, w (a i) = norm_sup w a) :
    valuation_family_main_theorem.def_valuation_family_main_theorem_8 D w δ a ≤ pair_sup D w a ∧ pair_sup D w a ^ 2 = X ∧ w ((la D a 0 1 + la D a 2 3) ^ 2) ≤ w 2 * X := by
  obtain ⟨hc, -⟩ := valuation_bound_and_nonunit_conclusion w δ h2 hz s hO
  obtain ⟨hnR, hxi, lift_zeros_mod_nilpotent⟩ := hO
  have hnc : ¬ ∃ q, valuation_family_main_theorem.term_qmmesj w (valuation_family_main_theorem.permuted_b a ζ q) < 1 := fun ⟨q, h⟩ => hc q h
  unfold valuation_family_main_theorem.case_split_max_value at hxi
  rw [dif_neg hnR, dif_neg hnc] at hxi
  unfold valuation_family_main_theorem.case_split_companion_value at lift_zeros_mod_nilpotent
  rw [dif_neg hnR, dif_neg hnc] at lift_zeros_mod_nilpotent
  have hX2 : max (pair_sup D w a) (valuation_family_main_theorem.def_valuation_family_main_theorem_8 D w δ a) ^ 2 = X :=
    pow_injective_x two_ne_zero (by rw [← pow_mul]; exact hxi)
  obtain ⟨N, hNe⟩ : ∃ N, norm_sup w a = N := ⟨_, rfl⟩
  have hu : ∀ i, w (a i) = N := fun i => (hu' i).trans hNe
  have hN : N ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).2 (s.ne 0)
  have h0 := s.ne 0
  have h1 := s.ne 1
  have h2' := s.ne 2
  have h3 := s.ne 3
  have hwP : w (a 0 * a 1 * a 2 * a 3) = N * N * N * N := by simp only [map_mul, hu]
  have ideal_power_membership_2 : N * N * N * N ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hN hN) hN) hN
  have h_scalar_mul_bound : ∀ k, N * w (valuation_family_main_theorem.def_valuation_family_main_theorem_4 D δ (valuation_family_main_theorem.four_permutations k a)) ≤ w 2 * X := by
    intro k
    have cubic_diophantine_bound_for_helper_fn : ∀ i, w (valuation_family_main_theorem.four_permutations k a i) = N := by
      fin_cases k <;> intro i <;> fin_cases i <;> first | exact hu _ | simp [valuation_family_main_theorem.four_permutations, swap_last_two, hu]
    have hA := equals_N_when_uniform w _ N cubic_diophantine_bound_for_helper_fn
    have h := (Finset.le_sup (f := fun k => valuation_family_main_theorem.Le_one_valuation_le_one D w δ (valuation_family_main_theorem.four_permutations k a)) (Finset.mem_univ k)).trans lift_zeros_mod_nilpotent
    unfold valuation_family_main_theorem.Le_one_valuation_le_one at h
    rw [if_pos (by rw [hA]; exact cubic_diophantine_bound_for_helper_fn 0), hA] at h
    exact h
  obtain ⟨E, sorted_enumeration_tail⟩ : ∃ E, (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2)) = E := ⟨_, rfl⟩
  have hep : pair_sup D w a = E / N ^ 2 := by unfold pair_sup; rw [sorted_enumeration_tail, hNe]
  have hla : ∀ i j, w (la D a i j) ≤ pair_sup D w a := by
    intro i j
    have h_one_le_prod : w (pairwise_wronskian D a i j) ≤ E := by
      rw [← sorted_enumeration_tail]; exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2)) (Finset.mem_univ (i, j))
    unfold la
    rw [map_div₀, map_mul, hu, hu, ← pow_two, hep]
    exact (div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hN))).2 (by rw [div_mul_cancel₀ E (pow_ne_zero 2 hN)]; exact h_one_le_prod)
  have hj : ∀ k, w (a k * valuation_family_main_theorem.scaled_cross_difference D δ a k / (a 0 * a 1 * a 2 * a 3)) = valuation_family_main_theorem.extended_model D w δ a k := by
    intro k
    unfold valuation_family_main_theorem.extended_model
    rw [map_div₀, map_mul, hu, hwP, hNe, N_pow4_equals_N_times_N_cubed, mul_div_mul_left _ _ hN]
  have h_degree_bound : ∀ k, w (a k * valuation_family_main_theorem.scaled_cross_difference D δ a k / (a 0 * a 1 * a 2 * a 3)) ≤ valuation_family_main_theorem.def_valuation_family_main_theorem_8 D w δ a := fun k => by
    rw [hj]; exact Finset.le_sup (f := valuation_family_main_theorem.extended_model D w δ a) (Finset.mem_univ k)
  have hS : ∀ (k : Fin 4) (T : F), (a k * valuation_family_main_theorem.scaled_cross_difference D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T =
      valuation_family_main_theorem.def_valuation_family_main_theorem_4 D δ (valuation_family_main_theorem.four_permutations k a) * a k ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 →
      w ((a k * valuation_family_main_theorem.scaled_cross_difference D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T) ≤ w 2 * X := by
    intro k T e
    rw [e, map_div₀, map_mul, map_pow, map_pow, hu, hwP]
    refine (div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 ideal_power_membership_2))).2 ?_
    rw [y_times_N_pow9_identity]
    exact mul_le_mul' (h_scalar_mul_bound k) le_rfl
  have e0 : (a 0 * valuation_family_main_theorem.scaled_cross_difference D δ a 0 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 1 3 * la D a 2 3 =
      valuation_family_main_theorem.def_valuation_family_main_theorem_4 D δ (valuation_family_main_theorem.four_permutations 0 a) * a 0 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show valuation_family_main_theorem.def_valuation_family_main_theorem_4 D δ (valuation_family_main_theorem.four_permutations 0 a) = (valuation_family_main_theorem.scaled_cross_difference D δ a 0 ^ 2 + a 1 * a 2 * pairwise_wronskian D a 1 3 * pairwise_wronskian D a 2 3) /
      a 0 ^ 7 from rfl]
    unfold la
    first | (field_simp; ring) | field_simp
  have e1 : (a 1 * valuation_family_main_theorem.scaled_cross_difference D δ a 1 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 0 2 * la D a 3 2 =
      valuation_family_main_theorem.def_valuation_family_main_theorem_4 D δ (valuation_family_main_theorem.four_permutations 1 a) * a 1 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show valuation_family_main_theorem.def_valuation_family_main_theorem_4 D δ (valuation_family_main_theorem.four_permutations 1 a) = (valuation_family_main_theorem.scaled_cross_difference D δ (valuation_family_main_theorem.four_permutations 1 a) 0 ^ 2 +
      a 0 * a 3 * pairwise_wronskian D a 0 2 * pairwise_wronskian D a 3 2) / a 1 ^ 7 from rfl, permutation_sign_valuation_derivation_core D δ a]
    unfold la
    first | (field_simp; ring) | field_simp
  have e2 : (a 2 * valuation_family_main_theorem.scaled_cross_difference D δ a 2 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 3 1 * la D a 0 1 =
      valuation_family_main_theorem.def_valuation_family_main_theorem_4 D δ (valuation_family_main_theorem.four_permutations 2 a) * a 2 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show valuation_family_main_theorem.def_valuation_family_main_theorem_4 D δ (valuation_family_main_theorem.four_permutations 2 a) = (valuation_family_main_theorem.scaled_cross_difference D δ (valuation_family_main_theorem.four_permutations 2 a) 0 ^ 2 +
      a 3 * a 0 * pairwise_wronskian D a 3 1 * pairwise_wronskian D a 0 1) / a 2 ^ 7 from rfl, det_cyclic_shift_2_0 D δ a]
    unfold la
    first | (field_simp; ring) | field_simp
  have ratio_bilinear_derivation_difference : (a 3 * valuation_family_main_theorem.scaled_cross_difference D δ a 3 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 2 0 * la D a 1 0 =
      valuation_family_main_theorem.def_valuation_family_main_theorem_4 D δ (valuation_family_main_theorem.four_permutations 3 a) * a 3 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show valuation_family_main_theorem.def_valuation_family_main_theorem_4 D δ (valuation_family_main_theorem.four_permutations 3 a) = (valuation_family_main_theorem.scaled_cross_difference D δ (valuation_family_main_theorem.four_permutations 3 a) 0 ^ 2 +
      a 2 * a 1 * pairwise_wronskian D a 2 0 * pairwise_wronskian D a 1 0) / a 3 ^ 7 from rfl, det_cyclic_shift_3_0_sign D δ a]
    unfold la
    first | (field_simp; ring) | field_simp
  have s0 := hS 0 _ e0
  have s1 := hS 1 _ e1
  have s2 := hS 2 _ e2
  have main_theorem_chain_2_main_implication_chains := hS 3 _ ratio_bilinear_derivation_difference
  have hjs : ∀ k, w (a k * valuation_family_main_theorem.scaled_cross_difference D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 ≤ max (w 2 * X) (pair_sup D w a ^ 2) := by
    have g : ∀ (k : Fin 4) (T : F) (i j i' j' : Fin 4), T = la D a i j * la D a i' j' →
        w ((a k * valuation_family_main_theorem.scaled_cross_difference D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T) ≤ w 2 * X →
        w (a k * valuation_family_main_theorem.scaled_cross_difference D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 ≤ max (w 2 * X) (pair_sup D w a ^ 2) := by
      intro k T i j i' j' hT hs
      rw [← map_pow]
      have e : (a k * valuation_family_main_theorem.scaled_cross_difference D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 =
          ((a k * valuation_family_main_theorem.scaled_cross_difference D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T) - T := by ring
      rw [e]
      refine (w.map_sub _ _).trans (max_le_max hs ?_)
      rw [hT, map_mul, pow_two]
      exact mul_le_mul' (hla i j) (hla i' j')
    intro k
    fin_cases k
    · exact g 0 _ 1 3 2 3 rfl s0
    · exact g 1 _ 0 2 3 2 rfl s1
    · exact g 2 _ 3 1 0 1 rfl s2
    · exact g 3 _ 2 0 1 0 rfl main_theorem_chain_2_main_implication_chains
  have hjm : valuation_family_main_theorem.def_valuation_family_main_theorem_8 D w δ a ≤ pair_sup D w a := by
    by_contra hlt
    push_neg at hlt
    have witt_vector_exists_2 : X = valuation_family_main_theorem.def_valuation_family_main_theorem_8 D w δ a ^ 2 := by rw [← hX2, max_eq_right hlt.le]
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (valuation_family_main_theorem.extended_model D w δ a)
    have hk' : w (a k * valuation_family_main_theorem.scaled_cross_difference D δ a k / (a 0 * a 1 * a 2 * a 3)) = valuation_family_main_theorem.def_valuation_family_main_theorem_8 D w δ a := by
      rw [hj]; exact hk.symm
    have h_j_eq_s := hjs k
    rw [hk', ← witt_vector_exists_2] at h_j_eq_s
    have h_log_height_nonneg_3 : X ≠ 0 := by
      rw [witt_vector_exists_2]; exact pow_ne_zero 2 (ne_of_gt (lt_of_le_of_lt zero_le' hlt))
    have h_valuation_bound_10 : w 2 * X < X := by simpa using mul_lt_mul_right_valuation_derivation_core h2 h_log_height_nonneg_3
    have h_max_lt : pair_sup D w a ^ 2 < X := by rw [witt_vector_exists_2]; exact pow_lt_pow_left₀ hlt zero_le' two_ne_zero
    exact absurd h_j_eq_s (not_le.2 (max_lt h_valuation_bound_10 h_max_lt))
  have h_poly_range_eq : pair_sup D w a ^ 2 = X := by rw [← hX2, max_eq_left hjm]
  refine ⟨hjm, h_poly_range_eq, ?_⟩
  have hx : ∀ i j, la D a i j = D (a j) / a j - D (a i) / a i := fun i j => la_equals_log_derivative_diff D a (s.ne i) (s.ne j)
  have valuation_bound_14 : ∀ k, w (a k * valuation_family_main_theorem.scaled_cross_difference D δ a k / (a 0 * a 1 * a 2 * a 3)) ≤ pair_sup D w a := fun k => (h_degree_bound k).trans hjm
  have hee : pair_sup D w a * pair_sup D w a = X := by rw [← pow_two]; exact h_poly_range_eq
  set P := a 0 * a 1 * a 2 * a 3 with hP
  set ring_int_embedding := a 0 * valuation_family_main_theorem.scaled_cross_difference D δ a 0 / P with hj0
  set aeval_ring_hom_transcendence_composite_result := a 1 * valuation_family_main_theorem.scaled_cross_difference D δ a 1 / P with hj1
  set j_cusp_form_discriminant_decay := a 2 * valuation_family_main_theorem.scaled_cross_difference D δ a 2 / P with hj2
  set h_main_implication := a 3 * valuation_family_main_theorem.scaled_cross_difference D δ a 3 / P with h_coe_eq_j
  have hrel : ring_int_embedding - aeval_ring_hom_transcendence_composite_result + j_cusp_form_discriminant_decay - h_main_implication = 0 := by
    rw [hj0, hj1, hj2, h_coe_eq_j]
    linear_combination (1 / P) * alternating_sum_zero D δ a
  have log_bound : (la D a 0 1 + la D a 2 3) ^ 2 =
      (ring_int_embedding ^ 2 + la D a 1 3 * la D a 2 3) + (aeval_ring_hom_transcendence_composite_result ^ 2 + la D a 0 2 * la D a 3 2) -
      (j_cusp_form_discriminant_decay ^ 2 + la D a 3 1 * la D a 0 1) - (h_main_implication ^ 2 + la D a 2 0 * la D a 1 0) -
      2 * (ring_int_embedding * aeval_ring_hom_transcendence_composite_result - j_cusp_form_discriminant_decay * h_main_implication) + 2 * (la D a 0 1 * (la D a 0 1 - la D a 0 2 + la D a 0 3)) := by
    simp only [hx]
    linear_combination (-(ring_int_embedding - aeval_ring_hom_transcendence_composite_result - j_cusp_form_discriminant_decay + h_main_implication)) * hrel
  rw [log_bound]
  refine w.map_add_le (w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_add_le s0 s1) s2) main_theorem_chain_2_main_implication_chains) ?_) ?_
  · rw [map_mul]
    refine mul_le_mul' le_rfl ((w.map_sub_le ?_ ?_).trans hee.le)
    · rw [map_mul]; exact mul_le_mul' (valuation_bound_14 0) (valuation_bound_14 1)
    · rw [map_mul]; exact mul_le_mul' (valuation_bound_14 2) (valuation_bound_14 3)
  · rw [map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, ← hee]
    exact mul_le_mul' (hla 0 1) (w.map_add_le (w.map_sub_le (hla 0 1) (hla 0 2)) (hla 0 3))

theorem main_prop_instance : h_permutation_agree.lie_adjoint_and_bilinear_forms := by
  intro K F _ _ _ _ D w δ a ζ X h2 hz s hO hu
  exact main_valuation_bound_with_root_of_unity w δ h2 hz s hO hu

end
end bounded_height_framework.valuation_derivation_core
