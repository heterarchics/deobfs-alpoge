import Proofs.valuation_order_bounds

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)

theorem valuation_inequality_four_tuple [CharZero F] {c : Fin 4 → F} (kernel_nonzero_3 : ∀ i, c i ≠ 0) (e : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (alg_hom_result : ∀ i j, i ≠ j → pairwise_wronskian D c i j ≠ 0) (hR : valuation_family_main_theorem.def_valuation_family_main_theorem_9 D v δ c) {i j : Fin 4} (hi : i = 0 ∨ i = 1)
    (hj : j = 2 ∨ j = 3) (hmi : v (c i) = max (v (c 0)) (v (c 1))) (h_m_le_j : v (c j) = max (v (c 2)) (v (c 3))) :
    (∀ l, v (c l) * v (pairwise_wronskian D c 0 1) < v (c i) * max_valuation_of_d D v c) ∧
      v (c i) * v (pairwise_wronskian D c 2 3) < v (c j) * max_valuation_of_d D v c := by
  set E := max_valuation_of_d D v c with h_e_def
  set N := norm_sup v c with card_def_x
  have boolean_component_weight : ∀ k, v (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (kernel_nonzero_3 k)
  have hle := each_entry_le_max_valuation v c
  have hN : N ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (boolean_component_weight 0)) (hle 0))
  have valuation_bound_submodule_2 : (0 : Γ) < N := zero_lt_iff.2 hN
  have hE : E ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (alg_hom_result 0 1 (by decide))))
    (d_valuation_bounded_by_max D v c 0 1))
  have h_comap_is_maximal : N = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := max_of_four_vals v c
  have e2 : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -e
  have U : (∀ l, v (c l) * v (pairwise_wronskian D c 0 1) < v (c i) * E) ∧ v (c i) * v (pairwise_wronskian D c 2 3) < v (c j) * E ∧
      v (pairwise_wronskian D c 0 1) < E ∧ v (pairwise_wronskian D c 2 3) < E := by
    unfold valuation_family_main_theorem.def_valuation_family_main_theorem_9 at hR
    split_ifs at hR with hem
    · have h_max_eq_sup : max (v (c 0)) (v (c 1)) < N := (div_lt_one₀ valuation_bound_submodule_2).1 (by simpa [valuation_family_main_theorem.term_qmmesj] using hem)
      have h_pow_le_6 : max (v (c 2)) (v (c 3)) = N := by
        rw [h_comap_is_maximal] at h_max_eq_sup ⊢
        rcases max_choice (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) with h | h
        · rw [h] at h_max_eq_sup; exact absurd h_max_eq_sup (lt_irrefl _)
        · rw [h]
      have hbe : v (c 2 ^ 8 - c 3 ^ 8) < N ^ 8 := by
        rw [e2]
        refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_) <;> rw [map_pow] <;>
          exact pow_lt_pow_left₀ (lt_of_le_of_lt (by simp) h_max_eq_sup) zero_le (by norm_num)
      obtain ⟨p2, two_pow_le_ack_three⟩ := equal_valuations_from_eighth_power_diff v hN h_pow_le_6 hbe
      have hp := hR.1
      simp only [valuation_family_main_theorem.def_valuation_family_main_theorem_6, valuation_family_main_theorem.term_qmmesj, pair_sup, ← h_e_def, ← card_def_x] at hp
      have hp' : v (pairwise_wronskian D c 0 1) < max (v (c 0)) (v (c 1)) / N * E := by
        have := (div_lt_iff₀ (pow_pos valuation_bound_submodule_2 2)).1 hp
        rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hN)] at this
        exact this
      have mem_adjoin_inverse_eval : N * (max (v (c 0)) (v (c 1)) / N * E) = max (v (c 0)) (v (c 1)) * E := by
        rw [div_eq_mul_inv]
        calc N * (max (v (c 0)) (v (c 1)) * N⁻¹ * E) = (N * N⁻¹) * (max (v (c 0)) (v (c 1)) * E) := by ac_rfl
          _ = _ := by rw [mul_inv_cancel₀ hN, one_mul]
      have h_int_rat_pair : v (pairwise_wronskian D c 0 1) < E := lt_of_lt_of_le hp'
        (mul_le_of_le_one_left zero_le ((div_le_one₀ valuation_bound_submodule_2).2 h_max_eq_sup.le))
      have h23 : N ^ 7 * v (pairwise_wronskian D c 2 3) ≤ max (v (c 0)) (v (c 1)) ^ 7 * E := by
        have hq := congrArg v (valuation_power_identity_valuation_derivation_core D c e)
        rw [map_mul, map_pow, p2] at hq
        rw [hq]
        refine (v.map_sub _ _).trans (max_le ?_ ?_) <;> rw [map_mul, map_pow] <;>
          exact mul_le_mul' (pow_le_pow_left₀ zero_le (by simp) 7) (d_valuation_bounded_by_max D v c _ _)
      have z_sub_x_ne_zero : max (v (c 0)) (v (c 1)) ^ 8 * E < N ^ 8 * E :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_max_eq_sup zero_le (by norm_num)) (zero_lt_iff.2 hE)
      refine ⟨fun l => ?_, ?_, h_int_rat_pair, ?_⟩
      · rw [hmi]
        calc v (c l) * v (pairwise_wronskian D c 0 1) ≤ N * v (pairwise_wronskian D c 0 1) := mul_le_mul_of_nonneg_right (hle l) zero_le
          _ < N * (max (v (c 0)) (v (c 1)) / N * E) := mul_lt_mul_left_of_pos_valuation_derivation_core hN hp'
          _ = _ := mem_adjoin_inverse_eval
      · rw [hmi, h_m_le_j, h_pow_le_6]
        apply mul_lt_mul_left_cancel_strict (a := N ^ 7)
        calc N ^ 7 * (max (v (c 0)) (v (c 1)) * v (pairwise_wronskian D c 2 3))
            = max (v (c 0)) (v (c 1)) * (N ^ 7 * v (pairwise_wronskian D c 2 3)) := mul_left_comm _ _ _
          _ ≤ max (v (c 0)) (v (c 1)) * (max (v (c 0)) (v (c 1)) ^ 7 * E) := mul_le_mul_left_2 h23
          _ = max (v (c 0)) (v (c 1)) ^ 8 * E := by rw [← mul_assoc, ← pow_succ']
          _ < N ^ 8 * E := z_sub_x_ne_zero
          _ = N ^ 7 * (N * E) := by rw [pow_succ, mul_assoc]
      · apply mul_lt_mul_left_cancel_strict (a := N ^ 7)
        calc N ^ 7 * v (pairwise_wronskian D c 2 3) ≤ max (v (c 0)) (v (c 1)) ^ 7 * E := h23
          _ < N ^ 7 * E := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_max_eq_sup zero_le (by norm_num))
              (zero_lt_iff.2 hE)
    · obtain ⟨hac, hnb, hnn, -⟩ := hR
      have m_zero_one_eq_zero : max (v (c 0)) (v (c 1)) = N := le_antisymm (max_le (hle 0) (hle 1))
        ((one_le_div₀ valuation_bound_submodule_2).1 (not_lt.1 (by simpa [valuation_family_main_theorem.term_qmmesj] using hem)))
      have hA := max_valuation_invariant_under_perm v c
      have max_kronecker_eq_norm : max (v (c 2)) (v (c 3)) = N := by
        have := hac
        simp only [valuation_family_main_theorem.term_qmmesj, hA] at this
        have h' := (div_eq_one_iff_eq hN).1 this
        simpa [swap_last_two] using h'
      have hbe : v (c 0 ^ 8 - c 1 ^ 8) < N ^ 8 := by
        simp only [valuation_family_main_theorem.term_ajacic, valuation_family_main_theorem.diff_eighth_powers] at hnb
        exact (div_lt_one₀ (pow_pos valuation_bound_submodule_2 8)).1 hnb
      obtain ⟨p0, p1⟩ := equal_valuations_from_eighth_power_diff v hN m_zero_one_eq_zero hbe
      obtain ⟨p2, two_pow_le_ack_three⟩ := equal_valuations_from_eighth_power_diff v hN max_kronecker_eq_norm (by rw [e2]; exact hbe)
      simp only [cross_pair_norm, pair_sup, ← h_e_def, ← card_def_x] at hnn
      have hlt := (div_lt_div_iff_of_pos_right (pow_pos valuation_bound_submodule_2 2)).1 hnn
      have h_quadratic_identity : v (pairwise_wronskian D c 0 1) < E := lt_of_le_of_lt (le_max_left _ _) hlt
      have h_power_ineq : v (pairwise_wronskian D c 2 3) < E := lt_of_le_of_lt (le_max_right _ _) hlt
      have hci : v (c i) = N := by rw [hmi, m_zero_one_eq_zero]
      have hcj : v (c j) = N := by rw [h_m_le_j, max_kronecker_eq_norm]
      have cubic_diophantine_bound_for_helper_fn : ∀ l, v (c l) = N := fun l => by fin_cases l <;> assumption
      refine ⟨fun l => ?_, ?_, h_quadratic_identity, h_power_ineq⟩
      · rw [cubic_diophantine_bound_for_helper_fn l, hci]; exact mul_lt_mul_left_of_pos_valuation_derivation_core hN h_quadratic_identity
      · rw [hci, hcj]; exact mul_lt_mul_left_of_pos_valuation_derivation_core hN h_power_ineq
  exact ⟨U.1, U.2.1⟩

theorem discriminant_permutation (b : Fin 4 → F) (k l : Fin 4) :
    pairwise_wronskian D (swap_last_two b) k l = pairwise_wronskian D b (![2, 3, 0, 1] k) (![2, 3, 0, 1] l) := by
  fin_cases k <;> fin_cases l <;> rfl

theorem permutation_invariant_valuation_derivation_core (b : Fin 4 → F) : max_valuation_of_d D v (swap_last_two b) = max_valuation_of_d D v b := by
  apply le_antisymm
  · obtain ⟨k, l, h⟩ := max_valuation_attained_valuation_derivation_core_2 D v (swap_last_two b)
    rw [← h, discriminant_permutation]; exact d_valuation_bounded_by_max D v b _ _
  · obtain ⟨k, l, h⟩ := max_valuation_attained_valuation_derivation_core_2 D v b
    rw [← h]
    have e : ∀ m : Fin 4, ![2, 3, 0, 1] (![2, 3, 0, 1] m) = m := fun m => by fin_cases m <;> rfl
    have := d_valuation_bounded_by_max D v (swap_last_two b) (![2, 3, 0, 1] k) (![2, 3, 0, 1] l)
    rwa [discriminant_permutation, e, e] at this

theorem valuation_bounds_with_side_condition [CharZero F] {b : Fin 4 → F} (s : valuation_family_main_theorem.sub_equiv_inductive D b) (side : Bool)
    (hR : valuation_family_main_theorem.def_valuation_family_main_theorem_9 D v δ (valuation_family_main_theorem.conditional_swap side b)) :
    (∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → v (b i) = max (v (b 0)) (v (b 1)) →
      v (b j) = max (v (b 2)) (v (b 3)) → v (pairwise_wronskian D b i j) = max_valuation_of_d D v b) ∧
    max (v (b 2)) (v (b 3)) * v (pairwise_wronskian D b 0 1) < max (v (b 0)) (v (b 1)) * max_valuation_of_d D v b ∧
    max (v (b 0)) (v (b 1)) * v (pairwise_wronskian D b 2 3) < max (v (b 2)) (v (b 3)) * max_valuation_of_d D v b := by
  obtain ⟨e, kernel_nonzero_3, -, alg_hom_result⟩ := s
  have exists_weight_one : ∃ i, (i = 0 ∨ i = 1) ∧ v (b i) = max (v (b 0)) (v (b 1)) := by
    rcases max_choice (v (b 0)) (v (b 1)) with h | h
    · exact ⟨0, Or.inl rfl, h.symm⟩
    · exact ⟨1, Or.inr rfl, h.symm⟩
  have cayley_transform_exponential : ∃ j, (j = 2 ∨ j = 3) ∧ v (b j) = max (v (b 2)) (v (b 3)) := by
    rcases max_choice (v (b 2)) (v (b 3)) with h | h
    · exact ⟨2, Or.inl rfl, h.symm⟩
    · exact ⟨3, Or.inr rfl, h.symm⟩
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, coeff_sigma_fst_ne_zero⟩ := exists_weight_one
  obtain ⟨ring_int_embedding, hj0, h_kronecker_delta⟩ := cayley_transform_exponential
  cases side
  · have hs : valuation_family_main_theorem.conditional_swap false b = b := by simp [valuation_family_main_theorem.conditional_swap]
    rw [hs] at hR
    obtain ⟨independent_set_extension_defect_element, derivation_integrality⟩ := valuation_inequality_four_tuple D v δ kernel_nonzero_3 e alg_hom_result hR kernel_preservation_bounded_height_polynomials_and_eigenform_exi hj0 coeff_sigma_fst_ne_zero h_kronecker_delta
    refine ⟨fun i j hi hj hmi h_m_le_j => valuation_of_difference_key_inequality D v δ kernel_nonzero_3 e alg_hom_result hR hi hj hmi h_m_le_j, ?_, ?_⟩
    · have := independent_set_extension_defect_element ring_int_embedding; rwa [h_kronecker_delta, coeff_sigma_fst_ne_zero] at this
    · rwa [coeff_sigma_fst_ne_zero, h_kronecker_delta] at derivation_integrality
  · have hs : valuation_family_main_theorem.conditional_swap true b = swap_last_two b := by simp [valuation_family_main_theorem.conditional_swap]
    rw [hs] at hR
    have hne' : ∀ i, swap_last_two b i ≠ 0 := fun i => by fin_cases i <;> simp [swap_last_two, kernel_nonzero_3]
    have e' : swap_last_two b 0 ^ 8 + swap_last_two b 3 ^ 8 = swap_last_two b 1 ^ 8 + swap_last_two b 2 ^ 8 := by
      simp [swap_last_two]; linear_combination -e
    have h_trans_bound : ∀ i j, i ≠ j → pairwise_wronskian D (swap_last_two b) i j ≠ 0 := fun i j hij => by
      rw [discriminant_permutation]; apply alg_hom_result
      fin_cases i <;> fin_cases j <;> simp_all
    have h_poly_coeff_nonneg : swap_last_two b 0 = b 2 := rfl
    have hA1 : swap_last_two b 1 = b 3 := rfl
    have hA2 : swap_last_two b 2 = b 0 := rfl
    have coeff_map_2 : swap_last_two b 3 = b 1 := rfl
    have tr : ∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → v (b i) = max (v (b 0)) (v (b 1)) →
        v (b j) = max (v (b 2)) (v (b 3)) → v (pairwise_wronskian D b i j) = max_valuation_of_d D v b := by
      intro i j hi hj hmi h_m_le_j
      have key : ∀ i' j', (i' = 0 ∨ i' = 1) → (j' = 2 ∨ j' = 3) → swap_last_two b i' = b j → swap_last_two b j' = b i →
          pairwise_wronskian D (swap_last_two b) i' j' = -pairwise_wronskian D b i j := by
        intro i' j' hi' hj' h1 h2
        simp only [pairwise_wronskian, h1, h2]; ring
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      all_goals first
        | (have h := valuation_of_difference_key_inequality D v δ hne' e' h_trans_bound hR (i := 0) (j := 2) (Or.inl rfl) (Or.inl rfl)
              (by simpa [h_poly_coeff_nonneg, hA1] using h_m_le_j) (by simpa [hA2, coeff_map_2] using hmi)
           rw [key 0 2 (Or.inl rfl) (Or.inl rfl) rfl rfl, Valuation.map_neg, permutation_invariant_valuation_derivation_core] at h; exact h)
        | (have h := valuation_of_difference_key_inequality D v δ hne' e' h_trans_bound hR (i := 0) (j := 3) (Or.inl rfl) (Or.inr rfl)
              (by simpa [h_poly_coeff_nonneg, hA1] using h_m_le_j) (by simpa [hA2, coeff_map_2] using hmi)
           rw [key 0 3 (Or.inl rfl) (Or.inr rfl) rfl rfl, Valuation.map_neg, permutation_invariant_valuation_derivation_core] at h; exact h)
        | (have h := valuation_of_difference_key_inequality D v δ hne' e' h_trans_bound hR (i := 1) (j := 2) (Or.inr rfl) (Or.inl rfl)
              (by simpa [h_poly_coeff_nonneg, hA1] using h_m_le_j) (by simpa [hA2, coeff_map_2] using hmi)
           rw [key 1 2 (Or.inr rfl) (Or.inl rfl) rfl rfl, Valuation.map_neg, permutation_invariant_valuation_derivation_core] at h; exact h)
        | (have h := valuation_of_difference_key_inequality D v δ hne' e' h_trans_bound hR (i := 1) (j := 3) (Or.inr rfl) (Or.inr rfl)
              (by simpa [h_poly_coeff_nonneg, hA1] using h_m_le_j) (by simpa [hA2, coeff_map_2] using hmi)
           rw [key 1 3 (Or.inr rfl) (Or.inr rfl) rfl rfl, Valuation.map_neg, permutation_invariant_valuation_derivation_core] at h; exact h)
    refine ⟨tr, ?_, ?_⟩
    ·
      have model_delta_bound : ∃ i', (i' = 0 ∨ i' = 1) ∧ v (swap_last_two b i') = max (v (swap_last_two b 0)) (v (swap_last_two b 1)) := by
        rcases max_choice (v (b 2)) (v (b 3)) with h | h
        · exact ⟨0, Or.inl rfl, by simpa [h_poly_coeff_nonneg, hA1] using h.symm⟩
        · exact ⟨1, Or.inr rfl, by simpa [h_poly_coeff_nonneg, hA1] using h.symm⟩
      have h_m_eq_j : ∃ j', (j' = 2 ∨ j' = 3) ∧ v (swap_last_two b j') = max (v (swap_last_two b 2)) (v (swap_last_two b 3)) := by
        rcases max_choice (v (b 0)) (v (b 1)) with h | h
        · exact ⟨2, Or.inl rfl, by simpa [hA2, coeff_map_2] using h.symm⟩
        · exact ⟨3, Or.inr rfl, by simpa [hA2, coeff_map_2] using h.symm⟩
      obtain ⟨i', hi', h1⟩ := model_delta_bound
      obtain ⟨j', hj', h2⟩ := h_m_eq_j
      have derivation_integrality := (valuation_inequality_four_tuple D v δ hne' e' h_trans_bound hR hi' hj' h1 h2).2
      rw [h1, h2, permutation_invariant_valuation_derivation_core, discriminant_permutation] at derivation_integrality
      simpa [h_poly_coeff_nonneg, hA1, hA2, coeff_map_2] using derivation_integrality
    · have model_delta_bound : ∃ i', (i' = 0 ∨ i' = 1) ∧ v (swap_last_two b i') = max (v (swap_last_two b 0)) (v (swap_last_two b 1)) := by
        rcases max_choice (v (b 2)) (v (b 3)) with h | h
        · exact ⟨0, Or.inl rfl, by simpa [h_poly_coeff_nonneg, hA1] using h.symm⟩
        · exact ⟨1, Or.inr rfl, by simpa [h_poly_coeff_nonneg, hA1] using h.symm⟩
      have h_m_eq_j : ∃ j', (j' = 2 ∨ j' = 3) ∧ v (swap_last_two b j') = max (v (swap_last_two b 2)) (v (swap_last_two b 3)) := by
        rcases max_choice (v (b 0)) (v (b 1)) with h | h
        · exact ⟨2, Or.inl rfl, by simpa [hA2, coeff_map_2] using h.symm⟩
        · exact ⟨3, Or.inr rfl, by simpa [hA2, coeff_map_2] using h.symm⟩
      obtain ⟨i', hi', h1⟩ := model_delta_bound
      obtain ⟨j', hj', h2⟩ := h_m_eq_j
      have independent_set_extension_defect_element := (valuation_inequality_four_tuple D v δ hne' e' h_trans_bound hR hi' hj' h1 h2).1 j'
      rw [h1, h2, permutation_invariant_valuation_derivation_core, discriminant_permutation] at independent_set_extension_defect_element
      simpa [h_poly_coeff_nonneg, hA1, hA2, coeff_map_2] using independent_set_extension_defect_element

end
end bounded_height_framework.valuation_derivation_core
