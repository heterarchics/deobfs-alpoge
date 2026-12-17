import Proofs.valuation_derivation_zeta

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

theorem valuation_ordering_and_power_bound {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F} {w : Valuation F Γ}
    {δ : F → F} {b : Fin 4 → F} {X : Γ} (h2 : w 2 < 1) (s : valuation_family_main_theorem.sub_equiv_inductive D b) (height_zero_one_bound : w (b 0) < w (b 1))
    (sum_ne_zero : w (b 0) < w (b 3)) (morphism_evaluation_at_points : valuation_family_main_theorem.exists_transformed_bound D w δ b X) (hL : w 2 * valuation_family_main_theorem.transition_coefficient_ratio D w b ^ 2 ≤ X) :
    w (b 1) < w (b 3) ∧ w 2 * w (b 3) ^ 4 ≤ w (b 1) ^ 4 := by
  obtain ⟨σ, hR, hz, hn⟩ := morphism_evaluation_at_points
  have valuation_bound_submodule : 0 < norm_sup w b := zero_lt_iff.2 (nonzero_quartic_form_under_valuation w s.ne)
  have hbe : w (b 0 ^ 8 - b 1 ^ 8) = w (b 1) ^ 8 := by
    rw [← map_pow]
    exact w.map_sub_eq_of_lt_right (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ height_zero_one_bound zero_le' (by norm_num))
  have e' : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination -s.eq
  have hem : valuation_family_main_theorem.term_qmmesj w b = w (b 1) / norm_sup w b := by rw [valuation_family_main_theorem.term_qmmesj, max_eq_right height_zero_one_bound.le]
  have hnb : valuation_family_main_theorem.term_ajacic w b = valuation_family_main_theorem.term_qmmesj w b ^ 8 := by rw [valuation_family_main_theorem.term_ajacic, valuation_family_main_theorem.diff_eighth_powers, hbe, hem, div_pow]
  have top : ∀ {M : Γ}, w (b 1) < M → w (b 2) < M → w (b 3) < M → norm_sup w b < M := fun a1 a2 a3 => by
    obtain ⟨k, hk⟩ := max_valuation_attained_valuation_derivation_core_3 w b
    rw [← hk]
    fin_cases k
    exacts [height_zero_one_bound.trans a1, a1, a2, a3]
  obtain ⟨rfl, gram_determinant_properties⟩ : σ = false ∧ valuation_family_main_theorem.term_qmmesj w b < 1 := by
    cases σ
    · refine ⟨rfl, by_contra fun z => ?_⟩
      have hR' : valuation_family_main_theorem.def_valuation_family_main_theorem_9 D w δ b := hR
      rw [valuation_family_main_theorem.def_valuation_family_main_theorem_9, if_neg z, hnb] at hR'
      exact z ((pow_lt_one_iff_of_nonneg zero_le' (by norm_num)).1 hR'.2.1)
    · exfalso
      have hR' : valuation_family_main_theorem.def_valuation_family_main_theorem_9 D w δ (swap_last_two b) := hR
      by_cases z : valuation_family_main_theorem.term_qmmesj w (swap_last_two b) < 1
      · have z' : max (w (b 2)) (w (b 3)) / norm_sup w (swap_last_two b) < 1 := z
        rw [max_valuation_invariant_under_perm, div_lt_one₀ valuation_bound_submodule, max_lt_iff] at z'
        have := valuation_sum_eighth_powers_bound w (sum_ne_zero.trans z'.2) z'.2 z'.1
        rw [show b 0 ^ 8 + b 3 ^ 8 - b 2 ^ 8 = b 1 ^ 8 by linear_combination s.eq] at this
        exact (top (valuation_eighth_power_implies_lt w this) z'.1 z'.2).false
      · rw [valuation_family_main_theorem.def_valuation_family_main_theorem_9, if_neg z] at hR'
        have a1 : max (w (b 0)) (w (b 1)) / norm_sup w (swap_last_two (swap_last_two b)) = 1 := hR'.1
        have a2 : w (b 2 ^ 8 - b 3 ^ 8) / norm_sup w (swap_last_two b) ^ 8 < 1 := hR'.2.1
        rw [max_valuation_invariant_under_perm, max_valuation_invariant_under_perm, max_eq_right height_zero_one_bound.le] at a1
        rw [max_valuation_invariant_under_perm, e', hbe, ← div_pow, a1, one_pow] at a2
        exact a2.false
  replace hz : valuation_family_main_theorem.def_valuation_family_main_theorem_10 D w δ b = X ^ 2 := hz
  replace hn : valuation_family_main_theorem.conditional_bound_or_sup D w δ b ≤ w 2 * X := hn
  have g23_has_valuation_one : w (b 1) < norm_sup w b := by rwa [hem, div_lt_one₀ valuation_bound_submodule] at gram_determinant_properties
  have matrix_offdiag_right : max (w (b 2)) (w (b 3)) = norm_sup w b := le_antisymm (max_le (each_entry_le_max_valuation _ _ _) (each_entry_le_max_valuation _ _ _))
    (le_of_not_gt fun z => (top g23_has_valuation_one ((le_max_left _ _).trans_lt z) ((le_max_right _ _).trans_lt z)).false)
  obtain ⟨product_le_exponential, card_le_two_pow_threshold⟩ := equal_valuations_from_eighth_power_diff w valuation_bound_submodule.ne' matrix_offdiag_right (by rw [e', hbe]; exact pow_lt_pow_left₀ g23_has_valuation_one zero_le' (by norm_num))
  have M0 : 0 < valuation_family_main_theorem.term_qmmesj w b := by
    rw [hem]; exact zero_lt_iff.2 (div_ne_zero (w.ne_zero_iff.2 (s.ne 1)) valuation_bound_submodule.ne')
  have schwarz_lemma_monotonicity : 0 < pair_sup D w b := zero_lt_iff.2 (nonzero_under_condition_valuation_derivation_core_2 w s)
  have homogeneous_submodule_as_span : valuation_family_main_theorem.transition_coefficient_ratio D w b = pair_sup D w b / valuation_family_main_theorem.term_qmmesj w b := by
    rw [valuation_family_main_theorem.transition_coefficient_ratio, min_pair_ratio, matrix_offdiag_right, max_eq_right height_zero_one_bound.le, min_eq_left g23_has_valuation_one.le, hem]
  have h23 : w (pairwise_wronskian D b 2 3) / norm_sup w b ^ 2 ≤ valuation_family_main_theorem.term_qmmesj w b ^ 7 * pair_sup D w b := by
    have l : ∀ i, w (b i) ≤ w (b 1) → w (b i ^ 7 * pairwise_wronskian D b i 3) ≤
        w (b 1) ^ 7 * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2) := fun i h => by
      rw [map_mul, map_pow]
      exact mul_le_mul' (pow_le_pow_left' h 7)
        (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2)) (Finset.mem_univ (i, 3)))
    have := w.map_sub_le (l 0 height_zero_one_bound.le) (l 1 le_rfl)
    rw [← wronskian_identity_char_zero D b s.eq, map_mul, map_pow, product_le_exponential, ← le_div_iff₀' (pow_pos valuation_bound_submodule 7)] at this
    rw [hem, pair_sup, div_pow, ← mul_div_assoc, div_mul_eq_mul_div, div_eq_mul_inv _ (norm_sup w b ^ 2),
      div_eq_mul_inv _ (norm_sup w b ^ 2)]
    exact mul_le_mul' this le_rfl
  have hnn : derivation_valuation_complex.cross_pair_norm D w b = max (valuation_family_main_theorem.def_valuation_family_main_theorem_6 D w b) (w (pairwise_wronskian D b 2 3) / norm_sup w b ^ 2) := by
    rw [derivation_valuation_complex.cross_pair_norm, valuation_family_main_theorem.def_valuation_family_main_theorem_6, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, max_mul]
  have p0 := instance_valuation_derivation_core_2 K F D w δ b X h2 s gram_determinant_properties
  have torsion_setup_w_four_eq_zero : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  rw [valuation_family_main_theorem.conditional_bound_or_sup, hz] at hn
  rw [valuation_family_main_theorem.def_valuation_family_main_theorem_10, valuation_family_main_theorem.term_hjnnub, hnb, if_neg (lt_irrefl _), max_eq_left zero_le',
    max_eq_left (mul_le_of_le_one_left' torsion_setup_w_four_eq_zero)] at hz
  rw [homogeneous_submodule_as_span] at hL
  rw [card_le_two_pow_threshold, ← le_div_iff₀ (pow_pos valuation_bound_submodule 4), ← div_pow, ← hem]
  refine ⟨g23_has_valuation_one, ?_⟩
  generalize valuation_family_main_theorem.term_qmmesj w b = M at *
  generalize pair_sup D w b = E at *
  have q0 : 0 < (M * E) ^ 2 := pow_pos (mul_pos M0 schwarz_lemma_monotonicity) 2
  rw [show E ^ 4 * (M ^ 8) ^ 2 / (M ^ 4 * M ^ 8) = ((M * E) ^ 2) ^ 2 by
    rw [div_eq_iff (mul_pos (pow_pos M0 4) (pow_pos M0 8)).ne']
    simp only [← pow_mul, mul_pow, ← pow_add]
    rw [mul_comm (M ^ _) (E ^ _), mul_assoc, ← pow_add]] at hz
  have sq : ∀ {x y : Γ}, x ^ 2 ≤ y ^ 2 ↔ x ≤ y := pow_le_pow_iff_left₀ zero_le' zero_le' two_ne_zero
  have c1 := sq.1 ((le_max_right _ _).trans hz.le)
  have matrix_divisibility_implies_subspace_preservation := sq.1 ((le_max_left _ _).trans hz.le)
  rw [if_neg fun z => (c1.trans (sq.1 z)).not_gt (mul_lt_of_lt_one_left q0 h2)] at hn
  rw [hnn, max_mul, max_le_iff] at matrix_divisibility_implies_subspace_preservation
  have four_element_fin_vector := (p0 c1 matrix_divisibility_implies_subspace_preservation.1 (hn.trans_lt (mul_lt_of_lt_one_left (q0.trans_le c1) h2))).2
  have shifted_cl_index : w (pairwise_wronskian D b 2 3) / norm_sup w b ^ 2 * E < X := ((mul_le_mul' h23 le_rfl).trans_lt (by
    rw [show M ^ 7 * E * E = M ^ 5 * (M * E) ^ 2 by
      rw [mul_pow, ← mul_assoc, ← pow_add, mul_assoc, ← pow_two]]
    exact mul_lt_of_lt_one_left q0 (pow_lt_one₀ zero_le' gram_determinant_properties (by norm_num)))).trans_le c1
  have main_result_24 : X ≤ (M * E) ^ 2 := by
    rcases le_max_iff.1 hz.ge with z | z
    · rw [sq, hnn, max_mul] at z; exact (z.not_gt (max_lt four_element_fin_vector shifted_cl_index)).elim
    · exact sq.1 z
  have main_classification_result := hL.trans main_result_24
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos M0 2), mul_pow, mul_right_comm, ← pow_add] at main_classification_result
  exact le_of_mul_le_mul_right main_classification_result (pow_pos schwarz_lemma_monotonicity 2)

end bounded_height_framework.valuation_derivation_core
