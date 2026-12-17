import Proofs.eigenvalue_decomposition

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

theorem eight_hypothesis_implication_chain_b : prop_8_hypothesis_chain_b := by
  intro hS hK hP h_intro_133 hB hL hW L _ S G e ζ lam D h_det_norm_lower_bound ht_result
  obtain ⟨-, -, -, h_integrable_9, full_closure_witness, -, -⟩ := hS L S
  have hf : ∀ β ∈ S.two_element_finset, S.tail_span (S.tail_span β) = β ∧ S.tail_span β ∈ S.two_element_finset := fun β hβ =>
    have hn := (mem_filter.1 hβ).1
    have h := (full_closure_witness D.degree_parity_cond β hn).2 hβ
    ⟨(h_integrable_9 β hn h.1).2.2.1, h.2⟩
  have h_last_bound : ∀ β, 0 ≤ cross_rel S e lam β := fun β => by unfold cross_rel; positivity
  have h_cross_rel := fun p => hW L S (cross_rel S e lam) p D.degree_parity_cond fun β hβ =>
    ⟨h_last_bound β, by unfold cross_rel; rw [(hf β hβ).1, add_comm]⟩
  have h_poly_coeff_nonneg : 0 ≤ G.A e ζ := by
    unfold galois_descent_data_lattice_reduction_main.A weighted_eigenspace_rank_sum
    positivity
  by_cases hA : 2 ≤ G.A e ζ
  · exact ⟨h_cross_rel _ (.inl (by linarith)), .inl hA⟩
  obtain ⟨-, -, sigma_tendsto_at_top, quadratic_form_diagonal_entry⟩ := hP L S G e ζ lam D
  have small : ∀ i, G.stabilizer_of_fixed_point i ∨ S.d i < 5000 := fun i => by
    by_contra h
    push Not at h
    exact hA (sigma_tendsto_at_top i h.1 h.2)
  have sh := h_intro_133 L S G e ζ lam D
  obtain ⟨l1, q_times_H1_times_exp_le_H1_pi, H1_pi_plus_terms_le_exp_T, cp_log_q_times_H1_pi_le_q_times⟩ := hL L S D.degree_parity_cond D.conn
  by_cases cubic_diophantine_bound_for_helper_fn : ∃ i, ¬G.stabilizer_of_fixed_point i ∧ 0 < S.d i
  · by_cases hsome : ∃ i, G.stabilizer_of_fixed_point i ∧ 0 < S.d i
    · obtain ⟨β, hβ, h1, h2⟩ := l1 {i | G.stabilizer_of_fixed_point i} hsome cubic_diophantine_bound_for_helper_fn
      have kernel_nonzero : (S.tail_span β).1 ≠ β.1 := fun h => h1 (h ▸ h2)
      refine ⟨?_, .inr ⟨β, hβ, (sh β hβ).2.2 (fun h => (mem_filter.1 h).2.1 ((sh β hβ).2.1 h2)) (small _) (small _)⟩⟩
      rcases hB L S G e ζ lam D β hβ h1 h2 with h | ⟨g1, d1, h⟩ | ⟨h, β', hβ', e1, e2, h'⟩
      · exact h_cross_rel _ (.inr (.inr (.inl ⟨β, hβ, .inl kernel_nonzero, by linarith⟩)))
      · exact .inr ⟨β, hβ, g1, d1, by linarith⟩
      · exact h_cross_rel _ (.inr (.inr (.inr ⟨β, hβ, β', hβ', kernel_nonzero, e1, e2, by linarith⟩)))
    · have hd : ∀ i, S.d i < 5000 := fun i => (small i).elim
        (fun h => lt_of_le_of_lt (not_lt.1 fun h' => hsome ⟨i, h, h'⟩) (by norm_num)) id
      have hc := h_det_norm_lower_bound.trans (cp_log_q_times_H1_pi_le_q_times 5000 hd (le_trans (by norm_num) h_det_norm_lower_bound))
      have hc' : (10 : ℝ) ^ 20 ≤ 5000 * S.two_element_finset.card := by exact_mod_cast hc
      have hsub : G.normalized_aeval ⊆ S.two_element_finset := filter_subset _ _
      have hcard : ((S.two_element_finset \ G.normalized_aeval).card : ℝ) + G.normalized_aeval.card = S.two_element_finset.card := by
        exact_mod_cast card_sdiff_add_card_eq_card hsub
      have h_product_bound_7 : ∀ β ∈ S.two_element_finset \ G.normalized_aeval, 1 / 10 ^ 11 ≤ cross_rel S e lam β := fun β hβ =>
        (sh β (mem_sdiff.1 hβ).1).2.2 (mem_sdiff.1 hβ).2 (small _) (small _)
      have hsum := (card_nsmul_le_sum _ _ _ h_product_bound_7).trans
        (sum_le_sum_of_subset_of_nonneg sdiff_subset fun β _ _ => h_last_bound β)
      rw [nsmul_eq_mul] at hsum
      push Not at hA
      obtain ⟨β, hβ⟩ : (S.two_element_finset \ G.normalized_aeval).Nonempty := by
        rw [← card_pos, ← Nat.cast_pos (α := ℝ)]
        linarith
      exact ⟨h_cross_rel _ (.inr (.inl (by linarith))), .inr ⟨β, (mem_sdiff.1 hβ).1, h_product_bound_7 β hβ⟩⟩
  · have hfix : ∀ i, 0 < S.d i → G.stabilizer_of_fixed_point i := fun i hi => by_contra fun h => cubic_diophantine_bound_for_helper_fn ⟨i, h, hi⟩
    have hn : S.count_in_N ≠ ∅ := fun h => ht_result.elim (fun h' => h' h) fun h' =>
      h' ((hK L S G e ζ lam D).2.2.2.2.2.2.2 fun i => hfix i (q_times_H1_times_exp_le_H1_pi h i))
    obtain ⟨β, hβ, h⟩ := H1_pi_plus_terms_le_exp_T hn
    have h1 := (sh β hβ).1 (hfix _ (mem_filter.1 hβ).2) (hfix _ (mem_filter.1 (hf β hβ).2).2)
    exact ⟨h_cross_rel _ (.inr (.inr (.inl ⟨β, hβ, h.imp_right fun h => by omega, by linarith⟩))),
      .inr ⟨β, hβ, le_trans (by norm_num) h1⟩⟩

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
