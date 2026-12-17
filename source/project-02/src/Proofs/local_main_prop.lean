import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem local_main_result : loc_prop_10 := by
  intro T hb hI hT L Ω F _ _ _ _ _ _ t₀ hB X b S M hM E μ k s t hE hP
  have hC := T.extended_scheme_structure_instance.def_X
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have interleaved_element_construction := (hb L Ω F t₀ hB X b S M hM k).1
  have id := hI L Ω F t₀ hB X b S M hM
  have m_theorem := (T.rings L Ω F t₀ hB X b S M hM).2
  have sk := T.loc.skel L S
  have hS := hE.degree_parity_cond
  have en : ∀ {β}, β ∈ S.two_element_finset ↔ β ∈ S.count_in_N ∧ 0 < S.d β.1 := Finset.mem_filter
  have fa : ∀ β ∈ S.two_element_finset, S.val (S.H_dominates_image β).1 = 2 ∧ S.tail_span β ∈ S.two_element_finset := fun β h => (sk.2.2.2.2.1 hS β (en.1 h).1).2 h
  have fb := fun β h => sk.2.2.2.1 β (en.1 h).1 (fa β h).1
  have sigma_to_val_subring := fun γ => M.alg_map_mem_valuation_ideal hC hM.tocompatible_valuation_axioms γ hE.small.2.le
  have cartan_element_bracket_action := fun β (h : β ∈ E) => hT L Ω F t₀ hB X b S M hM hS β (hE.pair_to_index.1 h)
    ((hE.len β h).1.trans_lt (hE.len β h).2) k
  have sh := fun β (h : β ∈ E) => hP.short _ (fa β (hE.pair_to_index.1 h)).2 ((hE.pair_to_index.2 β (hE.pair_to_index.1 h)).mp h)
  have s_component := fun β h => cartan_element_bracket_action β h s hP.mem.1 (hP.node β (en.1 (hE.pair_to_index.1 h)).1).1 (sh β h).1 μ (hE.len β h).1
  have tt := fun β h => cartan_element_bracket_action β h t hP.mem.2.1 (hP.node β (en.1 (hE.pair_to_index.1 h)).1).2 (sh β h).2 μ (hE.len β h).1
  have fl : ∀ γ ∈ S.count_in_N, ∀ a, valid_transition X M (S.H_dominates_image γ) k s t a → valid_transition X M γ k s t a := by
    rintro γ hγ _ ⟨u, hu, v, frame_derivative_formula, rfl⟩
    rw [M.module_map_invariance] at hu frame_derivative_formula
    have m1 : (-1) ^ k ∈ M.ring hC γ := pow_mem (neg_mem (one_mem _)) _
    refine ⟨_, mul_mem m1 hu, _, mul_mem m1 frame_derivative_formula, ?_⟩
    rw [(T.loc.cond_reduced_basis_2 L Ω F t₀ hB X b S M hM γ hγ).1, neg_pow]
    ring
  have lo : ∀ β ∈ E, ∀ a, par_span_condition M β a → valid_transition X M β k s t (μ • a) := by
    rintro β hβ _ ⟨a, ha, a', ha', rfl⟩
    have n1 := (en.1 (hE.pair_to_index.1 hβ)).1
    obtain ⟨a1, m1, g1, double_poly_map, -, e1⟩ := (s_component β hβ).2
    obtain ⟨a0, implication_chain_7, g_at_base, galois_division_valuation, u0, e0⟩ := (tt β hβ).2
    obtain ⟨l1, relative_measure_of_cell_submodule⟩ := hP.long β hβ
    obtain ⟨-, -, -, -, -, choice_I2_lower_bound, choice_alpha_exponential_bound, choice_lower_bound⟩ := id β
    rw [construct_germ, e1, choice_lower_bound n1 _ m1 _ (choice_I2_lower_bound μ hE.small.2.le _ double_poly_map)] at l1
    rw [construct_germ, e0, choice_lower_bound n1 _ implication_chain_7 _ (choice_I2_lower_bound μ hE.small.2.le _ galois_division_valuation)] at relative_measure_of_cell_submodule
    have x1 := (hM.par β).2.1
    have x0 : M.red β.1 (M.par β) ≠ 0 := fun h => by simp [h, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at x1
    have v1 : M.ev β a1 ≠ 0 := by
      have poly_f : M.red β.1 a1 ≠ 0 := fun h => by simp [h, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at l1
      rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ x0 poly_f, x1] at l1
      exact (valuation_subring_data_reduced_basis_valuation.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series _ hC poly_f (hm.value β _ m1).1).mpr (by omega)
    have v0 : M.ev β a0 = 0 := (valuation_subring_data_reduced_basis_valuation.val_eq_zero_iff_nonunit _ hC (hm.value β _ implication_chain_7).1).mpr <| by
      by_cases poly_f : M.red β.1 a0 = 0
      · exact .inl poly_f
      · rw [valuation_subring_data_reduced_basis_valuation.iff_le_valuation _ (mul_ne_zero x0 poly_f), hC.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ x0 poly_f, x1] at relative_measure_of_cell_submodule
        exact .inr (by omega)
    replace m1 : a1 ∈ M.ring hC β := m1
    replace implication_chain_7 : a0 ∈ M.ring hC β := implication_chain_7
    replace double_poly_map : g1 ∈ M.ring hC β := double_poly_map
    replace galois_division_valuation : g_at_base ∈ M.ring hC β := galois_division_valuation
    have q_bracket_bound := mul_mem m1 galois_division_valuation
    have pm_identity := mul_mem implication_chain_7 (neg_mem double_poly_map)
    obtain ⟨d0, d1⟩ := ((m_theorem β).2.2.2 _ (add_mem q_bracket_bound pm_identity)).2.2.2.mp (by
      rw [(choice_alpha_exponential_bound _ q_bracket_bound _ pm_identity).1, (choice_alpha_exponential_bound _ m1 _ galois_division_valuation).2, (choice_alpha_exponential_bound _ implication_chain_7 _ (neg_mem double_poly_map)).2, v0, zero_mul, add_zero]
      exact mul_ne_zero v1 u0)
    refine ⟨_, mul_mem (sub_mem (mul_mem galois_division_valuation (mul_mem (sigma_to_val_subring β) ha)) (mul_mem implication_chain_7 ha')) d1,
      _, mul_mem (sub_mem (mul_mem m1 ha') (mul_mem double_poly_map (mul_mem (sigma_to_val_subring β) ha))) d1, ?_⟩
    rw [e1, e0, ← mul_assoc _ _ _⁻¹, ← mul_assoc _ _ _⁻¹, ← add_mul, eq_mul_inv_iff_mul_eq₀ d0]
    simp only [Algebra.smul_def]
    ring
  have single_element : ∀ γ : S.dependent_pair_type, S.d γ.1 = 0 → S.H_dominates_image γ ∉ E → ∀ a ∈ M.computable_with_exp_bound γ, valid_transition X M γ k s t (μ • a) := fun γ h h' a ha => by
    have v2 := sk.1 γ.1
    rw [h, (hS.1 _).2 h] at v2
    obtain ⟨δ, hδ⟩ := Finset.card_pos.mp (show 0 < S.val γ.1 by omega)
    obtain ⟨intermediate_field_witness, extended_derivation_on⟩ := Finset.mem_filter.mp hδ
    have one_le_I1 : S.H_dominates_image δ ∈ S.two_element_finset := en.2 ⟨S.action_membership_equiv.mpr intermediate_field_witness, (hS.2 δ intermediate_field_witness).mp (extended_derivation_on ▸ h)⟩
    obtain ⟨β, hβ, e⟩ : ∃ β ∈ E, γ.1 = (S.H_dominates_image β).1 := by
      by_cases h2 : S.H_dominates_image δ ∈ E
      · exact ⟨_, h2, by rw [S.involution_is_identity, extended_derivation_on]⟩
      · obtain ⟨f1, -, -, pair_four_eq_and⟩ := fb _ one_le_I1
        exact ⟨_, not_not.mp (mt (hE.pair_to_index.2 _ one_le_I1).mpr h2), by
          rw [(pair_four_eq_and _ (S.action_membership_equiv.mpr f1)).mpr (.inr rfl), S.involution_is_identity, extended_derivation_on]⟩
    obtain ⟨u, hu, e'⟩ := (s_component β hβ).1 γ e fun h2 => h' (by rwa [h2, S.involution_is_identity])
    exact ⟨_, (M.ring hC γ).mul_mem hu ha, 0, (M.ring hC γ).zero_mem, by rw [Algebra.smul_def, e']; ring⟩
  intro γ a ha left_kernel_of_one_minus_eps
  by_cases h1 : γ ∈ E
  · exact lo γ h1 a (left_kernel_of_one_minus_eps (.inl h1))
  by_cases h2 : S.H_dominates_image γ ∈ E
  · exact fl γ (S.action_membership_equiv.mp (en.1 (hE.pair_to_index.1 h2)).1) _ (lo _ h2 a (((id γ).1 a).mpr (left_kernel_of_one_minus_eps (.inr h2))))
  rcases (hS.1 γ.1).1.eq_or_lt with h3 | h3
  · exact single_element γ h3.symm h2 a ha
  by_cases h4 : γ ∈ S.count_in_N
  · exact fl γ h4 _ (single_element _ ((hS.2 _ (S.action_membership_equiv.mpr h4)).mpr (by rwa [S.involution_is_identity])) (by rwa [S.involution_is_identity]) a
      (by rwa [M.module_map_invariance]))
  have m := (id γ).2.2.2.2.2.1 μ hE.small.2.le a ha
  rcases hP.smooth γ h4 h3 with h | h
  · obtain ⟨d0, d1⟩ := ((m_theorem γ).2.2.2 _ ((interleaved_element_construction s).mp hP.mem.1 γ)).2.2.2.mp h
    exact ⟨_, (M.ring hC γ).mul_mem d1 m, 0, (M.ring hC γ).zero_mem, by rw [mul_inv_cancel_left₀ d0]; ring⟩
  · obtain ⟨d0, d1⟩ := ((m_theorem γ).2.2.2 _ ((interleaved_element_construction t).mp hP.mem.2.1 γ)).2.2.2.mp h
    exact ⟨0, (M.ring hC γ).zero_mem, _, (M.ring hC γ).mul_mem d1 m, by rw [mul_inv_cancel_left₀ d0]; ring⟩

end bounded_height_framework.scheme_height_bounds.Loc
