import Proofs.system_transfer_height

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.valuation_height_bounds_2
open NumberField V V.height_bound_system

theorem infinite_place_bound_from_main_nonvanishing : infinite_place_bound_conditional := by
  intro hL S Λ lead hl F _ _ x v h hN hΛ w
  classical
  have h_kappa_ge_one : (1 : ℝ) ≤ (Fintype.card S.σ : ℝ) + 1 := by
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card S.σ)]
  obtain ⟨interleaved_element_construction, I, -, -, hle, hxb, hsup, hfr⟩ :=
    hL S Λ lead hl F x v h hN hΛ w.1 _ h_kappa_ge_one (place_height_bound.abs_sum_triangle_inequality S w.1)
  set c : S.σ → Fin 3 := fun t =>
    if I t ∈ Λ then 0 else if x (I t) / x (interleaved_element_construction (S.β (.inl t))) + 1 = 0 then 2 else 1 with hc
  have h_s_c_ne_zero : ∀ t, (((c t : ℕ)) : F) =
      if I t ∈ Λ then 0 else if x (I t) / x (interleaved_element_construction (S.β (.inl t))) + 1 = 0 then 2 else 1 := by
    intro t
    simp only [hc]
    split_ifs <;> simp
  have hc0 : ∀ t : S.independent_pair_structure lead, I t.1 ∈ Λ → c t.1 = 0 := fun t ht => by simp [hc, ht]
  have hu : ∀ t, S.frame_ratio lead x (interleaved_element_construction, I, c) t ≠ 0 := by
    intro t
    simp only [System.frame_ratio, h_s_c_ne_zero]
    split_ifs with h_mem_case h0
    · rw [add_zero]
      exact div_ne_zero (hΛ _ h_mem_case) (hxb t)
    · intro h2
      have : (1 : F) = 0 := by linear_combination h2 - h0
      exact one_ne_zero this
    · exact h0
  have hu3 : ∀ t : S.independent_pair_structure lead,
      (if I t.1 ∈ Λ then 1 else w.1 (S.frame_ratio lead x (interleaved_element_construction, I, c) t)) ≤ 3 := by
    intro t
    split_ifs with h_mem_case
    · norm_num
    simp only [System.frame_ratio, h_s_c_ne_zero, h_mem_case, ↓reduceIte]
    have hr : w.1 (x (I t) / x (interleaved_element_construction (S.β (.inl t)))) ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one (w.1.pos (hxb t))).mpr (hle t)
    have h2 : w.1 (2 : F) ≤ 2 := by
      calc w.1 (2 : F) = w.1 (1 + 1) := by norm_num
        _ ≤ w.1 1 + w.1 1 := w.1.add_le _ _
        _ = 2 := by rw [map_one]; norm_num
    split_ifs
    · linarith [w.1.add_le (x (I t) / x (interleaved_element_construction (S.β (.inl t)))) 2]
    · linarith [w.1.add_le (x (I t) / x (interleaved_element_construction (S.β (.inl t)))) 1, map_one w.1]
  obtain ⟨j_squared_eq_neg_one, hbound⟩ := hfr c hc0 hu
  refine ⟨(interleaved_element_construction, I, c), ⟨j_squared_eq_neg_one, hu⟩, fun I' J' hI' hJ' => ?_⟩
  have H_product_rule : ∏ t : S.independent_pair_structure lead, (if I t.1 ∈ Λ then 1 else w.1 (S.frame_ratio lead x (interleaved_element_construction, I, c) t)) ≤
      3 ^ Fintype.card S.σ := by
    calc ∏ t : S.independent_pair_structure lead, (if I t.1 ∈ Λ then 1 else w.1 (S.frame_ratio lead x (interleaved_element_construction, I, c) t))
          ≤ ∏ _t : S.independent_pair_structure lead, (3 : ℝ) :=
          Finset.prod_le_prod₀ (fun t _ => by split_ifs <;> simp) (fun t _ => hu3 t)
      _ = 3 ^ Fintype.card (S.independent_pair_structure lead) := by simp
      _ ≤ 3 ^ Fintype.card S.σ := pow_le_pow_right₀ (by norm_num) (Fintype.card_subtype_le _)
  have hP : 0 ≤ ∏ s, w.1 (x (interleaved_element_construction (S.β (.inl s)))) := Finset.prod_nonneg fun s _ => w.1.nonneg _
  have h_nonneg_expression : (0 : ℝ) ≤ ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ := by positivity
  calc w (weighted_minor_determinant Λ x v I' J') = w.1 (weighted_minor_determinant Λ x v I' J') := rfl
    _ ≤ _ := hbound I' J' hI' hJ'
    _ ≤ ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ *
        ((∏ s, w.1 (x (interleaved_element_construction (S.β (.inl s))))) * 3 ^ Fintype.card S.σ *
          w.1 (S.frame_determinant_system_frame lead x v (interleaved_element_construction, I, c))) := by
      gcongr
    _ = _ := by
      simp only [InfinitePlace.coe_apply, hsup]
      ring

end bounded_height_framework.decomposition_data_divisor_weight_renamings.valuation_height_bounds_2
