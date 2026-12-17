import Proofs.system_transfer_height

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.valuation_height_bounds_2
open elimination_height_bounds NumberField Height MvPolynomial Module V V.height_bound_system Finset

private theorem finite_place_add_one_eq_one {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {a : F}
    (ha : w a < 1) : w (a + 1) = 1 := by
  apply le_antisymm
  · exact (FinitePlace.add_le w _ _).trans (max_le ha.le (by simp))
  · by_contra h2
    push_neg at h2
    have h3 : w (1 : F) ≤ max (w (a + 1)) (w (-a)) := by
      have := FinitePlace.add_le w (a + 1) (-a)
      simpa using this
    rw [map_one, map_neg_eq_map] at h3
    have := max_lt h2 ha
    linarith

open Classical in
theorem main_finite_place_bound_result : finite_place_bound_conditional := by
  intro hLP S Λ lead hl F _ _ x v h hN hΛ w
  obtain ⟨interleaved_element_construction, I, hI, hbl, hle, hxb, hsup, hfr⟩ := hLP S Λ lead hl F x v h hN hΛ w.1 1 le_rfl
    (fun f m hm hf => by rw [one_mul]; exact place_height_bound.finite_place_sum_le_bound w univ f m hm hf)
  set c : S.σ → Fin 3 := fun t =>
    if I t ∈ Λ then 0 else if w (x (I t) / x (interleaved_element_construction (S.β (.inl t)))) = 1 then 0 else 1 with hc
  have h_s_c_ne_zero : ∀ t, (((c t : ℕ)) : F) =
      if I t ∈ Λ then 0 else if w (x (I t) / x (interleaved_element_construction (S.β (.inl t)))) = 1 then 0 else 1 := by
    intro t
    simp only [hc]
    split_ifs <;> simp
  have hr : ∀ t, w (x (I t) / x (interleaved_element_construction (S.β (.inl t)))) ≤ 1 := fun t => by
    rw [map_div₀]
    exact (div_le_one (w.1.pos (hxb t))).mpr (hle t)
  have hout : ∀ t : S.independent_pair_structure lead, I t.1 ∉ Λ → w (S.frame_ratio lead x (interleaved_element_construction, I, c) t) = 1 := by
    intro t ht
    simp only [System.frame_ratio, h_s_c_ne_zero, if_neg ht]
    split_ifs with h1
    · simpa using h1
    · exact finite_place_add_one_eq_one w (lt_of_le_of_ne (hr t.1) h1)
  have opaque_X_property_from_group_data : ∀ t : S.independent_pair_structure lead, I t.1 ∈ Λ →
      S.frame_ratio lead x (interleaved_element_construction, I, c) t = x (I t.1) / x (interleaved_element_construction (S.β (.inl t.1))) := by
    intro t ht
    simp only [System.frame_ratio, h_s_c_ne_zero, if_pos ht]
    simp
  have hu : ∀ t, S.frame_ratio lead x (interleaved_element_construction, I, c) t ≠ 0 := by
    intro t
    by_cases ht : I t.1 ∈ Λ
    · rw [opaque_X_property_from_group_data t ht]
      exact div_ne_zero (hΛ _ ht) (hxb t.1)
    · intro h0
      have := hout t ht
      rw [h0, map_zero] at this
      exact zero_ne_one this
  have hc0 : ∀ t : S.independent_pair_structure lead, I t.1 ∈ Λ → c t.1 = 0 := fun t ht => by simp [hc, ht]
  obtain ⟨j_squared_eq_neg_one, hbound⟩ := hfr c hc0 hu
  refine ⟨(interleaved_element_construction, I, c), ⟨j_squared_eq_neg_one, hu⟩, ?_, fun I' J' hI' hJ' => ?_⟩
  · rintro ⟨t, ht⟩
    by_cases h_mem_case : I t.1 ∈ Λ
    · refine ⟨I t.1, h_mem_case, interleaved_element_construction (S.β (.inl t.1)), (hbl t.1).trans (hI t.1).symm, ?_⟩
      rw [opaque_X_property_from_group_data t h_mem_case] at ht
      have hlt := lt_of_le_of_ne (hr t.1) ht
      rw [map_div₀] at hlt
      exact (div_lt_one (w.1.pos (hxb t.1))).mp hlt
    · exact absurd (hout t h_mem_case) ht
  · have hU : (∏ t : S.independent_pair_structure lead, if I t.1 ∈ Λ then 1 else w.1 (S.frame_ratio lead x (interleaved_element_construction, I, c) t)) = 1 :=
      Finset.prod_eq_one fun t _ => by
        split_ifs with ht
        · rfl
        · exact hout t ht
    calc w (weighted_minor_determinant Λ x v I' J') = w.1 (weighted_minor_determinant Λ x v I' J') := rfl
      _ ≤ _ := hbound I' J' hI' hJ'
      _ = _ := by
        rw [hU]
        simp only [FinitePlace.coe_apply, hsup, one_pow, one_mul, mul_one]

end bounded_height_framework.decomposition_data_divisor_weight_renamings.valuation_height_bounds_2
