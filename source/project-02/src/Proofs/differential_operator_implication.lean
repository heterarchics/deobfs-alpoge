import Proofs.valuation_approximation_4
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open Module
open scoped NNReal Classical

theorem implication_chain_six_established : prop_implication_chain_6_valuation_chart_existence := by
  intro G K W L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ
  have hC := G.def_X
  have hV := hM.tocompatible_valuation_axioms
  have one_le_I1 := S.other β (S.mem_onepoint_image_iff.mp hβ)
  refine ⟨fun hg => ?_, fun s s' hs hs' => ?_⟩
  · obtain ⟨y, hy⟩ := approx hC S S.count_in_N (fun δ => δ.2.frame_K_of_other_place) fun _ => 2
    have parameter_y_at_least_one : ∀ δ ∈ S.count_in_N, δ.2.to_fin_conversion (y δ.1) = 1 := fun δ hδ => by
      have p := δ.2.valuation_uniformizer_val hC.h_val_surjective
      rcases hy δ hδ with h | h
      · rwa [sub_eq_zero.mp h]
      · rw [← add_sub_cancel δ.2.frame_K_of_other_place (y δ.1), δ.2.valuation_of_sum_dominated hC (δ.2.valuation_uniformizer_is_nonzero hC.h_val_surjective) (by omega), p]
    let y' : ∀ i, S.K i := fun i => if i = (S.H_dominates_image β).1 then 0 else y i
    have y2 : ∀ δ ∈ S.count_in_N, δ.2.upper_tail_sup 0 (y' δ.1) ∧ δ.2.val (y' δ.1) = 0 := fun δ hδ => valuation_one_implies_value_eq hC _ (by
      simp only [y', map_zero, sub_zero]
      split_ifs
      exacts [.inl rfl, .inr (parameter_y_at_least_one δ hδ).ge])
    have map_stab : ∀ δ, M.map_stab (fun _ => (1 : Ω)) (fun _ => 1) δ = 1 := fun δ => by
      rw [reduction_problem_data.map_stab, inv_one, one_smul, hV.red_one_eq_one]
    obtain ⟨a, a1, a2, a3⟩ := W.twist L Ω F t hB X b S M hM (fun _ => 1) (fun _ => 1) {(S.H_dominates_image β).1} ∅ y'
      (fun _ => one_ne_zero) (fun _ _ => ⟨rfl, by simp⟩)
      (fun γ hγ h1 h2 => S.other γ (S.mem_onepoint_image_iff.mp hγ) (h2.trans h1.symm))
      (by
        rintro _ rfl
        rw [hg, Finset.sum_eq_zero fun δ _ => by rw [map_stab, δ.2.height_one_valuation_one hC.valuation_log_index_multiplicative_height_valuation_decompositio]]
        norm_num)
      (fun δ hδ => by
        rw [map_stab, map_stab, mul_one, mul_one, (y2 δ hδ).2, (y2 _ (S.action_membership_equiv.mpr hδ)).2]
        exact ⟨(y2 δ hδ).1, rfl⟩)
      fun δ _ h => .inl (if_pos (h.resolve_right (Finset.notMem_empty δ)))
    simp only [one_smul, mul_one] at a1 a2
    have a_le_t_minus_invR_times_J_with_Q : β.2.to_fin_conversion (M.red β.1 a) = 1 := by rw [(a1 _).2, show y' β.1 = y β.1 from if_neg one_le_I1.symm, parameter_y_at_least_one β hβ]
    refine ⟨a, fun x ⟨γ, h1, h2⟩ => ?_, (hV.red_ne_zero_iff_val_eq_one (a1 _).1).mpr fun h => ?_, a_le_t_minus_invR_times_J_with_Q⟩
    · by_cases hγ : γ ∈ S.count_in_N
      exacts [a2 γ hγ x h2, a3 γ hγ (.inl h1) x h2]
    · rw [h, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at a_le_t_minus_invR_times_J_with_Q
      exact zero_ne_one a_le_t_minus_invR_times_J_with_Q
  have small : ∀ r : Ω, r ≠ 0 → b.1 r < 1 → ∃ g : F, M.v β.1 g = 1 ∧ M.v (S.H_dominates_image β).1 g = b.1 r := by
    intro r poly_f r1
    obtain ⟨-, -, x1, C0prime_lower_bound⟩ := K.coord L Ω F t hB X b S M hM β
    have n0_cubed_le_n := (valuation_pos_iff_lt_one_reduced_basis_valuation ((map_ne_zero (M.v (S.H_dominates_image β).1)).mpr fun h => by simp [h] at x1)).mp (C0prime_lower_bound hβ).1
    obtain ⟨k, hk⟩ := NNReal.exists_pow_lt_of_lt_one (pos_iff_ne_zero.mpr ((map_ne_zero b.1).mpr poly_f)) n0_cubed_le_n
    have drop_first_var_aeval : k ≠ 0 := by
      rintro rfl
      exact r1.not_gt (by simpa using hk)
    obtain ⟨ξ, rfl⟩ := hB.exists_rational_root r (Nat.pos_of_ne_zero drop_first_var_aeval)
    rw [map_pow] at hk r1
    obtain ⟨d1, -, d3⟩ := (K.clear L Ω F t hB X b S M hM β).1 ξ
      ⟨(pow_lt_one_iff drop_first_var_aeval).mp r1, fun _ => lt_of_pow_lt_pow_left₀ k zero_le hk⟩
    exact ⟨_ ^ k, by rw [map_pow, d1, one_pow], by rw [map_pow, map_pow, d3 hβ]⟩
  obtain ⟨g, g1, g2⟩ : ∃ g : F, M.v β.1 g = 1 ∧ M.v (S.H_dominates_image β).1 g = b.1 (s' / s) := by
    rcases lt_trichotomy (b.1 (s' / s)) 1 with h | h | h
    · exact small _ (div_ne_zero hs' hs) h
    · exact ⟨1, map_one _, (map_one _).trans h.symm⟩
    · obtain ⟨g, g1, g2⟩ := small (s' / s)⁻¹ (inv_ne_zero (div_ne_zero hs' hs))
        (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h)
      exact ⟨g⁻¹, by rw [map_inv₀, g1, inv_one], by rw [map_inv₀, g2, map_inv₀, inv_inv]⟩
  exact ⟨s • g, by rw [hV.val_smul_valuation_order_reduction, g1, mul_one], by rw [hV.val_smul_valuation_order_reduction, g2, ← map_mul, mul_div_cancel₀ _ hs]⟩

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
