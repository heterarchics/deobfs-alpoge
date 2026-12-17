import Mathlib
import Proofs.cross_product_omega_span

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.S

theorem enat_bound_three_c (a b k : ℕ∞) (c : ℕ) (h1 : ¬ ((c : ℕ∞) + 1 ≤ a + b))
    (h2 : k ≤ a + b + 2 * (c : ℕ∞)) : k ≤ 3 * (c : ℕ∞) := by
  have h3 : a + b ≤ (c : ℕ∞) :=
    (ENat.lt_add_one_iff (by simp)).mp (lt_of_not_ge h1)
  calc k ≤ a + b + 2 * (c : ℕ∞) := h2
    _ ≤ (c : ℕ∞) + 2 * (c : ℕ∞) := add_le_add h3 le_rfl
    _ = 3 * (c : ℕ∞) := by ring

theorem namespace_b_main_theorem : ideal_geometry_conjectures.S.gl_final_implication := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h_intro_64 _ _ _ _ _ _ _ h_fiber_condition h_hypothesis_6 h_last_hyp ring_hom_row_transfer_2 c6_norm_bound h_pair_data
    C F _ _ _ _ _ D hD ι _ _ t P Q R h_diff_det hQR h_diff_det_hyp
  by_cases h1 : (Fintype.card ι : ℕ∞) + 1 ≤ rank_in_subset C (Set.range t) + rank_in_subset C (Set.range (append_five Q R))
  · exact Or.inl h1
  · right
    obtain ⟨K, _, _, _, t', l, s, r, transfer_structure_transfer_structure_and_integral_closure, intro_hyp, hrk, ht, hx⟩ :=
      h_intro_64 C F D hD ι t P Q R h_diff_det hQR h_diff_det_hyp
    have rank_bound_3 : rank_in_subset C (Set.univ : Set K) ≤ 3 * (Fintype.card ι : ℕ∞) :=
      enat_bound_three_c _ _ _ _ h1 hrk
    have h_deformation := h_fiber_condition C K ι t' l s r transfer_structure_transfer_structure_and_integral_closure intro_hyp
    obtain ⟨i, k, hik, θ, hθ, hu⟩ :=
      c6_norm_bound C ι (omega_comap C t' l s r) (h_hypothesis_6 C K ι t' l s r transfer_structure_transfer_structure_and_integral_closure intro_hyp) (h_last_hyp C K ι t' l s r transfer_structure_transfer_structure_and_integral_closure intro_hyp rank_bound_3)
        (ring_hom_row_transfer_2 C K ι t' l s r transfer_structure_transfer_structure_and_integral_closure intro_hyp h_deformation)
    obtain ⟨transfer_result, h_transfer_2⟩ := h_pair_data C K ι t' l s r transfer_structure_transfer_structure_and_integral_closure intro_hyp h_deformation i k hik θ hθ hu
    refine ⟨i, k, hik, ?_, (hx i k).trans h_transfer_2⟩
    rw [← ht i k]
    exact transfer_result

end ideal_geometry_conjectures.S
