import Proofs.adelic_height_approximation

namespace bounded_height_framework.reduced_basis_valuation.Height

theorem h_lead.lead {a c : ℝ} {n₀ : ℤ} (h : ∀ n ≥ n₀, n * a ≤ c) : a ≤ 0 := by
  by_contra! ha
  obtain ⟨m, hm⟩ := exists_int_gt (c / a)
  have h1 := h (max m n₀) (le_max_right _ _)
  have h2 : (m : ℝ) ≤ (max m n₀ : ℤ) := by exact_mod_cast le_max_left _ _
  rw [div_lt_iff₀ ha] at hm
  nlinarith

theorem frame_determinant_log_bound : prop_chain_to_height_implication_chain := by
  intro mu fl coeff_lift_surjective L Ω F _ _ _ _ _ _ t ht hg C η hη c hc s hs h0
  obtain ⟨E, hE, hd, hm⟩ := coeff_lift_surjective L Ω F t ht hg C c hc s hs h0
  obtain ⟨c', n₀, hf⟩ := fl L Ω F t ht hg C η hη E hE
  have hu := (mu L Ω F t ht hg C).2.2
  rw [← sub_nonpos]
  refine h_lead.lead (n₀ := max n₀ 2) (c := c' + c * (c - 1) / 2 * C.scaled_la_minus_delta + (genus_2 Ω F - 1) * norm_of_vector (C.ν c) s -
    c * (c * (2 * genus_2 Ω F - 2)) * η) fun n hn => ?_
  have h1 := (hm n (by omega)).1
  have h2 := (hf (c + n) (by omega)).1
  simp only [sup_value, neg_zero, hu n (by omega), hu (c + n) (by omega), hd] at h1 h2
  push_cast at h1 h2
  linarith

end bounded_height_framework.reduced_basis_valuation.Height
