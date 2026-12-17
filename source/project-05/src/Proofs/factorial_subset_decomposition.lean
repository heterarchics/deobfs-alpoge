module
public import Proofs.factorial_growth_bound_2

public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open scoped Nat

namespace prop_K_implies_transform

theorem lift_polynomial_decomposition (m : ℕ) (s : Finset ℕ) (hs : 2 ≤ s.card)
    (h_approx_bound_7 : ∀ a ∈ s, ∀ b ∈ s, b ≤ a + m) :
    ∃ D : Finset ℕ, D ⊆ Finset.range (m + 1) ∧ D.card = s.card ∧
      ∃ x ∈ s, ∏ d ∈ D, (x + d) = ∏ a ∈ s, a := by
  have kernel_nonzero : s.Nonempty := Finset.card_pos.1 (by omega)
  have exists_orthogonal_nilpotent_element : ∀ a ∈ s, s.min' kernel_nonzero ≤ a := fun a ha => s.min'_le a ha
  have hinj : Set.InjOn (fun a => a - s.min' kernel_nonzero) (s : Set ℕ) := by
    intro a ha b hb hab
    have := exists_orthogonal_nilpotent_element a ha
    have := exists_orthogonal_nilpotent_element b hb
    simp only at hab
    omega
  refine ⟨s.image (fun a => a - s.min' kernel_nonzero), ?_, Finset.card_image_of_injOn hinj,
    s.min' kernel_nonzero, s.min'_mem kernel_nonzero, ?_⟩
  · intro d hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hd
    have := h_approx_bound_7 _ (s.min'_mem kernel_nonzero) a ha
    rw [Finset.mem_range]
    omega
  · rw [Finset.prod_image hinj]
    exact Finset.prod_congr rfl fun a ha => Nat.add_sub_cancel' (exists_orthogonal_nilpotent_element a ha)

theorem factorial_product_elements_at_least_one (s : Finset ℕ) (n : ℕ) (H_product_rule : ∏ a ∈ s, a = n !) {x : ℕ}
    (hx : x ∈ s) : 1 ≤ x := by
  by_contra h0
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∏ a ∈ s, a = 0 := Finset.prod_eq_zero (i := x) hx (by omega)
  rw [H_product_rule] at house_zero_eq_zero_house_function_and_theta_polynomials
  exact (Nat.factorial_pos n).ne' house_zero_eq_zero_house_function_and_theta_polynomials

end prop_K_implies_transform

open prop_K_implies_transform in
theorem main_result_38 : prop_K_implies_transform := by
  intro K hK m n hn s hs H_product_rule
  by_contra h_integrable_5
  push Not at h_integrable_5
  obtain ⟨D, hsub, hcard, x, hx, hD⟩ := lift_polynomial_decomposition m s hs fun a ha b hb => h_integrable_5 a ha b hb
  have hle := hK m s.card hs D hsub hcard x n (factorial_product_elements_at_least_one s n H_product_rule hx) (hD.trans H_product_rule)
  have hlt : s.card < m + 2 := by
    have := Finset.card_le_card hsub
    rw [Finset.card_range, hcard] at this
    omega
  have hsum := Finset.single_le_sum (f := fun k => composite_bound_m_k m k (K (k - 1)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hlt)
  unfold sum_bound_K_m at hn
  omega

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
