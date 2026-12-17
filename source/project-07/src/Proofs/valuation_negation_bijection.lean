module
public import Proofs.bivariate_poly_density

@[expose] public section

namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main

namespace valuation_negation

theorem val_neg_on_sub (f : lie_adjoint_and_bilinear_forms) (z : ℤ × ℤ) : val (-f) z = -val f z := by
  simp [val, ev]

theorem neg_preserves_property_valuation_negation {f : lie_adjoint_and_bilinear_forms} {S : Set (ℚ × ℚ)} (h : bounded_value_set_cardinality f S) : bounded_value_set_cardinality (-f) S := by
  obtain ⟨H, δ, C, hH, hδ, hb⟩ := h
  refine ⟨H, δ, C, hH, hδ, fun N hN T hT => hb N hN T fun z hz => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hT z hz
  exact ⟨h1, h2, by simpa [val_neg_on_sub] using h3⟩

end valuation_negation

open valuation_negation in
theorem no_bijection_to_rationals_main : main_implication_chain_a_hilbert_irreducibility_main := by
  intro hW h_cond_3 h_n_ne_zero_2 bounded_degree h_coeff_zero_eq h_tl_upper_bound adjoin_le_sup f hf
  obtain ⟨hmaps, hinj, hsurj⟩ := hf
  have hInj : Function.Injective (val f) := fun a b h => hinj (Set.mem_univ a) (Set.mem_univ b) h
  have hpre : ∀ m : ℤ, ∃ z, val f z = m := fun m => by
    obtain ⟨z, -, hz⟩ := hsurj ⟨m, rfl⟩
    exact ⟨z, hz⟩
  rcases hW f with hS | hL | hT | ⟨hQ, -⟩
  · obtain ⟨L, n₀, hL⟩ := h_cond_3 f Set.univ (Or.inr rfl) hS fun n => by
      obtain ⟨z, hz⟩ := hpre n
      exact ⟨z, Set.mem_univ _, by simpa using hz⟩
    obtain ⟨L', n₁, hL'⟩ := h_cond_3 (-f) Set.univ (Or.inr rfl) (neg_preserves_property_valuation_negation hS) fun n => by
      obtain ⟨z, hz⟩ := hpre (-n)
      exact ⟨z, Set.mem_univ _, by simp [val_neg_on_sub, hz]⟩
    choose pt existence_special_eigenvector using hpre
    obtain ⟨x, y, hxy⟩ := h_n_ne_zero_2 (L ∪ L' ∪ (Finset.Ioo (-(n₁ : ℤ)) n₀).image
      fun m => (Polynomial.C ((pt m).1 : ℚ), Polynomial.C ((pt m).2 : ℚ)))
    obtain ⟨m, hm⟩ := hmaps (Set.mem_univ ((x : ℤ), (y : ℤ)))
    by_cases h0 : (n₀ : ℤ) ≤ m
    · obtain ⟨l, hl, z, -, hz, h_l_zero⟩ := hL m.toNat (by omega)
      have e : ((m.toNat : ℕ) : ℚ) = m := by
        rw [show ((m.toNat : ℕ) : ℚ) = ((m.toNat : ℤ) : ℚ) by norm_cast,
          Int.toNat_of_nonneg (by omega)]
      have obtain_decomp : z = ((x : ℤ), (y : ℤ)) := hInj (by linarith)
      subst obtain_decomp
      exact hxy l (by simp [hl]) _ (by simpa using h_l_zero)
    by_cases h1 : m ≤ -(n₁ : ℤ)
    · obtain ⟨l, hl, z, -, hz, h_l_zero⟩ := hL' (-m).toNat (by omega)
      have e : (((-m).toNat : ℕ) : ℚ) = -m := by
        rw [show (((-m).toNat : ℕ) : ℚ) = (((-m).toNat : ℤ) : ℚ) by norm_cast,
          Int.toNat_of_nonneg (by omega)]
        push_cast
        ring
      rw [val_neg_on_sub] at hz
      have obtain_decomp : z = ((x : ℤ), (y : ℤ)) := hInj (by linarith)
      subst obtain_decomp
      exact hxy l (by simp [hl]) _ (by simpa using h_l_zero)
    · have hp : pt m = ((x : ℤ), (y : ℤ)) := hInj (by rw [existence_special_eigenvector, hm])
      refine hxy _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨m, Finset.mem_Ioo.2 ⟨by omega, by omega⟩, rfl⟩)) 0 ?_
      simp [hp]
  · exact bounded_degree f Set.univ hL fun a _ b _ h => hInj h
  · obtain ⟨n, hn⟩ := adjoin_le_sup f (h_tl_upper_bound f hT)
    obtain ⟨z, hz⟩ := hpre n
    exact hn ⟨z, by simpa using hz⟩
  · exact h_coeff_zero_eq f hQ hInj

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
