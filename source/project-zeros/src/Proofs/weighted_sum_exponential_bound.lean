module

public import Proofs.weighted_grid_sum_defs

@[expose] public section

namespace spectral_character_approximation.bump_function_integral_bounds.weighted_sum_exponential_bounds

open MeasureTheory

theorem weighted_sum_lower_bound_weighted_sum_exponential_bounds {η β a Δ : ℝ} (hη : 0 < η) (h_vanishing : η ≤ β) (h_beta_le_delta : 4 * β ≤ Δ)
    (hΔ : Δ ≤ 1) (ha : 0 ≤ a) {ψ : ℕ → ℝ} (psi_zero_eq : ∀ k, 0 ≤ ψ k)
    (h_vanish_3 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) (u : ℝ) (hu1 : a + β ≤ u) (hu2 : u ≤ a + Δ - β - η) :
    (1 - β) * partial_sum_up_to_beta η β ψ ≤ weighted_exp_sum_over_grid η β a Δ ψ u := by
  have beta_ne_zero : 0 < β := lt_of_lt_of_le hη h_vanishing
  have hu0 : 0 ≤ u := by linarith
  set m := ⌊u / η⌋₊ with hm
  have hm1 : (m : ℝ) * η ≤ u := by
    have h := Nat.floor_le (div_nonneg hu0 hη.le)
    rw [← hm] at h
    calc (m : ℝ) * η ≤ u / η * η := mul_le_mul_of_nonneg_right h hη.le
      _ = u := div_mul_cancel₀ u hη.ne'
  have exponential_inverse_for_level_two : u < ((m : ℝ) + 1) * η := by
    have h := Nat.lt_floor_add_one (u / η)
    rw [← hm] at h
    calc u = u / η * η := (div_mul_cancel₀ u hη.ne').symm
      _ < ((m : ℝ) + 1) * η := mul_lt_mul_of_pos_right h hη
  set K := (Finset.range (⌊β / η⌋₊ + 1)).filter (fun k => ψ k ≠ 0) with hK
  have h_field_le : ∀ k ∈ K, ((k : ℝ) + 1) * η ≤ β := by
    intro k hk
    have hk' := (Finset.mem_filter.1 hk).2
    by_contra h
    exact hk' (h_vanish_3 k (lt_of_not_ge h))
  have final_assembly_result : ∀ k ∈ K, k < m := by
    intro k hk
    have h1 : ((k : ℝ) + 1) * η < ((m : ℝ) + 1) * η := by linarith [h_field_le k hk]
    have h2 := lt_of_mul_lt_mul_right h1 hη.le
    have h3 : (k : ℝ) < m := by linarith
    exact_mod_cast h3
  have hcast : ∀ k ∈ K, ((m - k : ℕ) : ℝ) = m - k := fun k hk => Nat.cast_sub (final_assembly_result k hk).le
  have ideal_restriction_norm_bound : ∀ k ∈ K, (k : ℝ) * η ≤ u - ((m - k : ℕ) : ℝ) * η := by
    intro k hk
    rw [hcast k hk]
    have : ((m : ℝ) - k) * η = m * η - k * η := by ring
    linarith
  have bound_monotone_exponent : ∀ k ∈ K, u - ((m - k : ℕ) : ℝ) * η < ((k : ℝ) + 1) * η := by
    intro k hk
    rw [hcast k hk]
    have : ((m : ℝ) - k) * η = m * η - k * η := by ring
    have : ((m : ℝ) + 1) * η = m * η + η := by ring
    have : ((k : ℝ) + 1) * η = k * η + η := by ring
    linarith
  have hcol : ∀ k ∈ K, stepped_function_value η ψ (m - k) u = ψ k := by
    intro k hk
    have transition_matrix_existence : (0 : ℝ) ≤ (k : ℝ) * η := mul_nonneg (Nat.cast_nonneg k) hη.le
    unfold stepped_function_value
    rw [if_pos (by linarith [ideal_restriction_norm_bound k hk])]
    congr 1
    rw [Nat.floor_eq_iff (div_nonneg (by linarith [ideal_restriction_norm_bound k hk]) hη.le), le_div_iff₀ hη,
      div_lt_iff₀ hη]
    exact ⟨ideal_restriction_norm_bound k hk, bound_monotone_exponent k hk⟩
  have hmem : ∀ k ∈ K, m - k ∈ finset_grid_indices η β a Δ := by
    intro k hk
    have h_choice_4 : ((m - k : ℕ) : ℝ) * η ≤ u := by
      have := ideal_restriction_norm_bound k hk
      have : (0 : ℝ) ≤ (k : ℝ) * η := mul_nonneg (Nat.cast_nonneg k) hη.le
      linarith
    unfold finset_grid_indices
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_, by linarith⟩
    · have h1 : m ≤ ⌊(a + Δ) / η⌋₊ :=
        Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hη.le)
      have h2 := Nat.floor_le_ceil ((a + Δ) / η)
      omega
    · linarith [bound_monotone_exponent k hk, h_field_le k hk]
  have hinj : Set.InjOn (fun k => m - k) (K : Set ℕ) := by
    intro ceiling_quotient_formula from_membership degree_formula_local_embedding_approximation transfer_prop_a h
    have := final_assembly_result ceiling_quotient_formula from_membership
    have := final_assembly_result degree_formula_local_embedding_approximation transfer_prop_a
    simp only at h
    omega
  have hsub : K.image (fun k => m - k) ⊆ finset_grid_indices η β a Δ := by
    intro s hs
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hs
    exact hmem k hk
  have house_nonneg_house_function_and_theta_polynomials : ∀ s ∈ finset_grid_indices η β a Δ, s ∉ K.image (fun k => m - k) →
      0 ≤ Real.exp ((s : ℝ) * η / 2) * stepped_function_value η ψ s u := by
    intro s _ _
    refine mul_nonneg (Real.exp_pos _).le ?_
    unfold stepped_function_value
    split_ifs
    · exact psi_zero_eq _
    · exact le_rfl
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub house_nonneg_house_function_and_theta_polynomials
  rw [Finset.sum_image hinj] at hsum
  have h_pos_zero_two : partial_sum_up_to_beta η β ψ = ∑ k ∈ K, ψ k := by
    rw [partial_sum_up_to_beta, hK, Finset.sum_filter_ne_zero]
  unfold weighted_exp_sum_over_grid
  calc (1 - β) * partial_sum_up_to_beta η β ψ = ∑ k ∈ K, (1 - β) * ψ k := by rw [h_pos_zero_two, Finset.mul_sum]
    _ ≤ ∑ k ∈ K, Real.exp (-(u / 2)) *
          (Real.exp (((m - k : ℕ) : ℝ) * η / 2) * stepped_function_value η ψ (m - k) u) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [hcol k hk, ← mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_right ?_ (psi_zero_eq k)
        have h1 := Real.add_one_le_exp (-(u / 2) + ((m - k : ℕ) : ℝ) * η / 2)
        have h2 := bound_monotone_exponent k hk
        have h3 := h_field_le k hk
        linarith
    _ = Real.exp (-(u / 2)) * ∑ k ∈ K,
          Real.exp (((m - k : ℕ) : ℝ) * η / 2) * stepped_function_value η ψ (m - k) u := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (-(u / 2)) * ∑ s ∈ finset_grid_indices η β a Δ,
          Real.exp ((s : ℝ) * η / 2) * stepped_function_value η ψ s u :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le

end spectral_character_approximation.bump_function_integral_bounds.weighted_sum_exponential_bounds
