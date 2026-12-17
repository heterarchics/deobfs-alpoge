module
public import Proofs.composite_bound_functions
public import Proofs.cusp_form_countability

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open modular_group_cusp_countability in
theorem arithmetic_to_orbit_bound_result : arithmetic_to_orbit_bound := by
  intro C hC h_transfer_2 valuation_bounds_3 hY hH hE W L M N f a hΔ hL hN hMN coeff_substitution hf t δ hδ hinj
  push_cast
  have valuation_compat_2 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hM : 1 ≤ M := Nat.pos_of_dvd_of_pos hMN hN
  have ha : a 1 = 1 := coeff_substitution.2.1
  have h_delta_nonneg : ∀ i, δ i ∈ Gamma0 M := fun i => gamma1_subset_gamma0 hMN (hδ i)
  have holomorphic_result := modular_parametrization_is_holomorphic hE hY hH hΔ hL hM hf coeff_substitution
  have h_elliptic_diff_eq : ∀ τ : ℍ,
      elliptic_differential (W.map (Int.castRingHom ℂ)) L (period_function a (lower_unipotent_matrix_valuation_height_bounds_5_3 N • τ)) =
      elliptic_differential (W.map (Int.castRingHom ℂ)) L (period_function a τ) := fun τ => by
    rw [j_invariant_periodic_under_scaling hE hM hMN hf τ]
  have h_sl2_property : ∀ i j, i ≠ j → ∀ ρ : SL(2, ℤ),
      {τ : ℍ | elliptic_differential (W.map (Int.castRingHom ℂ)) L (period_function a ((δ i * ρ) • τ)) =
        elliptic_differential (W.map (Int.castRingHom ℂ)) L (period_function a ((δ j * ρ) • τ))}.Countable :=
    fun i j hij ρ => equalization_set_countable hE hY hM hf ha (h_delta_nonneg i) (h_delta_nonneg j)
      (fun h => hij (hinj i j h)) ρ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have nonvanishing_log_representation : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  by_cases prime_ideal_div_tools : 5 ≤ N
  · obtain ⟨w, h_is_integral_adjoin, h_inv_in_o, h_result_7⟩ := h_transfer_2 N prime_ideal_div_tools
    obtain ⟨s, hs, h_exists_s⟩ := valuation_bounds_3 N hN
    have hbound := hC N w _ hN h_is_integral_adjoin holomorphic_result (fun τ => h_inv_in_o _ (in_gamma1 N) τ)
      h_elliptic_diff_eq (Fin t × s) (fun p => δ p.1 * p.2) ?_
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul] at hbound
      have hs' : (N : ℝ) ^ 2 ≤ 8 * s.card := by exact_mod_cast hs
      have e1 : (t : ℝ) * N ^ 2 ≤ 8 * ((t : ℝ) * s.card) := by
        have := mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
        linarith
      have key : (t : ℝ) * N ^ 2 ≤ (8 * (C : ℝ) * Real.log (2 * N)) * N ^ 2 := by linarith
      have ht := le_of_mul_le_mul_right key (by positivity)
      have := mul_nonneg valuation_compat_2 nonvanishing_log_representation
      linarith
    · rintro ⟨i, σ⟩ ⟨j, σ'⟩ kernel_nonzero
      by_cases hσ : σ = σ'
      · subst hσ
        have hij : i ≠ j := fun h => kernel_nonzero (by rw [h])
        exact (h_sl2_property i j hij σ).mono fun τ hτ => hτ.2
      · have hρ : σ.1 * (σ'.1)⁻¹ ∉ Gamma1 N ∧ -(σ.1 * (σ'.1)⁻¹) ∉ Gamma1 N := by
          constructor
          · exact fun h => hσ (Subtype.ext (h_exists_s _ σ.2 _ σ'.2 (Or.inl h)))
          · exact fun h => hσ (Subtype.ext (h_exists_s _ σ.2 _ σ'.2 (Or.inr h)))
        refine ((h_result_7 _ hρ.1 hρ.2).preimage (MulAction.injective σ'.1)).mono fun τ hτ => ?_
        have h1 := hτ.1
        simp only [mul_smul, h_inv_in_o _ (hδ i), h_inv_in_o _ (hδ j)] at h1
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        rw [mul_smul, inv_smul_smul]
        exact h1
  · have ideal_power_membership_2 : (N : ℝ) ≤ 4 := by exact_mod_cast (by omega : N ≤ 4)
    have hbound := hC N _ _ hN holomorphic_result holomorphic_result h_elliptic_diff_eq h_elliptic_diff_eq (Fin t) δ ?_
    · rw [Fintype.card_fin] at hbound
      have hsq : (N : ℝ) ^ 2 ≤ 16     := by nlinarith
      have := mul_le_mul_of_nonneg_right hsq (mul_nonneg valuation_compat_2 nonvanishing_log_representation)
      linarith
    · intro i j hij
      exact (h_sl2_property i j hij 1).mono  fun τ hτ => by simpa using hτ.1

end valuation_height_bounds_4
