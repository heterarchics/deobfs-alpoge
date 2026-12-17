module
public import Proofs.polynomial_reduction_system

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial

private theorem rename_castSucc_inverse {n : ℕ} (lam : Fin n → ℤ)
    (p : MvPolynomial (Fin n) ℤ) : aeval_substitution lam (rename Fin.castSucc p) = p := by
  unfold aeval_substitution
  rw [aeval_rename]
  have h : (Fin.lastCases (∑ l, C (lam l) * X l) X ∘ Fin.castSucc :
      Fin n → MvPolynomial (Fin n) ℤ) = X := by
    funext i
    simp
  rw [h, aeval_X_left_apply]

private theorem exists_uniform_bound_monotone {α : Type} (t : Finset α) (Q : ℕ → α → Prop)
    (hmono : ∀ a k k', k ≤ k' → Q k a → Q k' a) (h : ∀ a ∈ t, ∃ k, Q k a) :
    ∃ K, ∀ a ∈ t, Q K a := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert b t hb ih =>
    obtain ⟨K, hK⟩ := ih (fun c hc => h c (Finset.mem_insert_of_mem hc))
    obtain ⟨k, hk⟩ := h b (Finset.mem_insert_self b t)
    refine ⟨max K k, fun c hc => ?_⟩
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact hmono _ _ _ (le_max_right _ _) hk
    · exact hmono _ _ _ (le_max_left _ _) (hK c hc)

private theorem ideal_power_drops {R : Type} [CommSemiring R] {J : Ideal R} {x g : R}
    {k k' : ℕ} (hle : k ≤ k') (hk : x ^ k * g ∈ J) : x ^ k' * g ∈ J := by
  rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
  exact J.mul_mem_left _ hk

theorem implication_chain_three_gaussian_theta_transformations_2 : implication_chain_three_gaussian_theta_transformations_3 := by
  intro hsep hchar h_degree_cond h_t_mem_invariant n ρ opaque_composition_as_main_hypothesis hI
  classical
  obtain ⟨P, h_min_prime, h_char_poly_exists⟩ := hchar n (Ideal.ofList (ρ ++ opaque_composition_as_main_hypothesis)) hI
  have hPprime : P.IsPrime := h_min_prime.1.1
  have hIP : Ideal.ofList (ρ ++ opaque_composition_as_main_hypothesis) ≤ P := h_min_prime.1.2
  obtain ⟨s, hs⟩ := h_degree_cond n P hPprime h_char_poly_exists
  obtain ⟨σ, h_witness_72, hσ⟩ :=
    hsep (MvPolynomial (Fin n) ℤ) (Ideal.ofList (ρ ++ opaque_composition_as_main_hypothesis)) P h_min_prime
  obtain ⟨group_convolution_form, h_group_convolution, convolution_form, h_fourth_5, h_den_dvd, h_convolution_prop, -⟩ := id hs
  have h_rho_bound : ∀ f ∈ ρ, f ∈ P := fun f hf =>
    hIP (Ideal.subset_span (List.mem_append_left opaque_composition_as_main_hypothesis hf))
  obtain ⟨k, hk⟩ := exists_uniform_bound_monotone ρ.toFinset
    (fun k f => (s.leading * s.denominator) ^ k * rename Fin.castSucc f ∈
      Ideal.span s.equations)
    (fun _ _ _ hle h => ideal_power_drops hle h)
    (fun f hf => h_t_mem_invariant n P s hs f (h_rho_bound f (List.mem_toFinset.1 hf)))
  have h_aeval_in_p_3 : ∀ e ∈ s.equations, aeval_substitution s.linear_form_to_mv_polynomial e ∈ P := by
    intro e he
    rcases he with rfl | ⟨x, hx, rfl⟩
    · exact h_group_convolution
    · exact convolution_form x hx
  obtain ⟨N, hN⟩ := exists_uniform_bound_monotone
    (insert s.evaluate_polynomial (s.others.image s.side_polynomial))
    (fun N e => (σ * aeval_substitution s.linear_form_to_mv_polynomial e) ^ N ∈ Ideal.ofList (ρ ++ opaque_composition_as_main_hypothesis))
    (fun _ _ _ hle h => Ideal.pow_mem_of_pow_mem _ h hle)
    (fun e he => hσ _ (h_aeval_in_p_3 e (by simpa [reduction_data_gaussian_theta_transformations.equations] using he)))
  set M := pderiv (Fin.last n) s.evaluate_polynomial * s.denominator ^ s.others.card with hM
  set Δ := (s.leading * s.denominator) ^ (k + 1) *
    (rename Fin.castSucc σ * s.discriminant * M) with delta_def
  have hΔ : aeval_substitution s.linear_form_to_mv_polynomial Δ =
      (aeval_substitution s.linear_form_to_mv_polynomial (s.leading * s.denominator) ^ (k + 1) *
        (aeval_substitution s.linear_form_to_mv_polynomial s.discriminant * aeval_substitution s.linear_form_to_mv_polynomial M)) * σ := by
    simp only [delta_def, map_mul, map_pow, rename_castSucc_inverse]
    ring
  have hderiv : aeval_substitution s.linear_form_to_mv_polynomial (pderiv (Fin.last n) s.evaluate_polynomial) ∉ P := by
    intro h
    apply h_convolution_prop
    rw [← group_convolution_form.2.2.2.2.2.2.2, map_add, map_mul, map_mul]
    exact P.add_mem (P.mul_mem_left _ h_group_convolution) (P.mul_mem_left _ h)
  have analytic_at_zero : aeval_substitution s.linear_form_to_mv_polynomial (s.leading * s.denominator) ∉ P := by
    rw [map_mul]
    exact fun h => (hPprime.mem_or_mem h).elim h_fourth_5 h_den_dvd
  have h_weighted_norm_bound : aeval_substitution s.linear_form_to_mv_polynomial M ∉ P := by
    rw [hM, map_mul, map_pow]
    intro h
    rcases hPprime.mem_or_mem h with h | h
    · exact hderiv h
    · exact h_den_dvd (hPprime.mem_of_pow_mem _ h)
  refine ⟨s, Δ, group_convolution_form, ?_, ?_, ?_, ?_, ?_, ⟨N, ?_⟩, ?_⟩
  · exact (dvd_pow (dvd_mul_right _ _) (Nat.succ_ne_zero k)).mul_right _
  · exact (dvd_pow (dvd_mul_left _ _) (Nat.succ_ne_zero k)).mul_right _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  · intro f hf
    have h := ideal_power_drops (Nat.le_succ k) (hk f (List.mem_toFinset.2 hf))
    have hrw : Δ * rename Fin.castSucc f = (rename Fin.castSucc σ * s.discriminant * M) *
        ((s.leading * s.denominator) ^ (k + 1) * rename Fin.castSucc f) := by
      rw [delta_def]
      ring
    rw [hrw]
    exact Ideal.mul_mem_left _ _ h
  · intro e he
    have hNe := hN e (by simpa [reduction_data_gaussian_theta_transformations.equations] using he)
    have hrw : aeval_substitution s.linear_form_to_mv_polynomial Δ ^ N * aeval_substitution s.linear_form_to_mv_polynomial e ^ N =
        (aeval_substitution s.linear_form_to_mv_polynomial (s.leading * s.denominator) ^ (k + 1) *
          (aeval_substitution s.linear_form_to_mv_polynomial s.discriminant * aeval_substitution s.linear_form_to_mv_polynomial M)) ^ N *
        (σ * aeval_substitution s.linear_form_to_mv_polynomial e) ^ N := by
      rw [hΔ]
      ring
    rw [hrw]
    exact Ideal.mul_mem_left _ _ hNe
  · intro hmem
    have h := hIP hmem
    rw [hΔ] at h
    rcases hPprime.mem_or_mem h with h | h
    · rcases hPprime.mem_or_mem h with h | h
      · exact analytic_at_zero (hPprime.mem_of_pow_mem _ h)
      · rcases hPprime.mem_or_mem h with h | h
        · exact h_convolution_prop h
        · exact h_weighted_norm_bound h
    · exact h_witness_72 h

end bounded_height_framework.gaussian_theta_transformations
