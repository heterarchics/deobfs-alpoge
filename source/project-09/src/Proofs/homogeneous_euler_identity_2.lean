import Proofs.cross_product_height

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.main_theorems_and_valuation_conditions

open MvPolynomial

namespace homogeneous_polynomial_euler_identity

theorem homogeneity_of_transformed_polynomial {F : Type} [Field F] {N : ℕ} {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F}
    (hG : G.IsHomogeneous N) (p : Fin 3 × Fin 3) : (row_add_scaled Λ G p).IsHomogeneous (N - 1 + Λ.card) := by
  unfold row_add_scaled
  by_cases hc : p.1 ∈ Λ
  · have hk : (Λ.erase p.1).card = Λ.card - 1 := Finset.card_erase_of_mem hc
    have h1 : 1 ≤ Λ.card := Finset.card_pos.mpr ⟨_, hc⟩
    have e : N - 1 + Λ.card = N - 1 + 1 + (Λ.erase p.1).card := by omega
    rw [ite_eq_left hc, e]
    exact ((hG.pderiv (i := p.1)).mul (isHomogeneous_X F p.1)).mul (isHomogeneous_X_pow p.2 _)
  · rw [ite_eq_right hc, Finset.erase_eq_of_notMem hc, mul_one]
    exact (hG.pderiv (i := p.1)).mul (isHomogeneous_X_pow p.2 _)

theorem partial_derivatives_vanish_under_evaluation {F : Type} [Field F] {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F}
    {t : Fin 3 → AlgebraicClosure F} (ht : ∀ p, aeval t (row_add_scaled Λ G p) = 0) {j : Fin 3} (hj : t j ≠ 0)
    (c : Fin 3) : aeval t (pderiv c G) * (if c ∈ Λ then t c else 1) = 0 := by
  have h := ht (c, j)
  simp only [row_add_scaled, map_mul, map_pow, aeval_X] at h
  have h' := (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hj)
  split_ifs at h' ⊢ <;> simpa using h'

theorem euler_identity_homogeneous_polynomial_homogeneous_polynomial_euler_identity {F : Type} [Field F] {N : ℕ} {G : MvPolynomial (Fin 3) F} (hG : G.IsHomogeneous N)
    (t : Fin 3 → AlgebraicClosure F) : ∑ c, t c * aeval t (pderiv c G) = N * aeval t G := by
  have h := congrArg (aeval t) hG.sum_X_mul_pderiv
  simpa [map_sum, map_mul, aeval_X, map_nsmul, nsmul_eq_mul] using h

end homogeneous_polynomial_euler_identity

open homogeneous_polynomial_euler_identity in
theorem modified_derivative_homogeneity_and_nonvanishing_cross_product_height_bound_3 : homogeneous_polynomial_euler_identity := by
  intro N F _ _ Λ G hN hG hS
  refine ⟨homogeneity_of_transformed_polynomial hG, fun t ht => ?_⟩
  by_contra height_of_finite_family_nonneg
  obtain ⟨j, hj⟩ := Function.ne_iff.mp height_of_finite_family_nonneg
  have hj' : t j ≠ 0 := hj
  have boolean_component_weight := partial_derivatives_vanish_under_evaluation ht hj'
  have hsum : ∑ c, t c * aeval t (pderiv c G) = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    have h := boolean_component_weight c
    by_cases hc : c ∈ Λ
    · rw [ite_eq_left hc] at h
      rw [mul_comm]
      exact h
    · rw [ite_eq_right hc, mul_one] at h
      rw [h, mul_zero]
  have : CharZero (AlgebraicClosure F) := charZero_of_injective_algebraMap (algebraMap F _).injective
  have h_min_spec : aeval t G = 0 := by
    rw [euler_identity_homogeneous_polynomial_homogeneous_polynomial_euler_identity hG t] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr hN.ne')
  obtain ⟨c, hc0, h_reduce_poly_id⟩ := hS t height_of_finite_family_nonneg h_min_spec
  have h := boolean_component_weight c
  by_cases hc : c ∈ Λ
  · rw [ite_eq_left hc] at h
    exact (mul_ne_zero hc0 (h_reduce_poly_id hc)) h
  · rw [ite_eq_right hc, mul_one] at h
    exact hc0 h

end bounded_height_framework.decomposition_data_divisor_weight_renamings.main_theorems_and_valuation_conditions
