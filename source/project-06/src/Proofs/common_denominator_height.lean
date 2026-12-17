import Proofs.height_triangle_bounds

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Polynomial bounded_height_framework.D

variable {F : Type} [Field F] [NumberField F]

theorem exists_common_denominator_algebraic_number_theory_minkowski (hb : height_discriminant_bounds) (G : (analytic_growth_bounds F)[X]) (α β : F) (lam : analytic_growth_bounds F) :
    ∃ m : 𝓞 F, m ≠ 0 ∧ bounded_height_framework.height_bound_monomial_system.log_house m ≤ problem_complexity_measure G α β lam + 2 * height_bound_constant_def F ∧
      (∀ i e, ∃ y : 𝓞 F, (y : F) = m * (G.coeff i).coeff e ∧
        bounded_height_framework.height_bound_monomial_system.log_house y ≤ problem_complexity_measure G α β lam + 2 * height_bound_constant_def F) ∧
      (∀ e, ∃ y : 𝓞 F, (y : F) = m * lam.coeff e ∧ bounded_height_framework.height_bound_monomial_system.log_house y ≤ problem_complexity_measure G α β lam + 2 * height_bound_constant_def F) ∧
      (∃ y : 𝓞 F, (y : F) = m * α ∧ bounded_height_framework.height_bound_monomial_system.log_house y ≤ problem_complexity_measure G α β lam + 2 * height_bound_constant_def F) ∧
      (∃ y : 𝓞 F, (y : F) = m * β ∧ bounded_height_framework.height_bound_monomial_system.log_house y ≤ problem_complexity_measure G α β lam + 2 * height_bound_constant_def F) := by
  classical
  set B := problem_complexity_measure G α β lam + 2 * height_bound_constant_def F with b_def
  have hB0 : 0 ≤ B := by
    have := nonneg_algebraic_number_theory_minkowski_7 G α β lam
    have := field_lower_bound (F := F)
    linarith
  let x : ((Σ _ : ℕ, Fin 2 →₀ ℕ) ⊕ ((Fin 2 →₀ ℕ) ⊕ Fin 2)) → F :=
    Sum.elim (fun p => (G.coeff p.1).coeff p.2) (Sum.elim lam.coeff ![α, β])
  let s := (G.support.sigma fun i => (G.coeff i).support).disjSum (lam.support.disjSum (Finset.univ : Finset (Fin 2)))
  have hsum : ∑ k ∈ s, diophantine_approximation_height_bounds.ht (x k) = problem_complexity_measure G α β lam := by
    simp only [s, x, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, Finset.sum_sigma, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    unfold problem_complexity_measure polynomial_in_X_height height_of_mv_polynomial
    ring
  obtain ⟨m, y, hm0, hml, hy⟩ := hb F _ s x
  rw [hsum] at hml hy
  have h0 : bounded_height_framework.height_bound_monomial_system.log_house (0 : 𝓞 F) = 0 := by
    simp [bounded_height_framework.height_bound_monomial_system.log_house, bounded_height_framework.D.approximation_condition_weighted_triple_approximation.house_zero_height_and_house_sum_bounds]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ z : F, z = 0 → ∃ y : 𝓞 F, (y : F) = m * z ∧ bounded_height_framework.height_bound_monomial_system.log_house y ≤ B := fun z hz =>
    ⟨0, by rw [hz, mul_zero]; rfl, by rw [h0]; exact hB0⟩
  refine ⟨m, hm0, hml, fun i e => ?_, fun e => ?_, ?_, ?_⟩
  · by_cases hmem : (⟨i, e⟩ : Σ _ : ℕ, Fin 2 →₀ ℕ) ∈ G.support.sigma fun i => (G.coeff i).support
    · exact ⟨y (Sum.inl ⟨i, e⟩), hy _ (Finset.inl_mem_disjSum.2 hmem)⟩
    · refine house_zero_eq_zero_house_function_and_theta_polynomials _ ?_
      simp only [Finset.mem_sigma, Polynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_and_or,
        not_not] at hmem
      rcases hmem with h | h
      · rw [h]; rfl
      · exact h
  · by_cases hmem : e ∈ lam.support
    · exact ⟨y (Sum.inr (Sum.inl e)), hy _ (Finset.inr_mem_disjSum.2 (Finset.inl_mem_disjSum.2 hmem))⟩
    · exact house_zero_eq_zero_house_function_and_theta_polynomials _ (by rwa [MvPolynomial.mem_support_iff, not_not] at hmem)
  · exact ⟨y (Sum.inr (Sum.inr 0)), hy _ (Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.2 (Finset.mem_univ _)))⟩
  · exact ⟨y (Sum.inr (Sum.inr 1)), hy _ (Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.2 (Finset.mem_univ _)))⟩

end bounded_height_framework.algebraic_number_theory_minkowski
