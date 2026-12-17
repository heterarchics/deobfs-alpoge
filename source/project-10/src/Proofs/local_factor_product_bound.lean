module
public import Proofs.multiplicative_function_conjectures

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd Filter

private lemma local_factor_one_le_for_non_special_primes (h_main_4 : series_convergence_property) (f : ℕ → ℤ → ℤ → ℕ) (p : Nat.Primes)
    (h2 : (p : ℕ) ≠ 2) (h3 : (p : ℕ) ≠ 3) : 1 ≤ local_factor_weierstrass_curve_modular_arithmetic f p := by
  have h5 : 5 ≤ (p : ℕ) := p.2.five_le_of_ne_two_of_ne_three h2 h3
  rw [local_factor_weierstrass_curve_modular_arithmetic, ite_eq_right (by omega)]
  exact (h_main_4 p h5).2.2

private lemma product_bound_over_primes (h_main_4 : series_convergence_property) (h_integrality : prop_small_prime_sum_bound)
    (f : ℕ → ℤ → ℤ → ℕ) (two three : Nat.Primes) (h2 : (two : ℕ) = 2) (h3 : (three : ℕ) = 3)
    (s : Finset Nat.Primes) (hs : {two, three} ⊆ s) :
    total_density_at_p f 2 * total_density_at_p f 3 ≤ ∏ p ∈ s, local_factor_weierstrass_curve_modular_arithmetic f p := by
  have h_prod_bound : 1 ≤ ∏ p ∈ s \ {two, three}, local_factor_weierstrass_curve_modular_arithmetic f p := by
    refine Finset.one_le_prod₀ fun p hp => ?_
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    exact local_factor_one_le_for_non_special_primes h_main_4 f p (fun h => hp.2.1 (Subtype.ext (h.trans h2.symm)))
      (fun h => hp.2.2 (Subtype.ext (h.trans h3.symm)))
  have kernel_nonzero : two ≠ three := ne_of_apply_ne (fun p : Nat.Primes => (p : ℕ)) (by omega)
  rw [← Finset.prod_sdiff hs, Finset.prod_pair kernel_nonzero, h2, h3, local_factor_weierstrass_curve_modular_arithmetic, local_factor_weierstrass_curve_modular_arithmetic,
    ite_eq_left (by norm_num), ite_eq_left (by norm_num)]
  have exists_lift_with_decomposition := (h_integrality f 2 (Or.inl rfl)).2.1
  have h_decomp_3 := (h_integrality f 3 (Or.inr rfl)).2.1
  exact le_mul_of_one_le_left (mul_pos exists_lift_with_decomposition h_decomp_3).le h_prod_bound

theorem prop_implication_f_holds : prop_implication_multipliability := by
  intro h_intro_var_13 h_main_4 h_integrality h_change_vars f hf
  obtain ⟨hmul, -⟩ := h_intro_var_13 f hf
  refine ⟨hmul, mul_pos ?_ ?_⟩
  · exact add_pos (h_change_vars 1 (Or.inl rfl)).2.1 (h_change_vars (-1) (Or.inr rfl)).2.1
  · have exists_lift_with_decomposition := (h_integrality f 2 (Or.inl rfl)).2.1
    have h_decomp_3 := (h_integrality f 3 (Or.inr rfl)).2.1
    exact (mul_pos exists_lift_with_decomposition h_decomp_3).trans_le <| ge_of_tendsto hmul.hasProd <|
      (eventually_ge_atTop _).mono <|
        product_bound_over_primes h_main_4 h_integrality f ⟨2, Nat.prime_two⟩ ⟨3, Nat.prime_three⟩ rfl rfl

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
