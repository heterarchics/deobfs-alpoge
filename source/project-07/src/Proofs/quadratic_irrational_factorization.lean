module
public import Proofs.bivariate_monomial_exponent
public import Proofs.minpoly_binary_form_eval
public import Proofs.quadratic_irrational_conjugate

@[expose] public section

namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
open MvPolynomial minpoly_binary_substitution

theorem quadratic_irrational_factorization_case_holds : quadratic_irrational_factorization_case := by
  intro f k a htop ha hk hm
  obtain ⟨c, R, hc, hR, hfR⟩ := decomposition_with_minpoly_power f k a (by omega) htop ha hm
  obtain ⟨K, τ, α, α', hαa, hαα', h_tau_ne_zero_2, tau_in_coset, hfix, hsum, H_product_rule⟩ := quadratic_irrational_conjugate_galois a ha
  have hq : map (algebraMap ℚ K) (minpoly_binary_form a) = (X 0 - C α * X 1) * (X 0 - C α' * X 1) := by
    have h1 : algebraMap ℚ K ((minpoly ℚ a).coeff 1) = -(α + α') := by rw [hsum, neg_neg]
    simp only [minpoly_binary_form, map_add, map_mul, map_pow, map_X, map_C, h1, ← H_product_rule]
    simp only [C_neg, C_add]
    ring
  have hf : map (algebraMap ℚ K) f =
      C (algebraMap ℚ K c) * ((X 0 - C α * X 1) * (X 0 - C α' * X 1)) ^ k +
        map (algebraMap ℚ K) R := by
    rw [hfR, map_add, map_mul, map_pow, map_C, hq]
  have hRK : (map (algebraMap ℚ K) R).totalDegree < 2 * k := by
    rwa [totalDegree, support_map_of_injective _ (algebraMap ℚ K).injective]
  rcases separation_bound_main τ α α' hαα' h_tau_ne_zero_2 tau_in_coset hfix f k hk c hc _ hRK hf with h | ⟨F, b, hFf, hsupp, degree_le_x, hlt⟩
  · exact Or.inl h
  · right
    set j : K →+* ℝ := (IntermediateField.val K).toRingHom with h_j_def_2
    have hj : Function.Injective j := j.injective
    have h_val_lt_one_3 : j α = a := hαa
    refine ⟨j b, map j F, j α', j (τ b), fun h => hαα' (hj (h.trans h_val_lt_one_3.symm).symm), ?_, ?_, ?_, ?_⟩
    · have h1 : map (algebraMap ℚ ℝ) f = map j (map (algebraMap ℚ K) f) := by
        have : j.comp (algebraMap ℚ K) = algebraMap ℚ ℝ := RingHom.ext_rat _ _
        rw [map_map, this]
      rw [h1, hFf, transform_commutes_with_ring_map, h_val_lt_one_3]
      rfl
    · intro m hm'
      rw [support_map_of_injective _ hj] at hm'
      exact hsupp m hm'
    · rw [support_map_of_injective _ hj]; exact degree_le_x
    · rw [support_map_of_injective _ hj]; exact hlt

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
