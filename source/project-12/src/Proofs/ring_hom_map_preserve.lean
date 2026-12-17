import Proofs.normalized_height_bound

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main.Field

open Classical MvPolynomial bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main.equal_sums_powers_main IntermediateField NumberField Height Module
open IsDedekindDomain valuation_derivation_core

namespace main_field_result

variable {E M : Type} [Field E] [Field M] (i : E →+* M)

theorem map_total_degree_nonincreasing (P : MvPolynomial (Fin 2) E) : (map i P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset i P)

theorem up_map_commutes (f : Polynomial ℤ) : map i (up f E) = up f M := by
  unfold up
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a => simp [Polynomial.aeval_monomial]

theorem map_i_aeval_X0_commutes (r : Polynomial E) :
    map i (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) E) r) =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) M) (r.map i) := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, Polynomial.map_add]
  | monomial k a => simp [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]

theorem map_i_invariant (c : Fin 4 → Fin 3 → ℤ) (j : Fin 4) :
    map i (linear_2 c 1 (X 0) (X 1) j : MvPolynomial (Fin 2) E) = linear_2 c 1 (X 0) (X 1) j := by
  simp [linear_2]

theorem map_preserves_nonzero (n : ℕ) (Q : E → Prop) (Q' : M → Prop) (hQ : ∀ q, Q q → Q' (i q))
    {P : MvPolynomial (Fin 2) E} (h : valid_encoding_structure_conditional_midpoint_protocol n E Q P) : valid_encoding_structure_conditional_midpoint_protocol n M Q' (map i P) :=
  ⟨(map_total_degree_nonincreasing i P).trans h.1, fun m => by rw [coeff_map]; exact hQ _ (h.2 m)⟩

theorem preserved_under_map_i_ring_homomorphism_preservation_3 (n : ℕ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) E) (Q : E → Prop)
    (Q' : M → Prop) (hQ : ∀ q, Q q → Q' (i q)) (P : MvPolynomial (Fin 2) E)
    (h : bounded_height_framework.valuation_dichotomy_main.Field.divisibility_with_remainder n f Φ Q P) :
    bounded_height_framework.valuation_dichotomy_main.Field.divisibility_with_remainder n f (map i Φ) Q' (map i P) := by
  obtain ⟨h0, r, hr, hd⟩ := h
  refine ⟨map_preserves_nonzero i n Q Q' hQ h0, fun j => (r j).map i, fun j => ?_, ?_⟩
  · rw [← map_i_aeval_X0_commutes]; exact map_preserves_nonzero i n Q Q' hQ (hr j)
  · have := map_dvd (MvPolynomial.map i) hd
    simpa only [map_add, map_sum, map_mul, map_pow, map_i_aeval_X0_commutes, up_map_commutes] using this

end main_field_result

theorem main_field_result : permutation_agreement_data := by
  intro n c f E M _ _ i Φ Q Q' hQ hc
  obtain ⟨π, g, h, A, U, r, symmetric_pair_matrix, hW, hE, hA, hU, total_coeff_degree, h_nat_degree_bound, hr, h1, h2, h3, h4⟩ := hc
  refine ⟨map i π, map i g, map i h, map i A, map i U, r.map i,
    fun a b d => map i (symmetric_pair_matrix a b d), ?_⟩
  have complement_wrt_subalgebra_sup := main_field_result.preserved_under_map_i_ring_homomorphism_preservation_3 i n f Φ Q Q' hQ
  refine ⟨?_, fun a b d => complement_wrt_subalgebra_sup _ (hE a b d), main_field_result.map_preserves_nonzero i n Q Q' hQ hA,
    main_field_result.map_preserves_nonzero i n Q Q' hQ hU,
    lt_of_le_of_lt (Nat.add_le_add_right (main_field_result.map_total_degree_nonincreasing i A) _) total_coeff_degree, h_nat_degree_bound.map i, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl <;> exact complement_wrt_subalgebra_sup _ (hW _ (by simp))
  · rw [← main_field_result.map_i_aeval_X0_commutes]; exact main_field_result.map_preserves_nonzero i n Q Q' hQ hr
  · simpa only [map_sub, map_mul, main_field_result.map_i_aeval_X0_commutes] using map_dvd (map i) h1
  · simpa only [map_sub, map_mul, map_pow, main_field_result.up_map_commutes] using map_dvd (map i) h2
  · simpa only [map_sub, map_mul, map_pow, map_sum, main_field_result.up_map_commutes] using map_dvd (map i) h3
  · intro j a
    obtain ⟨inv_k_sq_cancel, h_tower_rewrite⟩ := h4 j a
    refine ⟨fun ha => ⟨?_, ?_⟩, ?_⟩
    · simpa only [map_sub, map_mul, map_pow, main_field_result.up_map_commutes, main_field_result.map_i_invariant]
        using map_dvd (map i) (inv_k_sq_cancel ha).1
    · simpa only [map_sub, map_mul, map_pow, map_add, main_field_result.up_map_commutes, main_field_result.map_i_invariant]
        using map_dvd (map i) (inv_k_sq_cancel ha).2
    · simpa only [map_sub, map_mul, map_pow, main_field_result.up_map_commutes] using map_dvd (map i) h_tower_rewrite

end bounded_height_framework.valuation_dichotomy_main.Field
