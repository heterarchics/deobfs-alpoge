import Proofs.valuation_ring_unit_ball
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.valuation_ring_transcendence
open MvPolynomial reduced_basis_valuation IsLocalRing

variable {K : Type} [Field K] [Algebra ℂ K]

theorem degree_of_linear_polynomial (i j : Fin 2) (c : ℂ) : (X i - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).degreeOf j ≤ 1 := by
  refine (degreeOf_sub_le _ _ _).trans ?_
  simp only [degreeOf_C, degreeOf_X]
  split_ifs <;> omega

theorem constant_coefficient_of_linear_polynomial (i : Fin 2) (c : ℂ) : (X i - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).coeff 0 = -c := by
  rw [coeff_sub, coeff_C, coeff_X']
  simp

theorem aeval_vanishing_implies_zero_constant_coeff (hP : complex_encoding_properties) {u v : K} {D : ℕ}
    (H : ∀ y, aeval ![u, v] (q_cross_term D y) = 0 → y (0, 0) = 0) (p : MvPolynomial (Fin 2) ℂ)
    (hp : ∀ j, p.degreeOf j ≤ D) (h0 : aeval ![u, v] p = 0) : p.coeff 0 = 0 := by
  have he := hP.surjective_cover p D hp
  have := H _ (by rw [he]; exact h0)
  have hz : (Finsupp.equivFunOnFinite.symm ![(0, 0).1, (0, 0).2] : Fin 2 →₀ ℕ) = 0 := by
    ext k; fin_cases k <;> rfl
  simpa only [hz] using this

theorem existence_of_vanishing_polynomial_pair (hC : conjecture_bundle_reduced_basis_valuation) (h_divides : height_axioms_hold_transcendence_main_implications) (hP : complex_encoding_properties) [alg_closed_char_zero_with_transcendental_ext ℂ K] (u v : K)
    (D : ℕ) (hu : element_degree_as_nat ℂ u < D) (frame_derivative_formula : element_degree_as_nat ℂ v < D)
    (H : ∀ y, aeval ![u, v] (q_cross_term D y) = 0 → y (0, 0) = 0) : ∃ P : valuation_subring_data_reduced_basis_valuation ℂ K, P.upper_tail_sup 1 u ∧ P.upper_tail_sup 1 v := by
  have H' := aeval_vanishing_implies_zero_constant_coeff hP H
  by_cases hnc : (∀ c : ℂ, u ≠ algebraMap ℂ K c) ∨ ∀ c : ℂ, v ≠ algebraMap ℂ K c
  · obtain ⟨G, hG, existence_of_differentiable_determinant_function, moller_column_decomposition, moller_character_formula⟩ := exists_irreducible_vanishing_polynomial hC h_divides hP u v hnc
    have h_min_spec : G.coeff 0 = 0 := H' G (fun j => by fin_cases j <;> simp <;> omega) ((existence_of_differentiable_determinant_function G).2 dvd_rfl)
    let A := (Algebra.adjoin ℂ (Set.range ![u, v])).toSubring
    have hmem : ∀ j, ![u, v] j ∈ A := fun j => Algebra.subset_adjoin (Set.mem_range_self j)
    let I : Ideal A := Ideal.span {⟨u, hmem 0⟩, ⟨v, hmem 1⟩}
    have hI : I ≠ ⊤ := by
      intro h
      have h1 : (1 : A) ∈ I := by rw [h]; exact Submodule.mem_top
      obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h1
      have ha : (a : K) ∈ Algebra.adjoin ℂ (Set.range ![u, v]) := a.2
      have hb : (b : K) ∈ Algebra.adjoin ℂ (Set.range ![u, v]) := b.2
      rw [← MvPolynomial.aeval_range] at ha hb
      obtain ⟨semiconj_map, hqa⟩ := ha
      obtain ⟨countable_alg_closed, hqb⟩ := hb
      have hK := congrArg Subtype.val hab
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_one] at hK
      have hp : aeval ![u, v] (semiconj_map * X 0 + countable_alg_closed * X 1 - 1) = 0 := by
        simp only [map_sub, map_add, map_mul, aeval_X, map_one]
        have e1 : aeval ![u, v] semiconj_map = a := hqa
        have e2 : aeval ![u, v] countable_alg_closed = b := hqb
        rw [e1, e2]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [hK, sub_self]
      obtain ⟨r, hr⟩ := (existence_of_differentiable_determinant_function _).1 hp
      have := congrArg constantCoeff hr
      rw [map_mul, constantCoeff_eq G, h_min_spec, zero_mul] at this
      simp at this
    obtain ⟨B, hAB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
    have hn : ∀ j, ![u, v] j ∈ B.nonunits := fun j => hIB ⟨⟨![u, v] j, hmem j⟩,
      Ideal.subset_span (by fin_cases j <;> simp), rfl⟩
    have kernel_nonzero : B ≠ ⊤ := by
      intro hB
      obtain ⟨j, hj⟩ : ∃ j, ∀ c : ℂ, ![u, v] j ≠ algebraMap ℂ K c := by
        rcases hnc with h | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
      rcases (ValuationSubring.mem_nonunits_iff_or (A := B)).1 (hn j) with h | h
      · exact hj 0 (by rw [h, map_zero])
      · exact h (by rw [hB]; exact ValuationSubring.mem_top _)
    let P : valuation_subring_data_reduced_basis_valuation ℂ K := ⟨B, fun c => hAB (Subalgebra.algebraMap_mem _ c), kernel_nonzero⟩
    have independent_on_Z : ∀ j, P.upper_tail_sup 1 (![u, v] j) := fun j =>
      maximal_ideal_implies_unit_ball hC P ((ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal (A := B)).1 (hn j))
    exact ⟨P, independent_on_Z 0, independent_on_Z 1⟩
  · push Not at hnc
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hnc
    have hD : 1 ≤ D := by omega
    have hc0 : c = 0 := by
      have := H' (X 0 - MvPolynomial.C c) (fun j => (degree_of_linear_polynomial 0 j c).trans hD) (by simp [hc])
      rw [constant_coefficient_of_linear_polynomial] at this; exact neg_eq_zero.1 this
    have moller_character_formula : d = 0 := by
      have := H' (X 1 - MvPolynomial.C d) (fun j => (degree_of_linear_polynomial 1 j d).trans hD) (by simp [hd])
      rw [constant_coefficient_of_linear_polynomial] at this; exact neg_eq_zero.1 this
    haveI := hC.infinitely_many_valuations_2 ℂ K
    obtain ⟨P⟩ := (inferInstance : Nonempty (valuation_subring_data_reduced_basis_valuation ℂ K))
    refine ⟨P, Or.inl ?_, Or.inl ?_⟩
    · rw [hc, hc0, map_zero]
    · rw [hd, moller_character_formula, map_zero]

end bounded_height_framework.algebraic_independence_bounding.valuation_ring_transcendence
