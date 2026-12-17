module
public import Proofs.polynomial_eval_homogeneity
public import Proofs.tangent_vector_derivations

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k K : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K] [transcendental_extension_class_valuation_derivation_degree k K]

omit [IsAlgClosed k] [CharZero k] in
private theorem coeff_extraction_from_linear_combination {n : ℕ} (t : Fin (n + 1) × Fin (n - 1) → k) (a : Fin (n + 1) × Fin (n - 1)) :
    ((∑ b, t b • specific_monomial_is_polynomial k n b).coeff a.2.val).coeff a.1.val = t a := by
  simp only [finsetSum_coeff, coeff_smul, specific_monomial_is_polynomial, coeff_monomial, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    by_cases h2 : b.2.val = a.2.val
    · have h1 : b.1.val ≠ a.1.val := fun h1 => hb (Prod.ext (Fin.ext h1) (Fin.ext h2))
      simp only [h2, ↓reduceIte, coeff_monomial, h1, mul_zero]
    · simp [h2]
  · simp

omit [IsAlgClosed k] [CharZero k] in
private theorem coeff_m_of_sum_is_zero {n : ℕ} (t : Fin (n + 1) × Fin (n - 1) → k) {m : ℕ}
    (hm : n - 1 ≤ m) : (∑ b, t b • specific_monomial_is_polynomial k n b).coeff m = 0 := by
  simp only [finsetSum_coeff, coeff_smul, specific_monomial_is_polynomial, coeff_monomial]
  refine Finset.sum_eq_zero fun b _ => ?_
  have : b.2.val ≠ m := by have := b.2.2; omega
  simp [this]

theorem transcendental_pair_structure.coefficients_unique_from_divisibility {x y : K} {G : k[X][Y]} {n : ℕ} (h : transcendental_pair_structure x y G)
    (hn : G.natDegree = n) (t : Fin (n + 1) × Fin (n - 1) → k)
    (ht : G ∣ ∑ a, t a • ternary_op G (derivative G) (specific_monomial_is_polynomial k n a)) : t = 0 := by
  set u := ∑ a, t a • specific_monomial_is_polynomial k n a with hu
  have hpos : 0 < n := hn ▸ h.power_basis_setup_degree_positive
  have hsep : dual_separation_condition k x := finite_dim_implies_predicate h.transcendental h.adjoin_conjugate_ranges_is_top
    (by rw [← h.natDegree_eq, hn]; exact Nat.cast_ne_zero.2 hpos.ne')
  have hgy : aevalAeval x y (derivative G) ≠ 0 := h.minimal_poly_derivative_nonzero_iff.2 hsep
  set d := dual_derivation k x
  have moller_column_decomposition : d x = 1 := differential_at_tangent_vector_of_unit hsep
  have moller_character_formula : d ≠ 0 := fun e => by simp [e] at moller_column_decomposition
  have hD : ∀ v, aevalAeval x y (binary_op G v) = aevalAeval x y (derivative G) * d (aevalAeval x y v) :=
    fun v => by
      have := wronskian_bivariate_evaluation_identity_under_vanishing d h.aeval_eq_zero v
      rwa [moller_column_decomposition, mul_one] at this
  rw [← iterated_wronskian_is_linear_in_second_argument] at ht
  have hw := h.dual_vanishing_equivalence.2 ht
  simp only [ternary_op, map_sub, map_mul, hD] at hw
  set gy := aevalAeval x y (derivative G)
  set e := aevalAeval x y u
  set f := e / gy
  have hef : e = f * gy := (div_mul_cancel₀ e hgy).symm
  have bilinear_form_action_on_basis : d f = 0 := by
    have hl : d e = d f * gy + f * d gy := by
      rw [hef, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    have h3 : gy ^ 3 * d f = 0 := by
      rw [hl] at hw
      rw [hef] at hw
      linear_combination hw
    exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ hgy)
  obtain ⟨l, hl⟩ : f ∈ Set.range (algebraMap k K) := by
    by_contra hf
    exact nonzero_derivation_nonzero_on_transcendental_valuation_derivation_degree moller_character_formula (transcendental_iff_not_in_range.2 hf) bilinear_form_action_on_basis
  have hz : u - C (C l) * derivative G = 0 := by
    refine h.power_basis_linear_independence ?_ ?_
    · rw [degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_sub, coeff_C_mul, coeff_derivative, hu, coeff_m_of_sum_is_zero t (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
    · rw [map_sub, map_mul, aevalAeval_C, aeval_C, hl]
      exact sub_eq_zero.2 hef
  have h_last_bound : l = 0 := by
    have := congrArg (fun p => (p.coeff (n - 1)).coeff 0) hz
    simp only [coeff_sub, coeff_C_mul, coeff_derivative, hu, coeff_m_of_sum_is_zero t le_rfl,
      Nat.sub_add_cancel hpos] at this
    have hc : G.coeff n = 1 := hn ▸ h.monic.coeff_natDegree
    simpa [hc, Nat.cast_pred hpos, hpos.ne'] using this
  have hu0 : u = 0 := by simpa [h_last_bound] using hz
  funext a
  rw [← coeff_extraction_from_linear_combination t a, ← hu, hu0]
  simp

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
