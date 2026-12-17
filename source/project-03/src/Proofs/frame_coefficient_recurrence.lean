module
public import Proofs.scaled_height_bounds
public import Proofs.iterate_bound_computability
public import Proofs.charpoly_frame_props

@[expose] public section

noncomputable section

open NumberField Polynomial
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {J : ℝ} {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G)
  {b : ℕ}
include hG

omit hG in
private theorem frame_coeff_recurrence {η : Frame F K} {u : K} (hu : η.is_integral_over_adjoin u) {r : ℕ} (hr0 : 0 < r)
    (hrn : r ≤ η.intermediate_bound) :
    (η.charpoly_monomial_sum u).coeff (η.intermediate_bound - r) = C (-((r : F))⁻¹) *
      ∑ k ∈ Finset.range r, (η.charpoly_monomial_sum u).coeff (η.intermediate_bound - k) * η.trace_polynomial (u ^ (r - k)) := by
  rw [hu.char_poly_partial_sum_identity hrn, ← C_eq_natCast, ← mul_assoc, ← C_neg, ← C_mul]
  have : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr hr0.ne'
  field_simp
  simp

theorem Frame.is_integral_over_adjoin.size_bound_dual_map {η : Frame F K} {u : K} (hu : η.is_integral_over_adjoin u) (hη : η.intermediate_bound ≤ b)
    (h : ∀ j < η.intermediate_bound, (make_size_from_height_scaled F J).poly_height_instance.size (η.trace_polynomial (u ^ (j + 1))) ≤ b) :
    (make_size_from_height_scaled F J).half_module.size (η.charpoly_monomial_sum u) ≤ iterated_99_composition G b := by
  set ν := make_size_from_height_scaled F J
  set n := η.intermediate_bound
  have key : ∀ r, r ≤ n → ν.poly_height_instance.size ((η.charpoly_monomial_sum u).coeff (n - r)) ≤ G^[3 * r] b := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
    intro hrn
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · have h1 : (η.charpoly_monomial_sum u).coeff (n - 0) = 1 := by
        have hm := (η.char_poly_monic_Frame u).leadingCoeff
        rw [leadingCoeff, η.natDegree_eq_2] at hm
        exact hm
      rw [h1]
      exact ν.poly_height_instance.lam_ge_1 hG
    obtain ⟨i, hi⟩ : ∃ i, 3 * r = i + 3 := ⟨3 * r - 3, by omega⟩
    have hk : ∀ k ∈ Finset.range r, ν.poly_height_instance.size ((η.charpoly_monomial_sum u).coeff (n - k) * η.trace_polynomial (u ^ (r - k))) ≤
        G^[i + 1] b := by
      intro k hk
      have hk := Finset.mem_range.mp hk
      have h₁ : ν.poly_height_instance.size ((η.charpoly_monomial_sum u).coeff (n - k)) ≤ G^[i] b :=
        hG.up (ih k hk (by omega)) (by omega)
      have h₂ : ν.poly_height_instance.size (η.trace_polynomial (u ^ (r - k))) ≤ G^[i] b := by
        have := h (r - k - 1) (by omega)
        rw [show r - k - 1 + 1 = r - k by omega] at this
        exact hG.weight_dominate i this
      exact ν.poly_height_instance.dual_scalar_mul_le hG h₁ h₂
    have hs := ν.poly_height_instance.norm_finset_sum_le_padic_norm_bounds_and_embeddings hG (hG.weight_dominate (i + 1) (by simpa using hrn.trans hη)) hk
    have hc : ν.poly_height_instance.size (C (-((r : F))⁻¹)) ≤ G^[i + 2] b := by
      refine (ν.height_C_le _).trans ?_
      rw [ν.degree_bound_neg_number_field_approximation_and_witt_vectors]
      show (make_size_from_height_scaled F J).size ((r : F))⁻¹ ≤ _
      rw [size_inv_eq_size]
      exact hG.weight_dominate _ (((make_size_from_height_scaled F J).size_nat_bound r).trans (hrn.trans hη))
    rw [frame_coeff_recurrence hu hr0 hrn, hi]
    exact ν.poly_height_instance.dual_scalar_mul_le hG hc hs
  have hcoeff : ∀ j, ν.poly_height_instance.size ((η.charpoly_monomial_sum u).coeff j) ≤ G^[3 * b] b := by
    intro j
    by_cases hj : j ≤ n
    · have := key (n - j) (Nat.sub_le n j)
      rw [Nat.sub_sub_self hj] at this
      exact hG.up this (by omega)
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [η.natDegree_eq_2]; omega)]
      exact ν.poly_height_instance.size_zero_le_iterated_bound hG
  have total_coeff_degree : (η.charpoly_monomial_sum u).natDegree ≤ G^[3 * b] b := by
    rw [η.natDegree_eq_2]
    exact hG.weight_dominate _ hη
  have hP : ν.half_module.size (η.charpoly_monomial_sum u) ≤ G^[3 * b + 1] b := ν.poly_height_instance.poly_size_bound_from_degree_and_coeffs hG total_coeff_degree hcoeff
  refine hP.trans (hG.iterate_le_bounded_iterate ?_)
  have h3 : 3 ≤ G^[2] b := hG.iterate_bound_1000 (i := 0) (by norm_num)
  have hb : b ≤ G^[2] b := hG.weight_dominate 2 le_rfl
  have h4 : 3 * b + 1 ≤ G^[4] b := hG.iterate_succ_strict_growth (hG.dual_scalar_mul_le h3 hb)
  exact hG.up h4 (by norm_num)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
