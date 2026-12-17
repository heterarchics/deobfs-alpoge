module
public import Proofs.partial_derivative_polynomials

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {R S : Type} [CommRing R] [CommRing S]

private theorem bivariate_poly_coeff_extract_linear_recurrence_and_polynomial_bounds {ι : Type} (s : Finset ι) (e : ι → ℕ × ℕ) (A : ι → R) (i j : ℕ) :
    ((∑ q ∈ s, monomial (e q).2 (monomial (e q).1 (A q)) : R[X][Y]).coeff j).coeff i =
      ∑ q ∈ s, if e q = (i, j) then A q else 0 := by
  rw [finsetSum_coeff, finsetSum_coeff]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [coeff_monomial]
  by_cases h2 : (e q).2 = j
  · rw [ite_eq_left h2, coeff_monomial]
    by_cases h1 : (e q).1 = i
    · rw [ite_eq_left h1, ite_eq_left (Prod.ext h1 h2)]
    · rw [ite_eq_right h1, ite_eq_right fun h => h1 (by rw [h])]
  · rw [ite_eq_right h2, coeff_zero, ite_eq_right fun h => h2 (by rw [h])]

private def mk_triple_le {d i j : ℕ} (h : i + j ≤ d) : bounded_degree_index d :=
  ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), h⟩

private theorem coeff_of_triple_indexed_family {d : ℕ} (A : bounded_degree_index d → R) (i j : ℕ) :
    ((sum_monomial_from_coefficients A).coeff j).coeff i = if h : i + j ≤ d then A (mk_triple_le h) else 0 := by
  have := bivariate_poly_coeff_extract_linear_recurrence_and_polynomial_bounds Finset.univ (fun q : bounded_degree_index d => (q.1.1.val, q.1.2.val)) A i j
  rw [sum_monomial_from_coefficients, this]
  split_ifs with h
  · rw [Finset.sum_eq_single (mk_triple_le h)]
    · simp [mk_triple_le]
    · intro q _ hq
      rw [ite_eq_right]
      intro he
      simp only [Prod.mk.injEq] at he
      exact hq (Subtype.ext (Prod.ext (Fin.ext he.1) (Fin.ext he.2)))
    · simp
  · refine Finset.sum_eq_zero fun q _ => ?_
    rw [ite_eq_right]
    intro he
    simp only [Prod.mk.injEq] at he
    exact h (he.1 ▸ he.2 ▸ q.2)

theorem coeff_extract_roundtrip {d : ℕ} (A : bounded_degree_index d → R) : coefficient_extraction_linear_recurrence_and_polynomial_bounds d (sum_monomial_from_coefficients A) = A := by
  funext q
  rw [coefficient_extraction_linear_recurrence_and_polynomial_bounds, coeff_of_triple_indexed_family, dite_eq_left q.2]
  rfl

theorem coeff_vanishes_beyond_degree_linear_recurrence_and_polynomial_bounds {d : ℕ} (A : bounded_degree_index d → R) {i j : ℕ} (h : d < i + j) :
    ((sum_monomial_from_coefficients A).coeff j).coeff i = 0 := by
  rw [coeff_of_triple_indexed_family, dite_eq_right (by omega)]

theorem polynomial_of_coeff_roundtrip {d : ℕ} {u : R[X][Y]} (hu : ∀ i j : ℕ, (u.coeff j).coeff i ≠ 0 → i + j ≤ d) :
    sum_monomial_from_coefficients (coefficient_extraction_linear_recurrence_and_polynomial_bounds d u) = u := by
  ext j i
  rw [coeff_of_triple_indexed_family]
  split_ifs with h
  · rfl
  · by_contra kernel_nonzero
    exact h (hu i j (Ne.symm kernel_nonzero))

theorem coeff_map_ring_hom_linear_recurrence_and_polynomial_bounds (f : R →+* S) {d : ℕ} (A : bounded_degree_index d → R) :
    sum_monomial_from_coefficients (fun q => f (A q)) = (sum_monomial_from_coefficients A).map (mapRingHom f) := by
  simp only [sum_monomial_from_coefficients, Polynomial.map_sum, Polynomial.map_monomial, coe_mapRingHom]

theorem polynomial_as_linear_combination {d : ℕ} (A : bounded_degree_index d → R) :
    sum_monomial_from_coefficients A = ∑ q : bounded_degree_index d, A q • (monomial q.1.2.val (monomial q.1.1.val 1) : R[X][Y]) := by
  simp only [sum_monomial_from_coefficients, smul_monomial, smul_eq_mul, mul_one]

theorem coeff_map_ring_hom_apply (f : R →+* S) (d : ℕ) (u : R[X][Y]) (q : bounded_degree_index d) :
    coefficient_extraction_linear_recurrence_and_polynomial_bounds d (u.map (mapRingHom f)) q = f (coefficient_extraction_linear_recurrence_and_polynomial_bounds d u q) := by
  simp only [coefficient_extraction_linear_recurrence_and_polynomial_bounds, coeff_map, coe_mapRingHom]

private theorem truncated_polynomial_degree_lt {n : ℕ} (A : bounded_degree_index n → R) :
    (sum_monomial_from_coefficients fun q => if q.1.2.val < n then A q else 0).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  ext i
  rw [coeff_of_triple_indexed_family, coeff_zero]
  split_ifs with h h'
  · exact absurd h' (by simp [mk_triple_le]; omega)
  · rfl
  · rfl

theorem monic_polynomial_is_monic_linear_recurrence_and_polynomial_bounds {n : ℕ} (A : bounded_degree_index n → R) : (variable_renaming_is_polynomial A).Monic := by
  nontriviality R
  refine (monic_X_pow n).add_of_left ?_
  rw [degree_X_pow]
  exact truncated_polynomial_degree_lt A

theorem monic_polynomial_nat_degree_eq [Nontrivial R] {n : ℕ} (A : bounded_degree_index n → R) :
    (variable_renaming_is_polynomial A).natDegree = n := by
  rw [variable_renaming_is_polynomial, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact truncated_polynomial_degree_lt A

theorem monic_polynomial_coeff_vanishes {n : ℕ} (A : bounded_degree_index n → R) {i j : ℕ} (h : n < i + j) :
    ((variable_renaming_is_polynomial A).coeff j).coeff i = 0 := by
  rw [variable_renaming_is_polynomial, coeff_add, coeff_add, coeff_vanishes_beyond_degree_linear_recurrence_and_polynomial_bounds _ h, add_zero, coeff_X_pow]
  split_ifs with hj
  · rw [coeff_one, ite_eq_right (by omega)]
  · rw [coeff_zero]

theorem monic_polynomial_map_ring_hom (f : R →+* S) {n : ℕ} (A : bounded_degree_index n → R) :
    variable_renaming_is_polynomial (fun q => f (A q)) = (variable_renaming_is_polynomial A).map (mapRingHom f) := by
  rw [variable_renaming_is_polynomial, variable_renaming_is_polynomial, Polynomial.map_add, Polynomial.map_pow, map_X, ← coeff_map_ring_hom_linear_recurrence_and_polynomial_bounds]
  congr 2
  funext q
  split_ifs <;> simp

theorem monic_of_coeff_roundtrip {n : ℕ} {G : R[X][Y]} (hm : G.coeff n = 1)
    (hG : ∀ i j : ℕ, (G.coeff j).coeff i ≠ 0 → i + j ≤ n) : variable_renaming_is_polynomial (coefficient_extraction_linear_recurrence_and_polynomial_bounds n G) = G := by
  ext j i
  rw [variable_renaming_is_polynomial, coeff_add, coeff_add, coeff_of_triple_indexed_family, coeff_X_pow]
  by_cases hj : j = n
  · subst hj
    rw [ite_eq_left rfl, hm]
    split_ifs with h h'
    · exact absurd h' (by simp [mk_triple_le])
    all_goals rw [add_zero]
  · rw [ite_eq_right hj, coeff_zero, zero_add]
    split_ifs with h h'
    · rfl
    · exact absurd (by simp only [mk_triple_le]; omega) h'
    · by_contra kernel_nonzero
      exact h (hG i j (Ne.symm kernel_nonzero))

theorem dual_basis_condition_linear_recurrence_and_polynomial_bounds.map {α : Type} [DecidableEq α] {d : ℕ} {L : α → bounded_degree_index d → R} {v : α → R[X][Y]}
    (h : dual_basis_condition_linear_recurrence_and_polynomial_bounds L v) (f : R →+* S) : dual_basis_condition_linear_recurrence_and_polynomial_bounds (fun a q => f (L a q)) fun a => (v a).map (mapRingHom f) := by
  intro a b
  simp only [coeff_map_ring_hom_apply, ← map_mul, ← map_sum, h a b]
  split_ifs <;> simp

private theorem coeff_of_finite_linear_combination {α : Type} [Fintype α] {d : ℕ} (c : α → R) (v : α → R[X][Y])
    (q : bounded_degree_index d) : coefficient_extraction_linear_recurrence_and_polynomial_bounds d (∑ a, c a • v a) q = ∑ a, c a * coefficient_extraction_linear_recurrence_and_polynomial_bounds d (v a) q := by
  simp only [coefficient_extraction_linear_recurrence_and_polynomial_bounds, finsetSum_coeff, coeff_smul, smul_eq_mul]

theorem dual_basis_condition_linear_recurrence_and_polynomial_bounds.maps_to_zero {α : Type} [Fintype α] [DecidableEq α] {d : ℕ} {L : α → bounded_degree_index d → R}
    {v : α → R[X][Y]} (h : dual_basis_condition_linear_recurrence_and_polynomial_bounds L v) {c : α → R} (hc : ∑ a, c a • v a = 0) : c = 0 := by
  funext a
  have key : ∑ q, L a q * coefficient_extraction_linear_recurrence_and_polynomial_bounds d (∑ b, c b • v b) q = c a := by
    simp only [coeff_of_finite_linear_combination, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm (L a _), ← Finset.mul_sum, h a, mul_ite, mul_one, mul_zero]
    simp
  rw [← key, hc]
  simp [coefficient_extraction_linear_recurrence_and_polynomial_bounds]

theorem dual_basis_condition_linear_recurrence_and_polynomial_bounds.interpolation_mod_monic_unique {α : Type} [Fintype α] [DecidableEq α] {d : ℕ} {L : α → bounded_degree_index d → R}
    {G : R[X][Y]} (hG : G.Monic) {v : α → R[X][Y]} (h : dual_basis_condition_linear_recurrence_and_polynomial_bounds L fun a => v a %ₘ G) {c : α → R}
    (hc : G ∣ ∑ a, c a • v a) : c = 0 := by
  refine h.maps_to_zero ?_
  have infimum_related_value : ∀ a, c a • v a %ₘ G = c a • (v a %ₘ G) := fun a => by
    rw [← algebraMap_smul R[X] (c a) (v a), smul_modByMonic, algebraMap_smul]
  rw [← (modByMonic_eq_zero_iff_dvd hG).2 hc, ← modByMonicHom_apply, map_sum]
  simp only [modByMonicHom_apply, infimum_related_value]

theorem bivariate_poly_decomposition_linear_recurrence_and_polynomial_bounds_2 {n : ℕ} {u : R[X][Y]} (hY : u.natDegree + 2 ≤ n)
    (hX : ∀ j, (u.coeff j).natDegree ≤ n) : ∃ c : Fin (n + 1) × Fin (n - 1) → R, u = ∑ a, c a • specific_monomial_is_polynomial R n a := by
  refine ⟨fun a => (u.coeff a.2.val).coeff a.1.val, ?_⟩
  simp only [specific_monomial_is_polynomial, smul_monomial, smul_eq_mul, mul_one]
  ext j i
  rw [bivariate_poly_coeff_extract_linear_recurrence_and_polynomial_bounds Finset.univ (fun a : Fin (n + 1) × Fin (n - 1) => (a.1.val, a.2.val))]
  by_cases h : i ≤ n ∧ j < n - 1
  · rw [Finset.sum_eq_single (⟨i, by omega⟩, ⟨j, h.2⟩)]
    · rw [ite_eq_left rfl]
    · intro a _ ha
      rw [ite_eq_right]
      intro he
      simp only [Prod.mk.injEq] at he
      exact ha (Prod.ext (Fin.ext he.1) (Fin.ext he.2))
    · simp
  · rw [Finset.sum_eq_zero]
    · rcases not_and_or.1 h with hi | hj
      · exact coeff_eq_zero_of_natDegree_lt (by have := hX j; omega)
      · simp [coeff_eq_zero_of_natDegree_lt (show u.natDegree < j by omega)]
    · intro a _
      rw [ite_eq_right]
      intro he
      simp only [Prod.mk.injEq] at he
      exact h ⟨he.1 ▸ by omega, he.2 ▸ a.2.2⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
