module
public import Proofs.frobenius_weighted_homogeneity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section
variable {p : ℕ} [Fact p.Prime]

theorem pderiv_coeff_sum_monomial (f : poly_over_mv_poly p) (n : ℕ) :
    (f.sum fun j q => Polynomial.monomial j (pderiv 0 q)).coeff n = pderiv 0 (f.coeff n) := by
  rw [Polynomial.sum_def, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> first | rfl | simp [h] | simp_all

theorem coeff_formula_weighted_homogeneity_frobenius_approximation (b : ℕ) (f : poly_over_mv_poly p) (n : ℕ) :
    (twisted_derivative_operator p b f).coeff n = pderiv 0 (f.coeff n) -
      C (b : base_ring_p p) * X 1 ^ p * X 0 ^ (p - 1) * (f.coeff (n + 1) * ((n : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) + 1)) := by
  rw [twisted_derivative_operator, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_derivative, pderiv_coeff_sum_monomial]

theorem derivative_add_weighted_homogeneity_frobenius_approximation (b : ℕ) (f g : poly_over_mv_poly p) : twisted_derivative_operator p b (f + g) = twisted_derivative_operator p b f + twisted_derivative_operator p b g := by
  refine Polynomial.ext fun n => ?_
  simp only [coeff_formula_weighted_homogeneity_frobenius_approximation, Polynomial.coeff_add, map_add]
  ring

theorem derivative_mul_weighted_homogeneity_frobenius_approximation (b : ℕ) (f g : poly_over_mv_poly p) : twisted_derivative_operator p b (f * g) = twisted_derivative_operator p b f * g + f * twisted_derivative_operator p b g := by
  have hD : ((f * g).sum fun j q => Polynomial.monomial j (pderiv 0 q)) =
      (f.sum fun j q => Polynomial.monomial j (pderiv 0 q)) * g +
        f * (g.sum fun j q => Polynomial.monomial j (pderiv 0 q)) := by
    refine Polynomial.ext fun n => ?_
    simp only [Polynomial.coeff_add, Polynomial.coeff_mul, pderiv_coeff_sum_monomial, map_sum, Derivation.leibniz,
      smul_eq_mul, Finset.sum_add_distrib]
    refine (add_comm _ _).trans ?_
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [twisted_derivative_operator]
  rw [hD, Polynomial.derivative_mul]
  ring

theorem derivative_natDegree_le (b : ℕ) (f : poly_over_mv_poly p) : (twisted_derivative_operator p b f).natDegree ≤ f.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_formula_weighted_homogeneity_frobenius_approximation, Polynomial.coeff_eq_zero_of_natDegree_lt hN,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < N + 1)]
  simp

end

theorem pderiv_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_3 {R : Type*} [CommRing R] {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) :
    (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro m hm
  rw [coeff_pderiv] at hm
  have h2 := h (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

theorem pderiv_weighted_homogeneous_zero {R : Type*} [CommRing R] {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) (hn : n < w i) :
    pderiv i φ = 0 := by
  ext m
  rw [coeff_pderiv, MvPolynomial.coeff_zero]
  by_contra hm
  have h2 := h (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

section
variable {p : ℕ} [Fact p.Prime]

theorem derivative_preserves_weighted_degree_bound {a b E : ℕ} {f : poly_over_mv_poly p} (hf : weighted_homogeneous_degree_bound_weighted_homogeneity_frobenius_approximation p a b E f) : weighted_homogeneous_degree_bound_weighted_homogeneity_frobenius_approximation p a b (E - a) (twisted_derivative_operator p b f) := by
  have hp := (Fact.out : p.Prime).pos
  have hw0 : bounded_height_framework.diophantine_approximation_bounds_2.wt a b 0 = a := rfl
  intro j
  obtain ⟨h1, h2⟩ := hf j
  obtain ⟨h3, h4⟩ := hf (j + 1)
  have hsplit : p * (a + b) * (j + 1) = p * (a + b) * j + p * a + p * b := by ring
  have hpa : a ≤ p * a := Nat.le_mul_of_pos_left a hp
  rw [coeff_formula_weighted_homogeneity_frobenius_approximation]
  constructor
  · have hd : (pderiv 0 (f.coeff j)).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (E - a - p * (a + b) * j) := by
      have := pderiv_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_3 h1 0
      rwa [hw0, Nat.sub_right_comm] at this
    by_cases hE : p * (a + b) * (j + 1) ≤ E
    · have hB : (C (b : base_ring_p p) * X 1 ^ p * X 0 ^ (p - 1) : mv_poly_ring_weighted_homogeneity_frobenius_approximation p).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b)
          (p * b + (p - 1) * a) := by
        have := ((isWeightedHomogeneous_C (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (b : base_ring_p p)).mul
          ((isWeightedHomogeneous_X (base_ring_p p) (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) 1).pow p)).mul
          ((isWeightedHomogeneous_X (base_ring_p p) (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) 0).pow (p - 1))
        simpa [bounded_height_framework.diophantine_approximation_bounds_2.wt, smul_eq_mul] using this
      have hn : ((j : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) + 1) = C ((j : base_ring_p p) + 1) := by simp
      have hc : (f.coeff (j + 1) * ((j : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) + 1)).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b)
          (E - p * (a + b) * (j + 1)) := by
        rw [hn]
        simpa using h3.mul (isWeightedHomogeneous_C (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) ((j : base_ring_p p) + 1))
      have H_product_rule := hB.mul hc
      have hwt : p * b + (p - 1) * a + (E - p * (a + b) * (j + 1)) = E - a - p * (a + b) * j := by
        obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
        have e1 : (q + 1) * (a + b) * (j + 1) = (q + 1) * (a + b) * j + (q + 1) * b + (q + 1 - 1) * a + a := by
          simp only [Nat.add_sub_cancel]; ring
        omega
      rw [hwt] at H_product_rule
      exact (mem_weightedHomogeneousSubmodule _ _ _ _).1
        (Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 hd)
          ((mem_weightedHomogeneousSubmodule _ _ _ _).2 H_product_rule))
    · rw [h4 (by omega), zero_mul, mul_zero, sub_zero]
      exact hd
  · intro hlt
    have coordinate_satisfies_H : f.coeff (j + 1) = 0 := h4 (by omega)
    have norm_nonneg_z : pderiv 0 (f.coeff j) = 0 := by
      by_cases hE : E < p * (a + b) * j
      · rw [h2 hE, map_zero]
      · exact pderiv_weighted_homogeneous_zero h1 0 (by rw [hw0]; omega)
    rw [norm_nonneg_z, coordinate_satisfies_H]
    simp

end

theorem twisted_derivative_leibniz_and_degree_bound : lev_and_derivation := fun _ _ _ b _ f g =>
  ⟨derivative_preserves_weighted_degree_bound, derivative_natDegree_le b f, derivative_mul_weighted_homogeneity_frobenius_approximation b f g, derivative_add_weighted_homogeneity_frobenius_approximation b f g⟩

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
