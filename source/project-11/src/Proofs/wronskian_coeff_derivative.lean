import Mathlib

noncomputable section

namespace multivariate_polynomial_homogeneous

open Polynomial

section CommRing

variable {R : Type} [CommRing R]

def bidegree_preserved_under_coefficient_derivative (u : R[X][X]) : R[X][X] := ∑ j ∈ u.support, monomial j (derivative (u.coeff j))

def wronskian_like_multivariate_polynomial_homogeneous (G u : R[X][X]) : R[X][X] :=
  derivative G * bidegree_preserved_under_coefficient_derivative u - bidegree_preserved_under_coefficient_derivative G * derivative u

def iterated_wronskian_multivariate_polynomial_homogeneous (G u : R[X][X]) : R[X][X] :=
  derivative G * wronskian_like_multivariate_polynomial_homogeneous G u - u * wronskian_like_multivariate_polynomial_homogeneous G (derivative G)

end CommRing

def wronskian_divisibility {K : Type} [Field K] (G u w : K[X][X]) : Prop := iterated_wronskian_multivariate_polynomial_homogeneous G u = G * w

section CommRing

variable {R : Type} [CommRing R]

theorem coeff_derivative_coeff_multivariate_polynomial_homogeneous (u : R[X][X]) (i : ℕ) :
    (bidegree_preserved_under_coefficient_derivative u).coeff i = derivative (u.coeff i) := by
  classical
  simp only [bidegree_preserved_under_coefficient_derivative, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

end CommRing

theorem coeff_derivative_zero {K : Type} [Field K] : bidegree_preserved_under_coefficient_derivative (0 : K[X][X]) = 0 := by
  simp [bidegree_preserved_under_coefficient_derivative]

theorem coeff_derivative_additive {R : Type} [CommRing R] (P Q : R[X][X]) :
    bidegree_preserved_under_coefficient_derivative (P + Q) = bidegree_preserved_under_coefficient_derivative P + bidegree_preserved_under_coefficient_derivative Q := by
  ext1 i
  simp [coeff_derivative_coeff_multivariate_polynomial_homogeneous]

section Field

variable {K : Type} [Field K]

theorem coeff_derivative_product_rule (a b : K[X][X]) :
    bidegree_preserved_under_coefficient_derivative (a * b) = bidegree_preserved_under_coefficient_derivative a * b + a * bidegree_preserved_under_coefficient_derivative b := by
  ext1 n
  simp [coeff_derivative_coeff_multivariate_polynomial_homogeneous, coeff_mul, derivative_mul, Finset.sum_add_distrib]

theorem coeff_derivative_constant (q : K[X]) : bidegree_preserved_under_coefficient_derivative (C q) = C (derivative q) := by
  ext1 i
  rcases eq_or_ne i 0 with rfl | hi <;> simp [coeff_derivative_coeff_multivariate_polynomial_homogeneous, coeff_C, *]

theorem coeff_derivative_const_const_zero (c : K) : bidegree_preserved_under_coefficient_derivative (C (C c) : K[X][X]) = 0 := by
  rw [coeff_derivative_constant, derivative_C, map_zero]

end Field

theorem coeff_derivative_const_const_mul {R : Type} [CommRing R] (c : R) (P : R[X][X]) :
    bidegree_preserved_under_coefficient_derivative (C (C c) * P) = C (C c) * bidegree_preserved_under_coefficient_derivative P := by
  ext1 i
  simp [coeff_derivative_coeff_multivariate_polynomial_homogeneous, coeff_C_mul]

theorem coeff_derivative_degree_bound {K : Type} [Field K] (Q : K[X][X]) :
    (bidegree_preserved_under_coefficient_derivative Q).natDegree ≤ Q.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [coeff_derivative_coeff_multivariate_polynomial_homogeneous, coeff_eq_zero_of_natDegree_lt hn, derivative_zero]

theorem pseudo_division_commutes_with_ring_hom {R : Type} [CommRing R] {K : Type} [CommRing K] (φ : R →+* K)
    (u : R[X][X]) :
    (bidegree_preserved_under_coefficient_derivative u).map (mapRingHom φ) = bidegree_preserved_under_coefficient_derivative (u.map (mapRingHom φ)) := by
  ext1 i
  simp [coeff_derivative_coeff_multivariate_polynomial_homogeneous, derivative_map]

section Field

variable {K : Type} [Field K]
variable (G : K[X][X])

private theorem pseudo_division_sum {ι : Type} (s : Finset ι) (f : ι → K[X][X]) :
    bidegree_preserved_under_coefficient_derivative (∑ i ∈ s, f i) = ∑ i ∈ s, bidegree_preserved_under_coefficient_derivative (f i) := by
  ext1 n
  simp [coeff_derivative_coeff_multivariate_polynomial_homogeneous, finsetSum_coeff]

theorem pseudo_division_add (a b : K[X][X]) :
    wronskian_like_multivariate_polynomial_homogeneous G (a + b) = wronskian_like_multivariate_polynomial_homogeneous G a + wronskian_like_multivariate_polynomial_homogeneous G b := by
  simp only [wronskian_like_multivariate_polynomial_homogeneous, coeff_derivative_additive, derivative_add]
  ring

theorem pseudo_division_finset_sum {ι : Type} (s : Finset ι) (f : ι → K[X][X]) :
    wronskian_like_multivariate_polynomial_homogeneous G (∑ i ∈ s, f i) = ∑ i ∈ s, wronskian_like_multivariate_polynomial_homogeneous G (f i) := by
  simp only [wronskian_like_multivariate_polynomial_homogeneous, pseudo_division_sum, derivative_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]

theorem pseudo_division_mul_leibniz (a b : K[X][X]) :
    wronskian_like_multivariate_polynomial_homogeneous G (a * b) = wronskian_like_multivariate_polynomial_homogeneous G a * b + a * wronskian_like_multivariate_polynomial_homogeneous G b := by
  simp only [wronskian_like_multivariate_polynomial_homogeneous, coeff_derivative_product_rule, derivative_mul]
  ring

theorem pseudo_division_of_constant (q : K[X]) :
    wronskian_like_multivariate_polynomial_homogeneous G (C q) = derivative G * C (derivative q) := by
  simp [wronskian_like_multivariate_polynomial_homogeneous, coeff_derivative_constant]

theorem pseudo_division_one_is_zero : wronskian_like_multivariate_polynomial_homogeneous G 1 = 0 := by
  simpa using pseudo_division_of_constant G 1

theorem pseudo_division_self_is_zero : wronskian_like_multivariate_polynomial_homogeneous G G = 0 := by
  rw [wronskian_like_multivariate_polynomial_homogeneous, mul_comm, sub_self]

end Field

section Field

variable {K : Type} [Field K]

theorem pseudo_division_scalar_mul (G u : K[X][X]) (c : K) :
    wronskian_like_multivariate_polynomial_homogeneous G (C (C c) * u) = C (C c) * wronskian_like_multivariate_polynomial_homogeneous G u := by
  simp only [wronskian_like_multivariate_polynomial_homogeneous, coeff_derivative_const_const_mul, derivative_C_mul]
  ring

theorem pseudo_division_commutes_with_field_hom {L : Type} [Field L] (f : K →+* L) (G u : K[X][X]) :
    (wronskian_like_multivariate_polynomial_homogeneous G u).map (mapRingHom f) =
      wronskian_like_multivariate_polynomial_homogeneous (G.map (mapRingHom f)) (u.map (mapRingHom f)) := by
  simp [wronskian_like_multivariate_polynomial_homogeneous, derivative_map, pseudo_division_commutes_with_ring_hom]

end Field

section CommRing

variable {R : Type} [CommRing R]

theorem pseudo_division_alt_add (G P Q : R[X][X]) :
    iterated_wronskian_multivariate_polynomial_homogeneous G (P + Q) = iterated_wronskian_multivariate_polynomial_homogeneous G P + iterated_wronskian_multivariate_polynomial_homogeneous G Q := by
  simp only [iterated_wronskian_multivariate_polynomial_homogeneous, wronskian_like_multivariate_polynomial_homogeneous, coeff_derivative_additive, derivative_add]
  ring

theorem pseudo_division_alt_scalar_mul (G : R[X][X]) (c : R) (P : R[X][X]) :
    iterated_wronskian_multivariate_polynomial_homogeneous G (C (C c) * P) = C (C c) * iterated_wronskian_multivariate_polynomial_homogeneous G P := by
  simp only [iterated_wronskian_multivariate_polynomial_homogeneous, wronskian_like_multivariate_polynomial_homogeneous, coeff_derivative_const_const_mul, derivative_C_mul]
  ring

theorem pseudo_division_alt_linear_combination (G : R[X][X]) {ι : Type} (s : Finset ι) (v : ι → R) (m : ι → R[X][X]) :
    iterated_wronskian_multivariate_polynomial_homogeneous G (∑ k ∈ s, C (C (v k)) * m k) = ∑ k ∈ s, C (C (v k)) * iterated_wronskian_multivariate_polynomial_homogeneous G (m k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iterated_wronskian_multivariate_polynomial_homogeneous, wronskian_like_multivariate_polynomial_homogeneous, bidegree_preserved_under_coefficient_derivative]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, pseudo_division_alt_add, pseudo_division_alt_scalar_mul, ih]

theorem pseudo_division_alt_self_is_zero (G : R[X][X]) : iterated_wronskian_multivariate_polynomial_homogeneous G (derivative G) = 0 := by
  rw [iterated_wronskian_multivariate_polynomial_homogeneous, mul_comm, sub_self]

theorem pseudo_division_alt_commutes_with_ring_hom {K : Type} [CommRing K] (φ : R →+* K) (G u : R[X][X]) :
    (iterated_wronskian_multivariate_polynomial_homogeneous G u).map (mapRingHom φ) =
      iterated_wronskian_multivariate_polynomial_homogeneous (G.map (mapRingHom φ)) (u.map (mapRingHom φ)) := by
  simp [iterated_wronskian_multivariate_polynomial_homogeneous, wronskian_like_multivariate_polynomial_homogeneous, derivative_map, pseudo_division_commutes_with_ring_hom]

end CommRing

section Field

variable {K : Type} [Field K]

theorem pseudo_division_relation_preserved_under_hom {L : Type} [Field L] (f : K →+* L) {G u w : K[X][X]}
    (h : wronskian_divisibility G u w) :
    wronskian_divisibility (G.map (mapRingHom f)) (u.map (mapRingHom f)) (w.map (mapRingHom f)) := by
  unfold wronskian_divisibility at *
  rw [← pseudo_division_alt_commutes_with_ring_hom, h, Polynomial.map_mul]

theorem derivative_product_w_poly_identity (G₁ G₂ : K[X][X]) :
    wronskian_divisibility (G₁ * G₂) (derivative G₁ * G₂)
      (-(2 * (derivative G₁ * derivative G₂ *
          (derivative G₂ * bidegree_preserved_under_coefficient_derivative G₁ - bidegree_preserved_under_coefficient_derivative G₂ * derivative G₁))) +
        derivative G₂ * wronskian_like_multivariate_polynomial_homogeneous (G₁ * G₂) (derivative G₁) -
          derivative G₁ * wronskian_like_multivariate_polynomial_homogeneous (G₁ * G₂) (derivative G₂)) := by
  simp only [wronskian_divisibility, iterated_wronskian_multivariate_polynomial_homogeneous, wronskian_like_multivariate_polynomial_homogeneous, derivative_mul, derivative_add,
    coeff_derivative_product_rule, coeff_derivative_additive]
  ring

theorem monic_poly_derivative_nonzero_multivariate_polynomial_homogeneous {P : K[X][X]} (hP : P.Monic) (hk : 1 ≤ P.natDegree)
    (hc : (P.natDegree : K) ≠ 0) : derivative P ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk
  have h' := congrArg (coeff · m) h
  simp only [coeff_derivative, coeff_zero, ← hm, hP.coeff_natDegree, one_mul] at h'
  exact hc (by simpa [hm] using congrArg (coeff · 0) h')

end Field

end multivariate_polynomial_homogeneous
