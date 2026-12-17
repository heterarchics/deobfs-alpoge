module
public import Proofs.artin_hasse_witt_vectors

public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2

open Polynomial

private theorem poly_map_commutes (p : ℕ) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (a b : R) : f (fermat_quotient_sum p a b) = fermat_quotient_sum p (f a) (f b) := by
  simp only [fermat_quotient_sum, map_neg, map_sum, map_mul, map_pow, map_natCast]

private theorem poly_scalar_pullout (p : ℕ) {R : Type} [CommRing R] (c a b : R) :
    fermat_quotient_sum p (c * a) (c * b) = c ^ p * fermat_quotient_sum p a b := by
  simp only [fermat_quotient_sum, mul_neg, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun m hm => ?_)
  rw [← Nat.add_sub_cancel' (Finset.mem_Ioo.1 hm).2.le, pow_add, Nat.add_sub_cancel_left]
  ring

private theorem poly_nat_degree_bound_polynomial_filtration_monotone_multiplicative_group (p : ℕ) {R : Type} [CommRing R] (b d : R) :
    (fermat_quotient_sum p (X - C b) (C d)).natDegree ≤ p := by
  rw [fermat_quotient_sum, natDegree_neg]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [← C_pow]
  refine (natDegree_mul_C_le _ _).trans (natDegree_mul_le.trans ?_)
  rw [natDegree_natCast, zero_add]
  exact natDegree_pow_le.trans ((Nat.mul_le_mul_left _ (natDegree_X_sub_C_le b)).trans
    (by have := (Finset.mem_Ioo.1 hm).2; omega))

private theorem mv_poly_construction (hmul : artin_hasse_identity) {p : ℕ} (hp : p.Prime) :
    let r : MvPolynomial (Fin 3) ℤ := .X 0
    let b : MvPolynomial (Fin 3) ℤ := .X 1
    let s : MvPolynomial (Fin 3) ℤ := .X 2
    fermat_quotient_sum p r b = fermat_quotient_sum p b r ∧
      fermat_quotient_sum p r b + fermat_quotient_sum p s (r + b) = fermat_quotient_sum p s r + fermat_quotient_sum p (s + r) b := by
  intro r b s
  have hp0 : (p : MvPolynomial (Fin 3) ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have h := hmul p hp (MvPolynomial (Fin 3) ℤ)
  refine ⟨mul_left_cancel₀ hp0 ?_, mul_left_cancel₀ hp0 ?_⟩
  · rw [h, h]; ring
  · rw [mul_add, mul_add, h, h, h, h]; ring

theorem artin_hasse_properties_from_identity_polynomial_filtration_monotone_multiplicative_group_3 : artin_hasse_properties_from_identity_polynomial_filtration_monotone_multiplicative_group_2 := by
  intro hmul p hp R _
  obtain ⟨hsymm, h_finset_poly_bound⟩ := mv_poly_construction hmul hp
  refine ⟨fun S _ f a b => poly_map_commutes p f a b, fun a b => ?_, poly_scalar_pullout p,
    fun r b s => ?_, poly_nat_degree_bound_polynomial_filtration_monotone_multiplicative_group p⟩
  · simpa [poly_map_commutes] using congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, b, 0]) hsymm
  · have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) ![r, b, s]) h_finset_poly_bound
    simp only [map_add, poly_map_commutes] at h
    simpa using h

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2
