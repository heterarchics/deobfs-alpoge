module
public import Proofs.qexp_companion_eisenstein

@[expose] public section
namespace valuation_height_bounds_4



private theorem comm_ring_hom_map_commutes_with_poly_construction {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (l : ℕ)
    (t : R) : (companion_matrix_valuation_height_bounds_5 l t).map f = companion_matrix_valuation_height_bounds_5 l (f t) := by
  ext s i
  simp only [companion_matrix_valuation_height_bounds_5, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

private theorem comm_ring_hom_map_commutes_with_matrix_poly_construction {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (l : ℕ)
    (t : R) (g : Fin l → R) : (det_matrix_from_remainders l t g).map f = det_matrix_from_remainders l (f t) (f ∘ g) := by
  change f.mapMatrix (det_matrix_from_remainders l t g) = _
  simp only [det_matrix_from_remainders, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← comm_ring_hom_map_commutes_with_poly_construction f l t, ← RingHom.mapMatrix_apply, ← map_pow]
  ext s i
  simp [Matrix.smul_apply]

theorem charpoly_of_matrix_poly_construction {R : Type*} [CommRing R] {l : ℕ}
    {Q : Polynomial (MvPolynomial (Option (Fin l)) ℤ)}
    (hQ : (det_matrix_from_remainders l (MvPolynomial.X none) fun r => MvPolynomial.X (some r)).charpoly =
        Polynomial.X ^ l - Polynomial.C (∑ r : Fin l,
          MvPolynomial.X none ^ (r : ℕ) * MvPolynomial.X (some r) ^ l) +
        (l : Polynomial (MvPolynomial (Option (Fin l)) ℤ)) * Q) (t : R) (g : Fin l → R) :
    (det_matrix_from_remainders l t g).charpoly =
      Polynomial.X ^ l - Polynomial.C (∑ r : Fin l, t ^ (r : ℕ) * g r ^ l) +
        (l : Polynomial R) *
          Q.map (MvPolynomial.eval₂Hom (Int.castRingHom R) fun i => Option.elim i t g) := by
  set φ := MvPolynomial.eval₂Hom (Int.castRingHom R) fun i : Option (Fin l) => Option.elim i t g
  have hM : (det_matrix_from_remainders l (MvPolynomial.X none) fun r => MvPolynomial.X (some r)).map φ =
      det_matrix_from_remainders l t g := by
    rw [comm_ring_hom_map_commutes_with_matrix_poly_construction]
    congr 1 <;> simp [φ, Function.comp_def]
  rw [← hM, Matrix.charpoly_map, hQ]
  simp only [map_sum, map_mul, map_pow, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_mul, Polynomial.map_natCast, add_left_inj, sub_right_inj]
  rw [← Polynomial.coe_mapRingHom, map_sum]
  exact Finset.sum_congr rfl fun x _ => by simp [φ]

end valuation_height_bounds_4
