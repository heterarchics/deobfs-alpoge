import Proofs.weighted_poly_irreducibility_2
import Proofs.witt_weighted_homogeneity

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open Polynomial

namespace permutation_agreement_data

theorem polynomial_sum_map_commute {R S M : Type} [Semiring R] [Semiring S] [AddCommMonoid M] (φ : R →+* S) (q : R[X])
    (F : ℕ → S → M) (hF : ∀ i, F i 0 = 0) : (q.map φ).sum F = q.sum fun i c => F i (φ c) := by
  rw [Polynomial.sum_def, Polynomial.sum_def,
    Finset.sum_subset (Polynomial.support_map_subset φ q) (fun i _ hi => by rw [notMem_support_iff.mp hi, hF])]
  exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_map]

theorem mvpoly_map_commutes_with_construction {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a N : ℕ) (G : R[X][X]) :
    MvPolynomial.map f (weighted_homogenization_irreducibility_height_bounds a N G) = weighted_homogenization_irreducibility_height_bounds a N (G.map (mapRingHom f)) := by
  simp (disch := simp) only [weighted_homogenization_irreducibility_height_bounds, polynomial_sum_map_commute, Polynomial.coe_mapRingHom]
  simp only [Polynomial.sum_def, map_sum, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X]

theorem weighted_homogeneity_of_construction {R : Type} [CommRing R] {a N : ℕ} {G : R[X][X]} (hG : weighted_shape_condition a N G) :
    (weighted_homogenization_irreducibility_height_bounds a N G).IsWeightedHomogeneous (weight_vector_irreducibility_height_bounds_3 a N) (2 * N * (a * N)) := by
  unfold weighted_homogenization_irreducibility_height_bounds
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have epsilon_bound_v2 : i ≤ N := hG.deg ▸ le_natDegree_of_mem_supp i hi
  have hj' : j ≤ a * (N - i) := (le_natDegree_of_mem_supp j hj).trans (hG.wt i)
  have hle : j + a * i ≤ a * N := by
    calc j + a * i ≤ a * (N - i) + a * i := Nat.add_le_add_right hj' _
      _ = a * N := by rw [← mul_add, Nat.sub_add_cancel epsilon_bound_v2]
  have h := (((MvPolynomial.isWeightedHomogeneous_C (weight_vector_irreducibility_height_bounds_3 a N) ((G.coeff i).coeff j)).mul
    ((MvPolynomial.isWeightedHomogeneous_X R (weight_vector_irreducibility_height_bounds_3 a N) 0).pow j)).mul
      ((MvPolynomial.isWeightedHomogeneous_X R (weight_vector_irreducibility_height_bounds_3 a N) 1).pow i)).mul
        ((MvPolynomial.isWeightedHomogeneous_X R (weight_vector_irreducibility_height_bounds_3 a N) 2).pow (2 * N * (a * N - a * i - j)))
  convert h using 1
  have kronecker_delta_index : weight_vector_irreducibility_height_bounds_3 a N 0 = 2 * N := rfl
  have period_matrix_col0 : weight_vector_irreducibility_height_bounds_3 a N 1 = 2 * N * a := rfl
  have between_points_inequality : weight_vector_irreducibility_height_bounds_3 a N 2 = 1 := rfl
  rw [kronecker_delta_index, period_matrix_col0, between_points_inequality, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, show j + a * i + k - a * i - j = k by omega]
  ring

end permutation_agreement_data

theorem ring_homomorphism_preservation : permutation_agreement_data := by
  intro p _ K _ _ a N G hG
  obtain ⟨-, C0, h0, h1, h2, h3⟩ :=
    permutation_agreement_data.witt_cond_of_weighted_homogeneous (p := p) (K := K) (permutation_agreement_data.weighted_homogeneity_of_construction hG)
  rw [permutation_agreement_data.mvpoly_map_commutes_with_construction] at h1 h2 h3
  exact ⟨C0, ⟨h0, h3⟩, h1, h2⟩

end bounded_height_framework.irreducibility_height_bounds
