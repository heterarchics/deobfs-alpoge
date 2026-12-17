import Proofs.hasse_derivative_lift

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence
open Polynomial

namespace commutes_with_map

variable {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

theorem commutes_with_polynomial_map_op_a (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    normalized_derivative_hensel_lift_main_2 n (g.map (φ : R →+* S)) = (normalized_derivative_hensel_lift_main_2 n g).map (φ : R →+* S) := by
  ext i
  simp [normalized_derivative_hensel_lift_main_2, Polynomial.coeff_smul, coeff_derivative, coeff_map, map_mul]

theorem commutes_with_polynomial_map_op_b (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    companion_matrix_hensel_lift_main_2_3 n (g.map (φ : R →+* S)) = (companion_matrix_hensel_lift_main_2_3 n g).map φ := by
  ext i j
  simp only [companion_matrix_hensel_lift_main_2_3, Matrix.of_apply, Matrix.map_apply, coeff_map]
  split_ifs <;> simp

omit [Algebra ℚ R] [Algebra ℚ S] in
theorem aeval_map_ring_hom_map_commutes_operations (φ : R →+* S) {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (p : R[X]) :
    aeval (M.map φ) (p.map φ) = (aeval M p).map φ := by
  have hc : (algebraMap S (Matrix (Fin n) (Fin n) S)).comp φ =
      φ.mapMatrix.comp (algebraMap R (Matrix (Fin n) (Fin n) R)) := by
    ext r i j
    simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.algebraMap_eq_diagonal,
      Matrix.map_apply, Matrix.diagonal_apply, Pi.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    split_ifs <;> simp
  rw [aeval_def, aeval_def, eval₂_map, hc, ← RingHom.mapMatrix_apply]
  exact (hom_eval₂ p _ φ.mapMatrix M).symm

theorem commutes_with_polynomial_map_op_c (φ : R →ₐ[ℚ] S) (n k : ℕ) (g : R[X]) :
    hasse_charpoly n k (g.map (φ : R →+* S)) = (hasse_charpoly n k g).map (φ : R →+* S) := by
  rw [hasse_charpoly, hasse_charpoly, commutes_with_polynomial_map_op_a, commutes_with_polynomial_map_op_b, hasseDeriv_map,
    ← Matrix.charpoly_map]
  congr 1
  exact aeval_map_ring_hom_map_commutes_operations (φ : R →+* S) _ _

theorem commutes_with_polynomial_map_op_d (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    hasse_derivative_list n (g.map (φ : R →+* S)) = (hasse_derivative_list n g).map φ := by
  induction n generalizing g with
  | zero => simp [hasse_derivative_list]
  | succ n ih =>
    simp only [hasse_derivative_list, List.map_append, List.map_map, List.map_flatMap, commutes_with_polynomial_map_op_a, ih,
      commutes_with_polynomial_map_op_c]
    have hc : (g.map (φ : R →+* S)).coeff = φ ∘ g.coeff := funext fun i => coeff_map _ _
    rw [hc]

theorem length_eq_factorial (n : ℕ) (g : R[X]) : (hasse_derivative_list n g).length + 1 = (n + 1).factorial := by
  induction n generalizing g with
  | zero => simp [hasse_derivative_list]
  | succ n ih =>
    obtain ⟨m, hm⟩ : ∃ m, (n + 1).factorial = m + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos (Nat.factorial_pos _)).symm⟩
    have h : ∀ q : R[X], (hasse_derivative_list n q).length = m := fun q => by have := ih q; omega
    simp only [hasse_derivative_list, List.length_append, List.length_map, List.length_range,
      List.length_flatMap, h, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [Nat.factorial_succ (n + 1), hm]
    ring

theorem commutes_with_tuple_map_op_a (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    monic_poly_from_coeffs_hensel_lift_main_2 (φ ∘ t) = (monic_poly_from_coeffs_hensel_lift_main_2 t).map (φ : R →+* S) := by
  simp [monic_poly_from_coeffs_hensel_lift_main_2, Polynomial.map_add, Polynomial.map_sum]

theorem commutes_with_tuple_map_op_b (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    reversed_hasse_list (φ ∘ t) = (reversed_hasse_list t).map φ := by
  have h2 : (-1) ^ d * (monic_poly_from_coeffs_hensel_lift_main_2 (φ ∘ t)).comp (1 - X) =
      ((-1) ^ d * (monic_poly_from_coeffs_hensel_lift_main_2 t).comp (1 - X)).map (φ : R →+* S) := by
    simp [commutes_with_tuple_map_op_a, Polynomial.map_mul, Polynomial.map_comp]
  rw [reversed_hasse_list, reversed_hasse_list, h2, commutes_with_tuple_map_op_a, commutes_with_polynomial_map_op_d, commutes_with_polynomial_map_op_d, List.map_append]

theorem length_bound {d : ℕ} (t : Fin d → R) : (reversed_hasse_list t).length ≤
    2 * (d + 1).factorial := by
  have h1 := length_eq_factorial d (monic_poly_from_coeffs_hensel_lift_main_2 t)
  have h2 := length_eq_factorial d ((-1) ^ d * (monic_poly_from_coeffs_hensel_lift_main_2 t).comp (1 - X))
  rw [reversed_hasse_list, List.length_append]
  omega

end commutes_with_map
end multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence
