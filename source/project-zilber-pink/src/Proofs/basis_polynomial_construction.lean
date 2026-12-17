module

public import Proofs.valuation_degree_subadditivity
public import Proofs.coeff_scalar_step

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve
namespace basis_polynomial_construction
open entropy_decomposition_determinant Polynomial

section monotone_column_assignment
variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (s : Fin k → ℕ) (e : ℕ)

def integer_pair_extraction (v : Fin k) (a : Fin 2) : ℤ × ℤ := (E.parameterized_level_map v a 0, E.parameterized_level_map v a 1)

def pair_eval (v : Fin k) (a : Fin 2) : ℚ × ℚ := (E.g v a 0, E.g v a 1)

def complementary_degree_offset (v : Fin k) : ℕ := 3 * s v + e - 2 * ∑ u, s u - 1

def basis_polynomial {R : Type} [CommRing R] (q : Fin k → Fin 2 → R × R) (p : Σ v, Fin (s v)) : R[X] :=
  linear_poly_from_pair (q p.1 0) ^ (p.2 : ℕ) * linear_poly_from_pair (q p.1 1) ^ (complementary_degree_offset s e p.1 - p.2) *
    ∏ u ∈ Finset.univ.erase p.1, linear_poly_from_pair (q u 0) ^ (3 * s u)

def block_matrix : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) ℤ := fun r c =>
  Sum.elim (fun j : Fin e => ((∏ v, linear_poly_from_pair (integer_pair_extraction E v 0) ^ s v) * X ^ (j : ℕ)).coeff r)
    (fun p => (basis_polynomial s e (integer_pair_extraction E) p).coeff r) c

variable {s e}

theorem degree_sum_identity (he : 2 * ∑ v, s v + 1 ≤ e) (p : Σ v, Fin (s v)) :
    (p.2 : ℕ) + (complementary_degree_offset s e p.1 - p.2) + ∑ u ∈ Finset.univ.erase p.1, 3 * s u = e + ∑ v, s v - 1 := by
  have h1 := Finset.sum_erase_add Finset.univ (fun u => 3 * s u) (Finset.mem_univ p.1)
  have h2 : ∑ u, 3 * s u = 3 * ∑ u, s u := by rw [Finset.mul_sum]
  have h3 : s p.1 ≤ ∑ u, s u := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have h4 := p.2.2
  unfold complementary_degree_offset
  omega

theorem basis_polynomial_nat_degree_bound {R : Type} [CommRing R] (he : 2 * ∑ v, s v + 1 ≤ e) (q : Fin k → Fin 2 → R × R)
    (p : Σ v, Fin (s v)) : (basis_polynomial s e q p).natDegree ≤ e + ∑ v, s v - 1 := by
  rw [← degree_sum_identity he p]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add
    (linear_poly_pow_natDegree _ _) (linear_poly_pow_natDegree _ _))) (product_linear_poly_natDegree _ _ _))

theorem basis_polynomial_reflect {R : Type} [CommRing R] (he : 2 * ∑ v, s v + 1 ≤ e) (q : Fin k → Fin 2 → R × R)
    (p : Σ v, Fin (s v)) :
    reflect (e + ∑ v, s v - 1) (basis_polynomial s e q p) = basis_polynomial s e (fun v a => ((q v a).2, (q v a).1)) p := by
  rw [← degree_sum_identity he p, basis_polynomial, basis_polynomial, reflect_mul _ _ (natDegree_mul_le.trans (Nat.add_le_add
    (linear_poly_pow_natDegree _ _) (linear_poly_pow_natDegree _ _))) (product_linear_poly_natDegree _ _ _),
    reflect_mul _ _ (linear_poly_pow_natDegree _ _) (linear_poly_pow_natDegree _ _), reflect_linear_poly_pow,
    reflect_linear_poly_pow, reflect_product_linear_poly_powers]

variable (s e)

theorem integer_to_rational_polynomial_map (v : Fin k) (a : Fin 2) :
    (linear_poly_from_pair (integer_pair_extraction E v a)).map (Int.castRingHom ℚ) = linear_poly_from_pair (pair_eval E v a) := by
  simp [linear_poly_from_pair, integer_pair_extraction, pair_eval, E.cast v, matrix_map_int_to_ring]

theorem product_formula_filtration_interpolation : product_polynomial_from_edges E s = ∏ v, linear_poly_from_pair (pair_eval E v 0) ^ s v := rfl

theorem matrix_inl_column_identity (r : Fin (e + ∑ v, s v)) (j : Fin e) :
    matrix_map_int_to_ring ℚ (block_matrix E s e) r (Sum.inl j) = matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (product_polynomial_from_edges E s) e (e + ∑ v, s v) r j := by
  have h : ((∏ v, linear_poly_from_pair (integer_pair_extraction E v 0) ^ s v) * X ^ (j : ℕ)).map (Int.castRingHom ℚ) =
      product_polynomial_from_edges E s * X ^ (j : ℕ) := by
    simp [Polynomial.map_prod, integer_to_rational_polynomial_map, product_formula_filtration_interpolation]
  simp only [matrix_map_int_to_ring, Matrix.map_apply, block_matrix, Sum.elim_inl, matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations]
  rw [← h, coeff_map]
  simp

theorem matrix_inr_column_identity (r : Fin (e + ∑ v, s v)) (p : Σ v, Fin (s v)) :
    matrix_map_int_to_ring ℚ (block_matrix E s e) r (Sum.inr p) = (basis_polynomial s e (pair_eval E) p).coeff r := by
  have h : (basis_polynomial s e (integer_pair_extraction E) p).map (Int.castRingHom ℚ) = basis_polynomial s e (pair_eval E) p := by
    simp [basis_polynomial, Polynomial.map_prod, integer_to_rational_polynomial_map]
  simp only [matrix_map_int_to_ring, Matrix.map_apply, block_matrix, Sum.elim_inr]
  rw [← h, coeff_map]
  simp

theorem matrix_determinant_decomposition (x : Fin e ⊕ (Σ v, Fin (s v)) → A.M.W) :
    multiplicative_action_instance A.M.W (matrix_map_int_to_ring ℚ (block_matrix E s e)) x =
      multiplicative_action_instance A.M.W (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (product_polynomial_from_edges E s) e (e + ∑ v, s v)) (fun j => x (Sum.inl j)) +
        ∑ p, coeff_scalar_family (e + ∑ v, s v) (basis_polynomial s e (pair_eval E) p) (x (Sum.inr p)) := by
  funext r
  simp only [mulVec_apply_x, Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, coeff_scalar_family, matrix_inl_column_identity,
    matrix_inr_column_identity]

end monotone_column_assignment

end basis_polynomial_construction

end additive_combinatorics_sieve
