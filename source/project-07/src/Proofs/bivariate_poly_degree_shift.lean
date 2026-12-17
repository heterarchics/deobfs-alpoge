module
public import Proofs.hilbert_irreducibility_bivariate

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations
open Polynomial

private lemma degree_le_monotone_bivariate_poly_degree_shift {G : ℚ[X][X]} {r s : ℕ} (hrs : r ≤ s) (hG : bivariate_poly_degree_bound_bivariate_poly_degree_shift G r) :
    bivariate_poly_degree_bound_bivariate_poly_degree_shift G s :=
  fun i j h => hG i j (by omega)

private lemma degree_le_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℚ[X][X]} {r : ℕ}
    (hf : ∀ k ∈ s, bivariate_poly_degree_bound_bivariate_poly_degree_shift (f k) r) : bivariate_poly_degree_bound_bivariate_poly_degree_shift (∑ k ∈ s, f k) r := by
  intro i j h
  rw [finsetSum_coeff, finsetSum_coeff]
  exact Finset.sum_eq_zero fun k hk => hf k hk i j h

private lemma degree_le_add_bivariate_poly_degree_shift {G H : ℚ[X][X]} {r : ℕ} (hG : bivariate_poly_degree_bound_bivariate_poly_degree_shift G r) (hH : bivariate_poly_degree_bound_bivariate_poly_degree_shift H r) :
    bivariate_poly_degree_bound_bivariate_poly_degree_shift (G + H) r := by
  intro i j h
  rw [coeff_add, coeff_add, hG i j h, hH i j h, add_zero]

private lemma degree_le_mul {G H : ℚ[X][X]} {r s : ℕ} (hG : bivariate_poly_degree_bound_bivariate_poly_degree_shift G r) (hH : bivariate_poly_degree_bound_bivariate_poly_degree_shift H s) :
    bivariate_poly_degree_bound_bivariate_poly_degree_shift (G * H) (r + s) := by
  intro i j h
  rw [coeff_mul, finsetSum_coeff]
  refine Finset.sum_eq_zero fun kl exists_compatible_beta => ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun extended_model hmn => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at exists_compatible_beta hmn
  by_cases h1 : r < kl.1 + extended_model.1
  · rw [hG _ _ h1, zero_mul]
  · rw [hH kl.2 extended_model.2 (by omega), mul_zero]

private lemma degree_le_const_const (c : ℚ) : bivariate_poly_degree_bound_bivariate_poly_degree_shift (C (C c)) 0 := by
  intro i j h
  rw [coeff_C]
  split_ifs with hi
  · subst hi
    rw [coeff_C]
    exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega)
  · rfl

private lemma degree_le_C_X : bivariate_poly_degree_bound_bivariate_poly_degree_shift (C X) 1 := by
  intro i j h
  rw [coeff_C]
  split_ifs with hi
  · subst hi
    rw [coeff_X]
    exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega)
  · rfl

private lemma degree_le_X : bivariate_poly_degree_bound_bivariate_poly_degree_shift (X : ℚ[X][X]) 1 := by
  intro i j h
  rw [coeff_X]
  split_ifs with hi
  · subst hi
    rw [coeff_one]
    exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega)
  · rfl

private lemma degree_le_pow {G : ℚ[X][X]} {r : ℕ} (hG : bivariate_poly_degree_bound_bivariate_poly_degree_shift G r) (n : ℕ) :
    bivariate_poly_degree_bound_bivariate_poly_degree_shift (G ^ n) (n * r) := by
  induction n with
  | zero => simpa using degree_le_const_const 1
  | succ n ih => simpa [pow_succ, Nat.succ_mul] using degree_le_mul ih hG

private lemma double_polynomial_expansion (G : ℚ[X][X]) :
    G = ∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support, C (C ((G.coeff i).coeff j)) * (C X) ^ j * X ^ i := by
  calc G = ∑ i ∈ G.support, C (G.coeff i) * X ^ i := G.as_sum_support_C_mul_X_pow
    _ = _ := Finset.sum_congr rfl fun i _ => by
      conv_lhs => rw [(G.coeff i).as_sum_support_C_mul_X_pow]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow]

private def shift_bivariate_poly_degree_shift_2 (a b : ℚ) : ℚ[X][X] →+* ℚ[X][X] :=
  (compRingHom (X + C (C b))).comp (mapRingHom (compRingHom (X + C a)))

private lemma shift_eq_def (G : ℚ[X][X]) (a b : ℚ) : shift G a b = shift_bivariate_poly_degree_shift_2 a b G := rfl

private lemma shift_const_const (a b c : ℚ) : shift_bivariate_poly_degree_shift_2 a b (C (C c)) = C (C c) := by
  simp [shift_bivariate_poly_degree_shift_2]

private lemma shift_C_X (a b : ℚ) : shift_bivariate_poly_degree_shift_2 a b (C X) = C X + C (C a) := by
  simp [shift_bivariate_poly_degree_shift_2]

private lemma shift_X_bivariate_poly_degree_shift (a b : ℚ) : shift_bivariate_poly_degree_shift_2 a b X = X + C (C b) := by
  simp [shift_bivariate_poly_degree_shift_2]

theorem shift_preserves_degree_bound_bivariate_poly_degree_shift_2 : shift_preserves_degree_bound_bivariate_poly_degree_shift_3 := by
  intro G a b r hG
  rw [shift_eq_def, double_polynomial_expansion G, map_sum]
  refine degree_le_finset_sum fun i _ => ?_
  rw [map_sum]
  refine degree_le_finset_sum fun j hj => ?_
  have hij : i + j ≤ r := by
    by_contra h
    exact (mem_support_iff.mp hj) (hG i j (by omega))
  rw [map_mul, map_mul, map_pow, map_pow, shift_const_const, shift_C_X, shift_X_bivariate_poly_degree_shift]
  have hx : bivariate_poly_degree_bound_bivariate_poly_degree_shift (C X + C (C a) : ℚ[X][X]) 1 :=
    degree_le_add_bivariate_poly_degree_shift degree_le_C_X (degree_le_monotone_bivariate_poly_degree_shift (by omega) (degree_le_const_const a))
  have hy : bivariate_poly_degree_bound_bivariate_poly_degree_shift (X + C (C b) : ℚ[X][X]) 1 :=
    degree_le_add_bivariate_poly_degree_shift degree_le_X (degree_le_monotone_bivariate_poly_degree_shift (by omega) (degree_le_const_const b))
  refine degree_le_monotone_bivariate_poly_degree_shift ?_
    (degree_le_mul (degree_le_mul (degree_le_const_const _) (degree_le_pow hx j))
      (degree_le_pow hy i))
  omega

end bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations
