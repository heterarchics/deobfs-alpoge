module

public import Proofs.submodule_vertex_polynomial
public import Proofs.lattice_sublattice_norm
public import Proofs.trunc_matrix_polynomial

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.padic_submodule_bound

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial

theorem matrix_to_polynomial_coeff {K : Type} [Field K] (c : K) (e : ℕ) (i j : Fin e) :
    matrix_from_poly_coeffs !![1, -c; 0, 1] e i j = ((Polynomial.X - Polynomial.C c) ^ (j : ℕ)).coeff i := by
  have h0 : matrix_row_to_poly !![1, -c; 0, 1] 0 = Polynomial.X - Polynomial.C c := by
    simp [matrix_row_to_poly, sub_eq_add_neg]
  have h1 : matrix_row_to_poly !![1, -c; 0, 1] 1 = 1 := by
    simp [matrix_row_to_poly]
  simp only [matrix_from_poly_coeffs, h0, h1, one_pow, mul_one]

theorem binomial_expansion_coefficient_orthogonality {K : Type} [Field K] (c : K) (n i : ℕ) :
    ∑ j ∈ Finset.range (n + 1), ((Polynomial.X - Polynomial.C c) ^ j).coeff i * ((n.choose j : K) * c ^ (n - j)) =
      if i = n then 1 else 0 := by
  have h_binomial_expansion : (Polynomial.X : K[X]) ^ n = ∑ j ∈ Finset.range (n + 1), (Polynomial.X - Polynomial.C c) ^ j * Polynomial.C ((n.choose j : K) * c ^ (n - j)) := by
    have hX : (Polynomial.X : K[X]) = (Polynomial.X - Polynomial.C c) + Polynomial.C c := by ring
    conv_lhs => rw [hX]
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [C_mul, C_pow, map_natCast]
    ring
  have h := congrArg (fun p : K[X] => p.coeff i) h_binomial_expansion
  simp only [coeff_X_pow, finset_sum_coeff, coeff_mul_C] at h
  exact h.symm

theorem unipotent_matrix_power_inverse_product {K : Type} [Field K] (c : ℤ) (e : ℕ) :
    matrix_from_poly_coeffs !![1, -(c : K); 0, 1] e * matrix_map_int_to_ring K (binomial_falling_matrix c e e) = 1 := by
  ext i n
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [matrix_to_polynomial_coeff, matrix_map_int_to_ring, Matrix.map_apply, binomial_falling_matrix, Matrix.of_apply]
  push_cast
  let g : ℕ → K := fun j =>
    ((Polynomial.X - Polynomial.C (c : K)) ^ j).coeff (i : ℕ) * (((n : ℕ).choose j : K) * (c : K) ^ ((n : ℕ) - j))
  have hsum : ∑ j : Fin e, g j = ∑ j ∈ Finset.range (n + 1), g j := by
    rw [(Finset.sum_range g).symm]
    symm
    refine Finset.sum_subset (fun j hj => ?_) (fun j _ hj => ?_)
    · simp only [Finset.mem_range] at hj ⊢
      omega
    · simp only [Finset.mem_range, not_lt] at hj
      simp only [g]
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  refine (hsum.trans (binomial_expansion_coefficient_orthogonality (c : K) (n : ℕ) (i : ℕ))).trans ?_
  simp [Fin.ext_iff]

theorem unipotent_matrix_power_entry_decomposition {K : Type} [Field K] (c : ℤ) (b e : ℕ) :
    matrix_map_int_to_ring K (binomial_falling_matrix c b e) = trunc_times_inverse !![1, -(c : K); 0, 1] b e := by
  have hinv : (matrix_from_poly_coeffs !![1, -(c : K); 0, 1] e)⁻¹ = matrix_map_int_to_ring K (binomial_falling_matrix c e e) :=
    Matrix.inv_eq_right_inv (unipotent_matrix_power_inverse_product c e)
  rw [trunc_times_inverse, hinv]
  ext j n
  rw [Matrix.mul_apply]
  simp only [trunc, matrix_map_int_to_ring, Matrix.map_apply, binomial_falling_matrix, Matrix.of_apply]
  by_cases hj : (j : ℕ) < e
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro k _ hk
      have : (j : ℕ) ≠ k := fun h => hk (Fin.ext h.symm)
      simp [this]
    · simp
  · have hc : (n : ℕ).choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hz : ∀ k : Fin e, (if (j : ℕ) = k then (1 : K) else 0) = 0 := fun k => by
      have : (j : ℕ) ≠ k := by omega
      simp [this]
    simp [hz, hc]

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

theorem prime_basis_sequence_convergence (ℓ : Nat.Primes) {𝔟 : integral_element_structure A.M} (h_basis_le : 𝔟.bdd_above_condition) (b : ℕ) (m : Fin k) :
    Filter.Tendsto (fun e => (A.pl ℓ).T.rank_in_subset (submodule_from_node_exponent F ℓ 𝔟 b e m)) Filter.atTop
      (nhds (b * 𝔟.rank_in_subset - additive_combinatorics_sieve.valuation_at_height_one ℓ 𝔟 (F.node m : ZMod ℓ) b)) := by
  have hkv : additive_combinatorics_sieve.a1_2 ℓ (F.node m : ZMod ℓ) = ((F.node m : ℤ) : algebraic_closure_zmod ℓ) := by
    rw [additive_combinatorics_sieve.a1_2, ZMod.natCast_val, ZMod.cast_intCast]
    exact dvd_refl _
  have boolean_component_weight : matrix_from_fin3 (additive_combinatorics_sieve.zmod_to_one_point ℓ (F.node m : ZMod ℓ)) = !![1, -((F.node m : ℤ) : algebraic_closure_zmod ℓ); 0, 1] := by
    simp only [matrix_from_fin3, additive_combinatorics_sieve.zmod_to_one_point, OnePoint.elim_some, hkv]
  have hrk : ∀ e, finite_strict_complete_distance.is_pow_of_succ (M := (A.res ℓ).M) ((additive_combinatorics_sieve.basis_to_module_map ℓ 𝔟 e).map
      (trunc_times_inverse (matrix_from_fin3 (additive_combinatorics_sieve.zmod_to_one_point ℓ (F.node m : ZMod ℓ))) b e)) = (A.pl ℓ).T.rank_in_subset (submodule_from_node_exponent F ℓ 𝔟 b e m) := by
    intro e
    rw [submodule_from_node_exponent, ← additive_combinatorics_sieve.red_eq_pl ℓ (binomial_falling_matrix (F.node m) b e) (𝔟.b e), boolean_component_weight, unipotent_matrix_power_entry_decomposition]
    rfl
  have hlim : (b : ℝ) * 𝔟.rank_in_subset - additive_combinatorics_sieve.valuation_at_height_one ℓ 𝔟 (F.node m : ZMod ℓ) b =
      finite_strict_complete_distance.is_pow_of_succ (additive_combinatorics_sieve.field_supremum_map ℓ 𝔟 (F.node m : ZMod ℓ) b) := by
    unfold additive_combinatorics_sieve.valuation_at_height_one
    ring
  rw [hlim]
  exact (additive_combinatorics_sieve.tendsto_z_map ℓ 𝔟 (F.node m : ZMod ℓ) b).congr hrk

end spectral_character_approximation.arithmetic_geometry_heights.padic_submodule_bound
