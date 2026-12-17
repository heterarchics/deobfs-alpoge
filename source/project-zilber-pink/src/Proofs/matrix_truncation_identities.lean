module
public import Proofs.field_integral_step

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

theorem trunc_mul_trunc_composition {K : Type} [Field K] {q n e : ℕ} (h : q ≤ n ∨ e ≤ n) :
    trunc K q n * trunc K n e = trunc K q e := by
  ext i j
  simp only [Matrix.mul_apply, trunc]
  by_cases hij : (i : ℕ) = j
  · have hn : (i : ℕ) < n := by omega
    rw [Finset.sum_eq_single ⟨i, hn⟩]
    · simp [hij]
    · intro k _ hk
      have : (i : ℕ) ≠ k := fun h' => hk (Fin.ext h'.symm)
      simp [this]
    · simp
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : (i : ℕ) = k
    · have : (k : ℕ) ≠ j := fun h' => hij (hk.trans h')
      simp [this]
    · simp [hk]

theorem single_entry_sum_evaluation {K : Type} [Field K] (e i : ℕ) (b : K) (f : ℕ → K) :
    ∑ k : Fin e, (if i = (k : ℕ) then b else 0) * f k = if i < e then b * f i else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (if i = k then b else 0) * f k) e]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem matrix_trunc_recurrence {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) :
    left_J_negation g (e + 1) * trunc K (e + 1) e = bidiagonal_matrix (g 1 0) (g 1 1) e * left_J_negation g e := by
  ext i j
  have hj : (j : ℕ) < e := j.2
  set p : Polynomial K := matrix_row_to_poly g 0 ^ (j : ℕ) * matrix_row_to_poly g 1 ^ (e - 1 - j) with hp
  have hL : (left_J_negation g (e + 1) * trunc K (e + 1) e) i j = (matrix_row_to_poly g 1 * p).coeff i := by
    simp only [Matrix.mul_apply, trunc]
    rw [Finset.sum_eq_single (Fin.castSucc j)]
    · have he : e + 1 - 1 - (j : ℕ) = e - 1 - j + 1 := by omega
      simp only [left_J_negation, Fin.val_castSucc, ite_true, mul_one, he, pow_succ, hp]
      ring_nf
    · intro k _ hk
      have : (k : ℕ) ≠ j := fun h' => hk (Fin.ext h')
      simp [this]
    · simp
  have total_coeff_degree : p.natDegree ≤ e - 1 := by
    have h0 : (matrix_row_to_poly g 0).natDegree ≤ 1 := by
      unfold matrix_row_to_poly; compute_degree
    have h1 : (matrix_row_to_poly g 1).natDegree ≤ 1 := by
      unfold matrix_row_to_poly; compute_degree
    calc p.natDegree ≤ (matrix_row_to_poly g 0 ^ (j : ℕ)).natDegree + (matrix_row_to_poly g 1 ^ (e - 1 - j)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ (j : ℕ) * 1 + (e - 1 - j) * 1 :=
          add_le_add (Polynomial.natDegree_pow_le_of_le _ h0) (Polynomial.natDegree_pow_le_of_le _ h1)
      _ = e - 1 := by omega
  have hR : (bidiagonal_matrix (g 1 0) (g 1 1) e * left_J_negation g e) i j =
      (∑ k : Fin e, (if (i : ℕ) = (k : ℕ) + 1 then g 1 0 else 0) * p.coeff k) +
        ∑ k : Fin e, (if (i : ℕ) = (k : ℕ) then g 1 1 else 0) * p.coeff k := by
    simp only [Matrix.mul_apply, bidiagonal_matrix, left_J_negation, add_mul, Finset.sum_add_distrib, hp]
  rw [hL, hR, single_entry_sum_evaluation e i (g 1 1) (fun k => p.coeff k)]
  have h_linear_map : matrix_row_to_poly g 1 = Polynomial.C (g 1 0) * Polynomial.X + Polynomial.C (g 1 1) := rfl
  rw [h_linear_map, add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  have h_second_in_k0 : (if (i : ℕ) < e then g 1 1 * p.coeff i else 0) = g 1 1 * p.coeff i := by
    split_ifs with hi
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  rw [h_second_in_k0]
  congr 1
  rcases Nat.eq_zero_or_pos (i : ℕ) with kernel_preservation_bounded_height_polynomials_and_eigenform_existence | h_place_pos
  · rw [kernel_preservation_bounded_height_polynomials_and_eigenform_existence, Polynomial.coeff_X_mul_zero, mul_zero]
    exact (Finset.sum_eq_zero fun k _ => by simp).symm
  · obtain ⟨n, hn⟩ : ∃ n, (i : ℕ) = n + 1 := ⟨(i : ℕ) - 1, by omega⟩
    rw [hn, Polynomial.coeff_X_mul]
    have kernel_nonzero : n < e := by have := i.2; omega
    rw [Finset.sum_eq_single ⟨n, kernel_nonzero⟩]
    · simp
    · intro k _ hk
      have : n ≠ (k : ℕ) := fun h' => hk (Fin.ext h'.symm)
      simp [this]
    · simp

theorem matrix_trunc_ratio_identity {K : Type} [Field K] {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q e : ℕ) :
    trunc_times_inverse g q (e + 1) * bidiagonal_matrix (g 1 0) (g 1 1) e = trunc_times_inverse g q e := by
  have h1 : IsUnit (left_J_negation g (e + 1)).det := isUnit_iff_ne_zero.2 (matrix_map_det_nonzero hg (e + 1))
  have h0 : IsUnit (left_J_negation g e).det := isUnit_iff_ne_zero.2 (matrix_map_det_nonzero hg e)
  have key : (left_J_negation g (e + 1))⁻¹ * bidiagonal_matrix (g 1 0) (g 1 1) e = trunc K (e + 1) e * (left_J_negation g e)⁻¹ := by
    calc (left_J_negation g (e + 1))⁻¹ * bidiagonal_matrix (g 1 0) (g 1 1) e
        = (left_J_negation g (e + 1))⁻¹ * bidiagonal_matrix (g 1 0) (g 1 1) e * (left_J_negation g e * (left_J_negation g e)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ h0, Matrix.mul_one]
      _ = (left_J_negation g (e + 1))⁻¹ * (bidiagonal_matrix (g 1 0) (g 1 1) e * left_J_negation g e) * (left_J_negation g e)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = (left_J_negation g (e + 1))⁻¹ * (left_J_negation g (e + 1) * trunc K (e + 1) e) * (left_J_negation g e)⁻¹ := by
          rw [matrix_trunc_recurrence]
      _ = trunc K (e + 1) e * (left_J_negation g e)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1, Matrix.one_mul]
  unfold trunc_times_inverse
  rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc, trunc_mul_trunc_composition (Or.inr (Nat.le_succ e))]

theorem map_commutation_sub {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (s : OnePoint K) (q e : ℕ) (S : M.Sub (Fin e)) :
    S.map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations s) q e) = (S.preimage_2 (left_J_negation (one_point_matrix_matrix_step_filtration_foundations s) e)).map (trunc K q e) := by
  have hu : IsUnit (left_J_negation (one_point_matrix_matrix_step_filtration_foundations s) e).det :=
    isUnit_iff_ne_zero.2 (matrix_map_det_nonzero (by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero) e)
  unfold trunc_times_inverse
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu)]

namespace reduction_data_field_valuation_galois
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}
  (Z : reduction_data_field_valuation_galois B ι R)

theorem monotone_z_map (𝔟 : integral_element_structure M) (x : OnePoint (algebraic_closure_zmod P)) (q : ℕ) :
    Monotone fun e => (Z.basis_to_module_map 𝔟 e).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations x) q e) := by
  have hg : (one_point_matrix_matrix_step_filtration_foundations x).det ≠ 0 := by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero
  refine monotone_nat_of_le_succ fun e => ?_
  have hmul := Z.restrict_basis_is_basis 𝔟 ((one_point_matrix_matrix_step_filtration_foundations x) 1 0) ((one_point_matrix_matrix_step_filtration_foundations x) 1 1) e
  calc (Z.basis_to_module_map 𝔟 e).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations x) q e)
      = ((Z.basis_to_module_map 𝔟 e).map (bidiagonal_matrix ((one_point_matrix_matrix_step_filtration_foundations x) 1 0) ((one_point_matrix_matrix_step_filtration_foundations x) 1 1) e)).map
          (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations x) q (e + 1)) := by
        rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matrix_trunc_ratio_identity hg]
    _ ≤ (Z.basis_to_module_map 𝔟 (e + 1)).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations x) q (e + 1)) := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ hmul

theorem z_bound_by_sup {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) (x : OnePoint (algebraic_closure_zmod P)) (q : ℕ) :
    Z.field_supremum_map 𝔟 x q ≤ (Z.restrict_basis 𝔟).cons_vector (one_point_matrix_matrix_step_filtration_foundations x) q := by
  refine iSup_le fun e => ?_
  rw [map_commutation_sub]
  unfold integral_element_structure.cons_vector
  exact le_iSup_of_le e (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono _ ((Z.restrict_basis_properties h).2.2.2 e)))

theorem tendsto_z_map (𝔟 : integral_element_structure M) (x : OnePoint (algebraic_closure_zmod P)) (q : ℕ) :
    Filter.Tendsto (fun e => finite_strict_complete_distance.theta_log_map (M := R) ((Z.basis_to_module_map 𝔟 e).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations x) q e)))
      Filter.atTop (nhds (finite_strict_complete_distance.theta_log_map (Z.field_supremum_map 𝔟 x q))) := by
  have hmono := Z.monotone_z_map 𝔟 x q
  have hle : ∀ e, (Z.basis_to_module_map 𝔟 e).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations x) q e) ≤ Z.field_supremum_map 𝔟 x q :=
    fun e => le_iSup (fun e => (Z.basis_to_module_map 𝔟 e).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations x) q e)) e
  obtain ⟨b, hb, ht⟩ := finite_strict_complete_distance.rank_monotone_limit_exists _ hmono ⟨finite_strict_complete_distance.theta_log_map (Z.field_supremum_map 𝔟 x q), by
    rintro _ ⟨e, rfl⟩; exact finite_strict_complete_distance.val_strictMono_x.monotone (hle e)⟩
  have h1 : finite_strict_complete_distance.theta_log_map (Z.field_supremum_map 𝔟 x q) ≤ finite_strict_complete_distance.theta_log_map b := finite_strict_complete_distance.val_strictMono_x.monotone (iSup_le hb)
  have h2 : finite_strict_complete_distance.theta_log_map b ≤ finite_strict_complete_distance.theta_log_map (Z.field_supremum_map 𝔟 x q) :=
    le_of_tendsto' ht fun e => finite_strict_complete_distance.val_strictMono_x.monotone (hle e)
  rwa [le_antisymm h2 h1] at ht

end reduction_data_field_valuation_galois

end additive_combinatorics_sieve.Field
