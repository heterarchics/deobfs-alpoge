module
public import Proofs.unipotent_matrix_coefficients
public import Proofs.padic_val_product_bounds
public import Proofs.shifted_poly_coefficient
public import Proofs.resultant_ring_map
public import Proofs.lattice_truncation
public import Proofs.trunc_coeff_matrix
public import Proofs.coeff_vector_degree_bound

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.padic_submodule_bound

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial

namespace subresultant_dual_basis_identities

theorem coeff_sum_shift_identity_house_bound_infrastructure {K : Type} [CommRing K] (Q G : K[X]) {n r : ℕ} (hr : r < n) :
    ∑ j : Fin n, (Q * Polynomial.X ^ (j : ℕ)).coeff r * G.coeff j = (Q * G).coeff r := by
  rw [mul_comm Q G, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => G.coeff a * Q.coeff c)]
  simp only [Fin.sum_univ_eq_sum_range (fun j => (Q * Polynomial.X ^ j).coeff r * G.coeff j) n]
  simp_rw [coeff_mul_X_pow', ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hs : (Finset.range n).filter (fun j => j ≤ r) = Finset.range (r + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem resultant_multiplicative {K : Type} [CommRing K] (Q R : K[X]) (n : ℕ) :
    poly_coeff_matrix_matrix_step_filtration_foundations Q n n * poly_coeff_matrix_matrix_step_filtration_foundations R n n = poly_coeff_matrix_matrix_step_filtration_foundations (Q * R) n n := by
  ext r i
  simp only [Matrix.mul_apply, poly_coeff_matrix_matrix_step_filtration_foundations]
  rw [coeff_sum_shift_identity_house_bound_infrastructure Q (R * Polynomial.X ^ (i : ℕ)) r.2, mul_assoc]

theorem subresultant_map_commutes (q : ℤ[X]) (e e' : ℕ) :
    matrix_map_int_to_ring ℚ (poly_coeff_matrix_matrix_step_filtration_foundations q e e') = poly_coeff_matrix_matrix_step_filtration_foundations (q.map (Int.castRingHom ℚ)) e e' := by
  rw [← matrix_step_filtration_foundations.poly_resultant_commutes_with_ring_map]
  rfl

theorem submodule_map_le_span {R : Type} [CommRing R] {N : matroid_structure_entropy_decomposition_determinant_4 R} {ι J : Type} [Fintype ι] [Fintype J]
    [DecidableEq ι] [DecidableEq J] (v : J) (T : J → N.Sub ι) :
    (T v).map (ite_choice R (fun i : ι => (i, v)))ᵀ ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x T := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.2 fun j => ?_
  by_cases hj : j = v
  · subst hj
    convert hx using 1
    funext i
    rw [mulVec_apply_x, Finset.sum_eq_single i]
    · simp [ite_choice, Matrix.transpose_apply]
    · intro c _ hc
      simp [ite_choice, Matrix.transpose_apply, Ne.symm hc]
    · simp
  · have h0 : (fun i => base_tag_true N.W (ite_choice R (fun i : ι => (i, v)))ᵀ x (i, j)) = 0 := by
      funext i
      rw [mulVec_apply_x]
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [ite_choice, Matrix.transpose_apply, hj]
    rw [h0]
    exact (T j).1.zero_mem

theorem unit_vector_dot_dual_basis_eq_one {b k : ℕ} (m : Fin k) :
    column_selector_matrix (Fin b) m * (ite_choice ℤ (fun i : Fin b => (i, m)))ᵀ = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (i, m)]
  · by_cases h : i = i' <;> simp [column_selector_matrix, ite_choice, Matrix.transpose_apply, h]
  · intro c _ hc
    simp [column_selector_matrix, ite_choice, Matrix.transpose_apply, hc]
  · simp

theorem low_vector_dot_dual_basis_eq_zero {b k : ℕ} (m : Fin k) :
    low (Fin b) m * (ite_choice ℤ (fun i : Fin b => (i, m)))ᵀ = 0 := by
  ext p i
  rw [low, Matrix.diagonal_mul]
  by_cases h : p = (i, m)
  · subst h
    simp
  · simp [ite_choice, Matrix.transpose_apply, h]

theorem dual_basis_mul_matrix_eq_node {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k) (b e : ℕ) (v : Fin k) :
    ite_choice ℤ (fun i : Fin b => (i, v)) * F.binomial_matrix_step_function_and_node_energy b e = binomial_falling_matrix (F.node v) b e := by
  ext j n
  rw [Matrix.mul_apply, Finset.sum_eq_single (j, v)]
  · simp [ite_choice, labeled_edge_structure.binomial_matrix_step_function_and_node_energy, binomial_falling_matrix]
  · intro c _ hc
    simp [ite_choice, hc]
  · simp

end subresultant_dual_basis_identities

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

namespace subresultant_dual_basis_identities

theorem E_g_eq_algebraMap (m : Fin k) : F.E.g m = !![1, -(F.node m : ℚ); 0, 1] := by
  rw [F.E.cast m, F.degree_shifted_eq m]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spectral_character_approximation.arithmetic_geometry_heights.foldr_update, matrix_map_int_to_ring]

theorem basis_map_le_bound (𝔟 : integral_element_structure A.M) (b e : ℕ) (m : Fin k) :
    (𝔟.b e).map (matrix_map_int_to_ring ℚ (binomial_falling_matrix (F.node m) b e)) ≤ 𝔟.truncation_submodule (F.E.g m) b := by
  rw [unipotent_matrix_power_entry_decomposition, ← E_g_eq_algebraMap F m, trunc_times_inverse, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
  have hu : IsUnit (matrix_from_poly_coeffs (F.E.g m) e).det :=
    isUnit_iff_ne_zero.mpr (matrix_step_filtration_foundations.charpoly_coeff_vector_truncation.matrix_map_det_nonzero (F.E.det m) e)
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu)]
  unfold integral_element_structure.truncation_submodule
  exact le_iSup (fun e => ((𝔟.b e).preimage_2 (matrix_from_poly_coeffs (F.E.g m) e)).map (trunc ℚ b e)) e

end subresultant_dual_basis_identities

open subresultant_dual_basis_identities in
theorem local_bound_le_global_bound (ℓ : Nat.Primes) (𝔟 : integral_element_structure A.M) (b e : ℕ) (m : Fin k) :
    submodule_from_node_exponent F ℓ 𝔟 b e m ≤ submodule_from_vertex F ℓ 𝔟 b m :=
  (A.homomorphism_commutes_with_map ℓ _ _).trans ((A.stab_preserved_under ℓ).monotone (basis_map_le_bound F 𝔟 b e m))

open subresultant_dual_basis_identities in
theorem le_sub_multiplicative_closure_padic_submodule_bound_2 (ℓ : Nat.Primes) (𝔟 : integral_element_structure A.M) (b e : ℕ) :
    submodule_from_exponent F ℓ 𝔟 b e ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x (submodule_from_vertex F ℓ 𝔟 b) := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_supr_eq_inf_comap]
  refine Finset.le_inf fun v _ => ?_
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2]
  unfold submodule_from_exponent
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, dual_basis_mul_matrix_eq_node]
  exact local_bound_le_global_bound F ℓ 𝔟 b e v

open subresultant_dual_basis_identities in
theorem le_sub_multiplicative_closure_padic_submodule_bound_3 (ℓ : Nat.Primes) (𝔟 : integral_element_structure A.M) (b i : ℕ) :
    closure_approximable_set F ℓ 𝔟 b i ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x (submodule_from_vertex F ℓ 𝔟 b) := by
  unfold closure_approximable_set
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.sub_supr_monotone fun v => ?_
  unfold submodule_from_vertex
  refine (A.homomorphism_commutes_with_map ℓ _ _).trans ((A.stab_preserved_under ℓ).monotone ?_)
  rw [subresultant_map_commutes]
  exact 𝔟.map_le_self_filtration_winding_number_lattice_3 (F.E.det v) _ b

open subresultant_dual_basis_identities partial_product_composition_coefficients in
theorem combined_bound_via_low_projection (ℓ : Nat.Primes) (𝔟 : integral_element_structure A.M) {b i : ℕ} (main_hypothesis_chain_two_unconditional : b ≤ i) {e' e : ℕ}
    (he : e' + k * b ≤ e) (m : Fin k) :
    (submodule_from_node_exponent F ℓ 𝔟 b e' m ⊔ (submodule_from_vertex F ℓ 𝔟 b m).map (poly_coeff_matrix_matrix_step_filtration_foundations (node_polynomial_product_padic_submodule_bound F b i m) b b)).map
        (poly_coeff_matrix_matrix_step_filtration_foundations (product_polynomial_over_nodes F b m) b b) ≤
      ((submodule_from_exponent F ℓ 𝔟 b e ⊔ closure_approximable_set F ℓ 𝔟 b i) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (low (Fin b) m) ⊥).map
        (column_selector_matrix (Fin b) m) := by
  have hB : (A.stab_preserved_under ℓ (𝔟.b e')).map (poly_coeff_matrix_matrix_step_filtration_foundations (partial_product_minimal_polynomial F b m) e' e) ≤ A.stab_preserved_under ℓ (𝔟.b e) := by
    refine (A.homomorphism_commutes_with_map ℓ _ _).trans ((A.stab_preserved_under ℓ).monotone ?_)
    rw [subresultant_map_commutes]
    refine matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.polynomial_map_bound 𝔟.sat.mul fun j hj => ?_
    exact lt_of_le_of_lt (by simpa using Polynomial.natDegree_map_le)
      (partial_product_degree_bound F b he m j hj)
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity]
  refine sup_le ?_ ?_
  · have h1 : (A.stab_preserved_under ℓ (𝔟.b e')).map (F.binomial_matrix_step_function_and_node_energy b e * poly_coeff_matrix_matrix_step_filtration_foundations (partial_product_minimal_polynomial F b m) e' e) ≤ submodule_from_exponent F ℓ 𝔟 b e := by
      unfold submodule_from_exponent
      rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
      exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ hB
    have h2 : (A.stab_preserved_under ℓ (𝔟.b e')).map (F.binomial_matrix_step_function_and_node_energy b e * poly_coeff_matrix_matrix_step_filtration_foundations (partial_product_minimal_polynomial F b m) e' e) ≤
        matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (low (Fin b) m) ⊥ := by
      rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← Matrix.mul_assoc,
        low_times_matrix_product_zero F b he m, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_zero_eq_bot]
    calc (submodule_from_node_exponent F ℓ 𝔟 b e' m).map (poly_coeff_matrix_matrix_step_filtration_foundations (product_polynomial_over_nodes F b m) b b) =
          ((A.stab_preserved_under ℓ (𝔟.b e')).map (F.binomial_matrix_step_function_and_node_energy b e * poly_coeff_matrix_matrix_step_filtration_foundations (partial_product_minimal_polynomial F b m) e' e)).map (column_selector_matrix (Fin b) m) := by
          unfold submodule_from_node_exponent
          rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← Matrix.mul_assoc, high_times_matrix_product_factorization F b he m]
      _ ≤ _ := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (le_inf (h1.trans le_sup_left) h2)
  · have h1 : ((submodule_from_vertex F ℓ 𝔟 b m).map (poly_coeff_matrix_matrix_step_filtration_foundations (shifted_polynomial_power F i m) b b)).map (ite_choice ℤ (fun j : Fin b => (j, m)))ᵀ ≤
        closure_approximable_set F ℓ 𝔟 b i :=
      submodule_map_le_span m (fun v => (submodule_from_vertex F ℓ 𝔟 b v).map (poly_coeff_matrix_matrix_step_filtration_foundations (shifted_polynomial_power F i v) b b))
    have h2 : ((submodule_from_vertex F ℓ 𝔟 b m).map (poly_coeff_matrix_matrix_step_filtration_foundations (shifted_polynomial_power F i m) b b)).map (ite_choice ℤ (fun j : Fin b => (j, m)))ᵀ ≤
        matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (low (Fin b) m) ⊥ := by
      rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, low_vector_dot_dual_basis_eq_zero, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_zero_eq_bot]
    calc ((submodule_from_vertex F ℓ 𝔟 b m).map (poly_coeff_matrix_matrix_step_filtration_foundations (node_polynomial_product_padic_submodule_bound F b i m) b b)).map (poly_coeff_matrix_matrix_step_filtration_foundations (product_polynomial_over_nodes F b m) b b) =
          (((submodule_from_vertex F ℓ 𝔟 b m).map (poly_coeff_matrix_matrix_step_filtration_foundations (shifted_polynomial_power F i m) b b)).map
            (ite_choice ℤ (fun j : Fin b => (j, m)))ᵀ).map (column_selector_matrix (Fin b) m) := by
          have hM : column_selector_matrix (Fin b) m * ((ite_choice ℤ (fun j : Fin b => (j, m)))ᵀ * poly_coeff_matrix_matrix_step_filtration_foundations (shifted_polynomial_power F i m) b b) =
              poly_coeff_matrix_matrix_step_filtration_foundations (product_polynomial_over_nodes F b m) b b * poly_coeff_matrix_matrix_step_filtration_foundations (node_polynomial_product_padic_submodule_bound F b i m) b b := by
            rw [← Matrix.mul_assoc, unit_vector_dot_dual_basis_eq_one, Matrix.one_mul, resultant_multiplicative, polynomial_factorization F main_hypothesis_chain_two_unconditional m]
          simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
          rw [hM]
      _ ≤ _ := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (le_inf (h1.trans le_sup_right) h2)

end spectral_character_approximation.arithmetic_geometry_heights.padic_submodule_bound
