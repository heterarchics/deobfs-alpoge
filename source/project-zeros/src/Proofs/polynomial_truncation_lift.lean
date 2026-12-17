module

public import Proofs.node_separation_polynomial
public import Proofs.polynomial_truncation_divisibility
public import Proofs.unipotent_trunc_matrix_id

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.iterative_intersection_lifted_coefficients

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

theorem field_value_nonzero (v : Fin k) : F.eval_polynomial_at_node v ≠ 0 := by
  unfold labeled_edge_structure.eval_polynomial_at_node labeled_edge_structure.node_polynomial_product_step_function_and_node_energy
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem polynomial_truncation_existence (i : ℕ) (v : Fin k) : ∃ q : ℚ[X], ∀ j < i,
    (q * ((F.node_polynomial_product_step_function_and_node_energy v).map (Int.castRingHom ℚ)).comp
      (Polynomial.X + Polynomial.C (F.node v : ℚ)) ^ i).coeff j = if j = 0 then 1 else 0 := by
  set p : ℚ[X] := ((F.node_polynomial_product_step_function_and_node_energy v).map (Int.castRingHom ℚ)).comp
    (Polynomial.X + Polynomial.C (F.node v : ℚ)) ^ i with hp
  have hp0 : p.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hp, Polynomial.eval_pow, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add,
      Polynomial.eval_intCast_map]
    exact pow_ne_zero _ (by simpa [labeled_edge_structure.eval_polynomial_at_node] using field_value_nonzero F v)
  have hcop : IsCoprime (Polynomial.X ^ i) p :=
    ((Polynomial.irreducible_X.coprime_iff_not_dvd).2
      (by rwa [Polynomial.X_dvd_iff])).pow_left
  obtain ⟨a, c, h⟩ := hcop
  refine ⟨c, fun j hj => ?_⟩
  have e : c * p = 1 - a * Polynomial.X ^ i := by rw [← h]; ring
  rw [e, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_mul_X_pow', if_neg (not_le.2 hj),
    sub_zero]

theorem mapped_coefficient_bound {b : ℕ} (B : ℕ → integral_element_structure A.M) {i : ℕ} (hi : i ∈ multiples_up_to_bound F.pair_relation_def b) (q : Fin k → ℚ[X])
    (e : ℕ) : ((B i).b e).map (polynomial_truncation_partial_fractions.partial_fraction_matrix_construction F q i e) ≤ F.product_submodule_step_function_and_node_energy b B := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
  rw [labeled_edge_structure.product_submodule_step_function_and_node_energy, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup]
  intro v
  have hg : (F.E.g v).det ≠ 0 := by
    rw [F.E.cast v, F.degree_shifted_eq v]
    simp [foldr_update, Matrix.det_fin_two]
  have boolean_component_weight : ((B i).b e).map (poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : ℚ[X]) ^ (2 * F.pair_relation_def - i)) i (2 * F.pair_relation_def) *
      poly_coeff_matrix_matrix_step_filtration_foundations (q v) i i * trunc_times_inverse (F.E.g v) i e) ≤ F.submodule_for_index b B v := by
    rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
    refine le_trans (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (le_trans (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _
      (additive_combinatorics_sieve.basis_map_bound_by_height (B i) hg i e)) ((B i).map_le_self_filtration_winding_number_lattice_3 hg (q v) i))) ?_
    unfold labeled_edge_structure.submodule_for_index submodule_from_matrix_and_basis
    exact le_iSup₂_of_le (f := fun i (_ : i ∈ multiples_up_to_bound F.pair_relation_def b) =>
      ((B i).truncation_submodule (F.E.g v) i).map (poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : ℚ[X]) ^ (2 * F.pair_relation_def - i)) i (2 * F.pair_relation_def))) i hi le_rfl
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 boolean_component_weight (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨x, hx, by funext j; rfl⟩)

theorem lifted_coefficient_norm_bound {b : ℕ} (hb : 1 ≤ b) (h_ceil_bound_13 : b ∣ 2 * F.pair_relation_def) (B : ℕ → integral_element_structure A.M) {i : ℕ}
    (hi : i ∈ multiples_up_to_bound F.pair_relation_def b) (e : ℕ) :
    ((B i).b e).map (matrix_map_int_to_ring ℚ (lift F (2 * F.pair_relation_def - i) e)) ≤ (F.product_submodule_step_function_and_node_energy b B).map (matrix_map_int_to_ring ℚ F.interpolation_matrix) := by
  have i_le_k_pow13 : i ≤ 2 * F.pair_relation_def := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hi
    rw [Finset.mem_Icc] at ht
    calc t * b ≤ 2 * F.pair_relation_def / b * b := Nat.mul_le_mul_right b ht.2
      _ = 2 * F.pair_relation_def := Nat.div_mul_cancel h_ceil_bound_13
  choose q hq using fun v => polynomial_truncation_existence F i v
  rw [polynomial_truncation_partial_fractions.determinant_factorization_polynomial_truncation_partial_fractions F i_le_k_pow13 q hq e, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (mapped_coefficient_bound F B hi q e)

end spectral_character_approximation.arithmetic_geometry_heights.iterative_intersection_lifted_coefficients
