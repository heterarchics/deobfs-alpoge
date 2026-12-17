module

public import Proofs.submodule_dimension_delta
public import Proofs.relation_measure_decomposition

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.cyclotomic_padic_bound

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)


theorem edge_matrix_determinant_nonzero (v : Fin k) : (F.E.g v).det ≠ 0 := by
  have h1 := (Int.castRingHom ℚ).map_det (F.E.parameterized_level_map v)
  rw [RingHom.mapMatrix_apply, F.E.one v] at h1
  rw [F.E.cast v]
  have : (matrix_map_int_to_ring ℚ (F.E.parameterized_level_map v)).det = 1 := by simpa [matrix_map_int_to_ring] using h1.symm
  rw [this]; exact one_ne_zero

theorem cyclotomic_polynomial_rational_specialization (b : ℕ) :
    matrix_map_int_to_ring ℚ (poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.X : ℤ[X]) b b) = poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.X : ℚ[X]) b b := by
  ext r j
  simp only [matrix_map_int_to_ring, Matrix.map_apply, poly_coeff_matrix_matrix_step_filtration_foundations, ← pow_succ', Polynomial.coeff_X_pow]
  split_ifs <;> simp

theorem node_weight_nonzero (v : Fin k) : F.eval_polynomial_at_node v ≠ 0 := by
  unfold labeled_edge_structure.eval_polynomial_at_node labeled_edge_structure.node_polynomial_product_step_function_and_node_energy
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem padic_val_int_of_power (ℓ : Nat.Primes) (d : ℤ) (i : ℕ) :
    padicValInt ℓ (d ^ i) = i * padicValInt ℓ d := by
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  unfold padicValInt
  rw [Int.natAbs_pow]
  exact padicValNat.pow _ i

theorem composed_polynomial_constant_coefficient (v : Fin k) (i : ℕ) :
    (((F.node_polynomial_product_step_function_and_node_energy v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i).coeff 0 = F.eval_polynomial_at_node v ^ i := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_comp]
  simp [labeled_edge_structure.eval_polynomial_at_node]

theorem relation_sum_equals_enorm_real_product (ℓ : Nat.Primes) (𝔟 : integral_element_structure A.M) (b i : ℕ) :
    (A.pl ℓ).T.rel (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun v => A.stab_preserved_under ℓ (𝔟.truncation_submodule (F.E.g v) b))
        (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun v => (A.stab_preserved_under ℓ (𝔟.truncation_submodule (F.E.g v) b)).map
          (poly_coeff_matrix_matrix_step_filtration_foundations (((F.node_polynomial_product_step_function_and_node_energy v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b)) =
      ENNReal.ofReal (𝔟.rank_in_subset * (i * b) * ∑ v, (padicValInt ℓ (F.eval_polynomial_at_node v) : ℝ)) := by
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rw [distance_structure_entropy_decomposition_determinant.rel_pi_eq_sum_submodule_relation_properties]
  have key : ∀ v, (A.pl ℓ).T.rel (A.stab_preserved_under ℓ (𝔟.truncation_submodule (F.E.g v) b))
      ((A.stab_preserved_under ℓ (𝔟.truncation_submodule (F.E.g v) b)).map
        (poly_coeff_matrix_matrix_step_filtration_foundations (((F.node_polynomial_product_step_function_and_node_energy v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b)) =
      ENNReal.ofReal ((i * (padicValInt ℓ (F.eval_polynomial_at_node v) : ℝ)) * finite_strict_complete_distance.is_pow_of_succ (𝔟.truncation_submodule (F.E.g v) b)) := by
    intro v
    have left_kernel_of_one_minus_eps : ((𝔟.truncation_submodule (F.E.g v) b).map (matrix_map_int_to_ring ℚ (poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.X : ℤ[X]) b b)) :
        A.M.Sub (Fin b)) ≤ 𝔟.truncation_submodule (F.E.g v) b := by
      rw [cyclotomic_polynomial_rational_specialization]; exact integral_element_structure.map_le_self_filtration_winding_number_lattice_3 𝔟 (edge_matrix_determinant_nonzero F v) _ b
    have hf : (((F.node_polynomial_product_step_function_and_node_energy v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i).coeff 0 ≠ 0 := by
      rw [composed_polynomial_constant_coefficient F]; exact pow_ne_zero _ (node_weight_nonzero F v)
    rw [relation_padic_val_times_multiplicity ℓ left_kernel_of_one_minus_eps hf, composed_polynomial_constant_coefficient F, padic_val_int_of_power ℓ]
    push_cast; ring_nf
  simp_rw [key]
  rw [← ENNReal.ofReal_sum_of_nonneg fun v _ => mul_nonneg (by positivity) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)]
  congr 1
  simp_rw [integral_element_structure.degree_of_group_action 𝔟 (edge_matrix_determinant_nonzero F _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end spectral_character_approximation.arithmetic_geometry_heights.cyclotomic_padic_bound
