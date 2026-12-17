import Proofs.bilinear_form_height_correction

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace matrix_product_submodule_identities

variable {A : masking_structure} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem map_matrix_mul_is_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matrix_map_int_to_ring A.F (s * t) = matrix_map_int_to_ring A.F s * matrix_map_int_to_ring A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

theorem sub_module_matrix_product_inf (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F (s * t)) (⊥ : A.M.Sub μ) ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F t) (⊥ : A.M.Sub κ) =
      S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F t) (⊥ : A.M.Sub κ) := by
  rw [map_matrix_mul_is_mul, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_comap, inf_assoc, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_inf, inf_bot_eq]

theorem sub_module_map_inf_matrix_product (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F (s * t)) (⊥ : A.M.Sub μ)).map (matrix_map_int_to_ring A.F t) =
      S.map (matrix_map_int_to_ring A.F t) ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F s) (⊥ : A.M.Sub μ) := by
  rw [map_matrix_mul_is_mul, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_comap, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_inf_comap]

theorem sub_module_map_compose_matrix (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S.map (matrix_map_int_to_ring A.F (s * t)) = (S.map (matrix_map_int_to_ring A.F t)).map (matrix_map_int_to_ring A.F s) := by
  rw [map_matrix_mul_is_mul, matroid_structure_entropy_decomposition_determinant_2.Sub.map_map_composition_hahn_series_coefficients_and_embeddings]

theorem bounded_homomorphism_finite_value {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.global_relation_ennreal t S ≠ ∞) :
    A.B.power_ring_hom t S = (A.B.global_relation_ennreal t S).toReal := by
  rw [structure_tate_data.global_relation_ennreal, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h), structure_tate_data.power_ring_hom]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

theorem height_additive_decomposition {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S) (hS' : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    A.B.power_ring_hom t S + A.B.power_ring_hom t' S' =
      (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * (A.B.local_relation_at_prime ℓ t S + A.B.local_relation_at_prime ℓ t' S')).toReal := by
  have h := A.dg.summable t S hS
  have h' := A.dg.summable t' S' hS'
  rw [bounded_homomorphism_finite_value h, bounded_homomorphism_finite_value h', ← ENNReal.toReal_add h h', structure_tate_data.global_relation_ennreal, structure_tate_data.global_relation_ennreal,
    ← ENNReal.tsum_add]
  simp only [mul_add]

theorem matrix_product_evaluation_identity (mul : matrix_map_multiplicativity) {S : A.M.Sub ι} (hS : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S) (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) :
    A.B.power_ring_hom (s * t) S + A.B.power_ring_hom t (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.power_ring_hom s (S.map (matrix_map_int_to_ring A.F t)) + A.B.power_ring_hom t S := by
  have hK : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F (s * t)) (⊥ : A.M.Sub μ)) :=
    matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.inf hS (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.comap _ (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.bot μ))
  rw [height_additive_decomposition hS hK, height_additive_decomposition (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.map _ hS) hS]
  exact congrArg (fun f : Nat.Primes → ℝ≥0∞ => (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ).toReal)
    (funext fun ℓ => mul A ℓ s t S)

end matrix_product_submodule_identities

theorem bilinear_form_additivity_implies_height_correction (mul : matrix_map_multiplicativity) : matrix_product_submodule_identities := by
  intro A ι κ μ _ _ _ s t S hS
  have := matrix_product_submodule_identities.matrix_product_evaluation_identity mul hS s t
  simp only [height_correction_term_height_correction_bilinear_congruence, matrix_product_submodule_identities.sub_module_matrix_product_inf, matrix_product_submodule_identities.sub_module_map_inf_matrix_product, matrix_product_submodule_identities.sub_module_map_compose_matrix]
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
