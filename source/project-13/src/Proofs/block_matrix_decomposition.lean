import Proofs.lattice_height_properties

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms Matrix

namespace integer_matrix_invertibility

theorem mulVec_injective_from_one_sided_inverse {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {g : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) : Function.Injective g.mulVec :=
        fun x y h => by
  have := congrArg s.mulVec h
  simp only [mulVec_mulVec, hs, smul_mulVec, one_mulVec] at this
  exact smul_right_injective _ hc this

theorem matrix_inverse_over_field {F : Type} [Field F] [CharZero F] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι]
    {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) :
    ((c : F)⁻¹ • matrix_map_int_to_ring F s) * matrix_map_int_to_ring F g = 1 := by
  have hmul : matrix_map_int_to_ring F s * matrix_map_int_to_ring F g = (c : F) • 1 := by
    calc matrix_map_int_to_ring F s * matrix_map_int_to_ring F g = matrix_map_int_to_ring F (s * g) := (Matrix.map_mul (f := Int.castRingHom F)).symm
      _ = (c : F) • 1 := by
        rw [hs]
        ext i j
        simp only [matrix_map_int_to_ring, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp
  rw [Matrix.smul_mul, hmul, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hc), one_smul]

end integer_matrix_invertibility

theorem zero_case_instance (zero : submodule_degree_invariance) : integer_matrix_invertibility := by
  intro A ι κ _ _ _ g s c q S hS hc hs hq
  have h_zero_locus_prop := A.dg.mapped_sub g S hS (integer_matrix_invertibility.mulVec_injective_from_one_sided_inverse hc hs)
  have nonvanishing_log_representation := mul_le_mul_of_nonneg_left (integer_matrix_height_bounds.log_abs_determinant_bound hq) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule S)
  rw [defect_of_submodule, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_bot_eq_bot (integer_matrix_invertibility.matrix_inverse_over_field hc hs), inf_bot_eq, (zero A).1]
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
open entropy_decomposition_determinant bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace block_diagonal_decomposition

theorem block_matrix_left_component {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type}
    [Fintype ι]
    [Fintype κ] (x : ι ⊕ κ → W) : base_tag_true W (matrix_map_int_to_ring R (left_inclusion_matrix ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [mulVec_apply_x, matrix_map_int_to_ring, left_inclusion_matrix]

theorem block_matrix_right_component {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type}
    [Fintype κ]
    (x : κ → W) : base_tag_true W (matrix_map_int_to_ring R (right_inclusion_matrix ι κ)) x = Sum.elim (0 : ι → W) x := by
  classical
  ext (i | k) <;> simp [mulVec_apply_x, matrix_map_int_to_ring, right_inclusion_matrix]

theorem submodule_intersection_block_decomposition (A : masking_structure) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)) :
    X ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F (left_inclusion_matrix ι κ)) (⊥ : A.M.Sub ι) =
      matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_sum (⊥ : A.M.Sub ι) (X.reindex_T (matrix_map_int_to_ring A.F (right_inclusion_matrix ι κ))) := by
  ext x
  simp only [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_inf_carrier, Submodule.mem_inf, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_sup, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_bot_coe,
    Submodule.mem_bot, block_matrix_left_component, block_matrix_right_component]
  have elim : ∀ h : (fun i => x (.inl i)) = 0, Sum.elim (0 : ι → A.M.W) (fun k => x (.inr k)) = x :=
      fun h => by
    ext (i | k)
    · exact (congrFun h i).symm
    · rfl
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨h, by rwa [elim h]⟩
  · rintro ⟨h, hx⟩
    exact ⟨by rwa [elim h] at hx, h⟩

end block_diagonal_decomposition

open block_diagonal_decomposition in
theorem block_decomposition_bundle : ∀ (_ : submodule_degree_invariance), block_diagonal_decomposition := by
  intro zero A ι κ _ _ X hX
  have cut := A.dg.cut X hX
  have existence_of_differentiable_determinant_function := A.dg.Sub_sum (⊥ : A.M.Sub ι) (X.reindex_T (matrix_map_int_to_ring A.F (right_inclusion_matrix ι κ))) (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.bot ι)
      (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.comap _ hX)
  rw [(zero A).1] at existence_of_differentiable_determinant_function
  rw [defect_of_submodule, submodule_intersection_block_decomposition, existence_of_differentiable_determinant_function]
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

variable {A : masking_structure} {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
private theorem sum_elim_zero (x : ι → A.M.W) :
    base_tag_true A.M.W (matrix_map_int_to_ring A.F (right_inclusion_matrix κ ι)) x = Sum.elim (0 : κ → A.M.W) x := by
  classical
  ext (k | i) <;> simp [mulVec_apply_x, right_inclusion_matrix]

private theorem map_block_matrix_eq_prod (K : A.M.Sub ι) : K.map (matrix_map_int_to_ring A.F (right_inclusion_matrix κ ι)) =
    (⊥ : A.M.Sub κ).Sub_sum K :=
  matroid_structure_entropy_decomposition_determinant_2.Sub.sub_ext_iff_mem fun y => by
    simp only [matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_map, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_sup, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_submodule_bot_iff, sum_elim_zero]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨rfl, hx⟩
    · rintro ⟨e, h⟩
      refine ⟨_, h, funext fun j => ?_⟩
      rcases j with k | i
      · exact (congrFun e k).symm
      · rfl

omit [Fintype ι] [Fintype κ] in
private theorem block_matrix_scalar_compat (q : ℤ) (t : Matrix κ ι ℤ) : matrix_map_int_to_ring A.F (q • t) =
    (q : A.F) • matrix_map_int_to_ring A.F t := by
  ext
  simp

private theorem fromCols_zero_one_mul_eq_one [DecidableEq ι] :
    Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * right_inclusion_matrix κ ι = 1 := by
  ext i j
  simp [Matrix.mul_apply, right_inclusion_matrix, Matrix.one_apply]

private theorem submodule_inf_scaled_embedding_bot {q : ℤ} (hq : q ≠ 0) (K : A.M.Sub ι) :
    K ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F (q • right_inclusion_matrix κ ι)) (⊥ : A.M.Sub (κ ⊕ ι)) = ⊥ := by
  refine le_bot_iff.1 fun x hx => matroid_structure_entropy_decomposition_determinant_2.Sub.mem_submodule_bot_iff.2 ?_
  have h := matroid_structure_entropy_decomposition_determinant_2.Sub.mem_submodule_bot_iff.1 (matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap.1 hx.2)
  rw [block_matrix_scalar_compat, matrix_toLin_smul_apply, sum_elim_zero] at h
  funext i
  simpa [Int.cast_ne_zero.2 hq] using congrFun h (.inr i)

private theorem covolume_scalar_log_formula (smul : height_scaling) (split : height_invertible_zero) {q : ℤ} (hq : q ≠ 0)
    (K : A.M.Sub ι) :
    A.B.galois_action_hom (q • right_inclusion_matrix κ ι) K = finite_strict_complete_distance.log_cubed_bound K * Real.log |(q : ℝ)| := by
  classical
  have hlg : finite_strict_complete_distance.log_cubed_bound (K.map (matrix_map_int_to_ring A.F (right_inclusion_matrix κ ι))) = finite_strict_complete_distance.log_cubed_bound K := by
    rw [map_block_matrix_eq_prod, finite_strict_complete_distance.entropy_of_sum_add, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation, zero_add]
  have term : ∀ ℓ : Nat.Primes, Real.log ℓ * (A.B.local_relation_at_prime ℓ (q • right_inclusion_matrix κ ι) K).toReal =
      Real.log ℓ * padicValInt ℓ q * finite_strict_complete_distance.log_cubed_bound K := fun ℓ => by
    rw [smul A ℓ q _ K hq, split A ℓ _ _ K fromCols_zero_one_mul_eq_one, zero_add, hlg,
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)), mul_assoc]
  rw [witt_vector_structure_algebraic_number_theory_minkowski.galois_action_hom, funext term, ((log_absval_as_sum_padic_valuations q).mul_right (finite_strict_complete_distance.log_cubed_bound K)).tsum_eq,
      mul_comm]

theorem main_result_32 (smul : height_scaling) (split : height_invertible_zero) (zero : submodule_degree_invariance) : height_diagonal_scaling := by
  intro A ι κ _ _ K q hK hq
  rw [defect_of_submodule, submodule_inf_scaled_embedding_bot hq, block_matrix_scalar_compat,
      matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_map_smul_matrix_eq (Int.cast_ne_zero.2 hq).isUnit,
    covolume_scalar_log_formula smul split hq, map_block_matrix_eq_prod, A.dg.Sub_sum _ _ (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.bot κ) hK, (zero A).1,
    (zero A).1]
  ring

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds

end

end
