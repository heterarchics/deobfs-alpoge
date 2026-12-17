module
public import Proofs.vandermonde_submodule_bound
public import Proofs.entropy_step_convolution
public import Proofs.matrix_map_submodule_elimination
public import Proofs.padic_relative_measure
public import Proofs.coprime_matrix_submodule
public import Proofs.relation_modular_law
public import Proofs.submodule_relation_props

@[expose] public section

open Polynomial
open scoped ENNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations

theorem rel_bound_via_matrix_map {T : ring_like_structure_on_relation} {ι κ : Type} [Fintype ι] [Fintype κ] {X Y : T.Sub ι}
    (hX : T.is_admissible_sub X) (hY : T.is_admissible_sub Y) (hYX : Y ≤ X) (t : Matrix κ ι ℤ) {q : ℝ} (hq : 0 ≤ q)
    (hK : X ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥ ≤ Y ⊔ T.power_2 q X) :
    ENNReal.ofReal (q * (T.rank_in_subset X - T.rank_in_subset Y)) ≤ T.rel (X.map t) (Y.map t) := by
  rw [distance_structure_entropy_decomposition_determinant.rel_map_both_sides_with_le T.todistance_structure_entropy_decomposition_determinant t hYX]
  refine le_trans ?_ (distance_structure_entropy_decomposition_determinant.rel_antitone_right_submodule_relation_properties T.todistance_structure_entropy_decomposition_determinant X (sup_le le_sup_left hK))
  have hrel : ENNReal.ofReal (q * T.rank_in_subset X) ≤ T.rel X (Y ⊔ T.power_2 q X) + ENNReal.ofReal (q * T.rank_in_subset Y) := by
    rw [← padic_matrix_height_bounds.rel_join_additivity hX hYX hq, ← T.todistance_structure_entropy_decomposition_determinant.rel_inf_eq_rel Y (T.power_2 q (T.o.pow ι)), hY.2.2 q hq, hY.rel_scaled_by_t hq]
  have hrk : 0 ≤ q * T.rank_in_subset Y := mul_nonneg hq (by unfold ring_like_structure_on_relation.rank_in_subset; exact ENNReal.toReal_nonneg)
  rw [mul_sub, ENNReal.ofReal_sub _ hrk]
  exact tsub_le_iff_right.2 hrel

theorem det_one_matrix_identity {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (p : ℤ × ℤ) (d : ℕ) :
    bidiagonal_matrix p.2 (-p.1) d = (p.2 * g 1 1 + p.1 * g 1 0) • bidiagonal_matrix (g 0 0) (g 0 1) d +
      (-(g 0 0 * p.1 + g 0 1 * p.2)) • bidiagonal_matrix (g 1 0) (g 1 1) d := by
  rw [Matrix.det_fin_two] at hg
  have e1 : p.2 = (p.2 * g 1 1 + p.1 * g 1 0) * g 0 0 + -(g 0 0 * p.1 + g 0 1 * p.2) * g 1 0 := by
    linear_combination (-p.2) * hg
  have e2 : -p.1 = (p.2 * g 1 1 + p.1 * g 1 0) * g 0 1 + -(g 0 0 * p.1 + g 0 1 * p.2) * g 1 1 := by
    linear_combination p.1 * hg
  ext i j
  simp only [bidiagonal_matrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with h1 h2 h2
  · omega
  · linear_combination e1
  · linear_combination e2
  · ring

theorem padic_val_ennreal_bound_additive_combinatorics_sieve {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : E.twisted_all_steps_in_complement (int_pair_to_rat_pair p)) (ℓ : Nat.Primes) (d : ℕ) (v : Fin k) (m : Multiset (Fin k)) :
    ENNReal.ofReal (padicValInt ℓ (E.u v p) * (finite_strict_complete_distance.is_pow_of_succ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ m) (d + 1)) -
        finite_strict_complete_distance.is_pow_of_succ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) m (d + 1)))) ≤
      (A.pl ℓ).T.rel ((A.stab_preserved_under ℓ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ m) (d + 1))).map (row_vector_from_pair p (d + 1)))
        ((A.stab_preserved_under ℓ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) m (d + 1))).map (row_vector_from_pair p (d + 1))) := by
  have hcard : d + 1 ≤ d + Multiset.card (v ::ₘ m) := by rw [Multiset.card_cons]; omega
  have h_y_bound_2 : E.tomatrix_step_function_data_structure.twisted_all_steps_in_complement (-(p.1 : ℚ), -(p.2 : ℚ)) := by
    refine ⟨fun h => hoff.1 ?_, fun w h => hoff.2 w ?_⟩
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h1 h2
      show ((p.1 : ℚ), (p.2 : ℚ)) = 0
      rw [h1, h2]
      rfl
    · simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, int_pair_to_rat_pair] at h ⊢
      linear_combination -h
  have hBc : (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ m) (d + 1)).preimage_2 (bidiagonal_matrix (p.2 : ℚ) (-(p.1 : ℚ)) d) =
      submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ m) d :=
    submodule_map_truncation E.tomatrix_step_function_data_structure (α := (p.2 : ℚ)) (β := -(p.1 : ℚ)) h_y_bound_2 hcard
  have existence_of_differentiable_determinant_function : matroid_structure_entropy_decomposition_determinant_3.psi_bot_comap (row_vector_from_pair p (d + 1)) (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ m) (d + 1)) =
      matroid_structure_entropy_decomposition_determinant_3.g_S_bound (bidiagonal_matrix p.2 (-p.1) d) (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ m) d) := by
    simp only [matroid_structure_entropy_decomposition_determinant_3.psi_bot_comap, matroid_structure_entropy_decomposition_determinant_3.g_S_bound]
    rw [euclidean_step_telescoping_bounds.int_to_field_companion_map, submodule_orthogonal_complement_eq_map hoff.1 d, euclidean_step_telescoping_bounds.int_to_field_shift_map, Int.cast_neg, ← hBc,
      matroid_structure_entropy_decomposition_determinant_4.Sub.comap_map_of_le_pow, inf_comm]
    rfl
  obtain ⟨s, hs⟩ := euclidean_step_telescoping_bounds.coprime_matrix_left_inverse hp.symm.neg_right d
  have h_dim_bound : A.stab_preserved_under ℓ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ m) (d + 1)) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (row_vector_from_pair p (d + 1)) ⊥ =
      (A.stab_preserved_under ℓ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ m) d)).map (bidiagonal_matrix p.2 (-p.1) d) := by
    rw [← matroid_structure_entropy_decomposition_determinant_3.eq_inf_x, existence_of_differentiable_determinant_function, matroid_structure_entropy_decomposition_determinant_3.map_of_inverse ℓ hs]
  have bidiag_matrix_eq : bidiagonal_matrix p.2 (-p.1) d = (p.2 * E.parameterized_level_map v 1 1 + p.1 * E.parameterized_level_map v 1 0) • bidiagonal_matrix (E.parameterized_level_map v 0 0) (E.parameterized_level_map v 0 1) d +
      (-E.u v p) • bidiagonal_matrix (E.parameterized_level_map v 1 0) (E.parameterized_level_map v 1 1) d := det_one_matrix_identity (E.one v) p d
  have d_pow_d_pos := (A.approx_dual_basis ℓ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ m) d)).1
  have hX := A.approx_dual_basis ℓ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ m) (d + 1))
  have hY := A.approx_dual_basis ℓ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) m (d + 1))
  have h1 : (A.stab_preserved_under ℓ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ m) d)).map (bidiagonal_matrix (E.parameterized_level_map v 0 0) (E.parameterized_level_map v 0 1) d) ≤
      A.stab_preserved_under ℓ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) m (d + 1)) := by
    refine (A.homomorphism_commutes_with_map ℓ _ _).trans ((A.stab_preserved_under ℓ).monotone ?_)
    have block_matrix_product_first_entry : ((E.parameterized_level_map v 0 0 : ℤ) : ℚ) = E.tomatrix_step_function_data_structure.g v 0 0 := by rw [E.cast v]; rfl
    have h_upper_unipotent_apply : ((E.parameterized_level_map v 0 1 : ℤ) : ℚ) = E.tomatrix_step_function_data_structure.g v 0 1 := by rw [E.cast v]; rfl
    rw [euclidean_step_telescoping_bounds.int_to_field_shift_map, submodule_cons_recursion E.tomatrix_step_function_data_structure (d + 1) v m d, block_matrix_product_first_entry, h_upper_unipotent_apply]
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_preimage_map_le _ _
  have h2 : (A.stab_preserved_under ℓ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ m) d)).map (bidiagonal_matrix (E.parameterized_level_map v 1 0) (E.parameterized_level_map v 1 1) d) ≤
      A.stab_preserved_under ℓ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ m) (d + 1)) := by
    refine (A.homomorphism_commutes_with_map ℓ _ _).trans ((A.stab_preserved_under ℓ).monotone ?_)
    rw [euclidean_step_telescoping_bounds.int_to_field_shift_map]
    exact submodule_map_shift_bound E.tomatrix_step_function_data_structure hcard _ _
  have implication_chain : (A.stab_preserved_under ℓ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ m) d)).map (bidiagonal_matrix (E.parameterized_level_map v 1 0) (E.parameterized_level_map v 1 1) d) ∈
      (A.pl ℓ).T.C (Fin (d + 1)) := (A.pl ℓ).T.map_preserves _ _ d_pow_d_pos.1
  have hu0 : -E.u v p ≠ 0 := neg_ne_zero.2 (euclidean_step_telescoping_bounds.euclidean_value_nonzero E hoff v)
  have complex_sign_to_zmod2 : padicValInt ℓ (-E.u v p) = padicValInt ℓ (E.u v p) := by simp [padicValInt]
  have h2' : (A.stab_preserved_under ℓ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ m) d)).map
        ((-E.u v p) • bidiagonal_matrix (E.parameterized_level_map v 1 0) (E.parameterized_level_map v 1 1) d) ≤
      (A.pl ℓ).T.power_2 (padicValInt ℓ (E.u v p)) (A.stab_preserved_under ℓ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ m) (d + 1))) := by
    have aeval_homogeneous_scaling_span_integrality_transcendence : (-E.u v p) • bidiagonal_matrix (E.parameterized_level_map v 1 0) (E.parameterized_level_map v 1 1) d =
        ((-E.u v p) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)) * bidiagonal_matrix (E.parameterized_level_map v 1 0) (E.parameterized_level_map v 1 1) d := by
      rw [Matrix.smul_mul, Matrix.one_mul]
    rw [aeval_homogeneous_scaling_span_integrality_transcendence, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, A.cross_rel ℓ _ implication_chain _ hu0, complex_sign_to_zmod2]
    exact (ring_like_structure_on_relation.strict_mono_iff _ implication_chain hX.1.1).2 h2
  have hK : A.stab_preserved_under ℓ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ m) (d + 1)) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (row_vector_from_pair p (d + 1)) ⊥ ≤
      A.stab_preserved_under ℓ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) m (d + 1)) ⊔
        (A.pl ℓ).T.power_2 (padicValInt ℓ (E.u v p)) (A.stab_preserved_under ℓ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ m) (d + 1))) := by
    rw [h_dim_bound, bidiag_matrix_eq]
    exact (padic_matrix_height_bounds.map_add_le_sup_cocycle_rotation_degree_bounds _ _ _).trans (sup_le_sup ((matroid_structure_entropy_decomposition_determinant_4.Sub.map_smul_le _ _ _).trans h1) h2')
  have log_bound_8 := rel_bound_via_matrix_map hX.1 hY.1
    ((A.stab_preserved_under ℓ).monotone (submodule_cons_monotone E.tomatrix_step_function_data_structure (by omega) v)) (row_vector_from_pair p (d + 1)) (Nat.cast_nonneg _) hK
  rwa [hX.2, hY.2] at log_bound_8

end additive_combinatorics_sieve
