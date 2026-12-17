module
public import Proofs.entropy_step_convolution
public import Proofs.matrix_map_submodule_elimination
public import Proofs.nonneg_coeff_p_adic_bound

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.step_infimum_submodule_multiset

open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations

theorem rel_map_left_inverse {A : matroid_structure_entropy_decomposition_determinant_3} (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    {X Y Z : A.M.Sub ι} (hXY : X ≤ Y) (map_eq_target : Y ≤ Z) :
    (A.pl ℓ).T.rel ((A.stab_preserved_under ℓ Z).map t) ((A.stab_preserved_under ℓ X).map t) =
      (A.pl ℓ).T.rel ((A.stab_preserved_under ℓ Z).map t) ((A.stab_preserved_under ℓ Y).map t) +
        (A.pl ℓ).T.rel ((A.stab_preserved_under ℓ Y).map t) ((A.stab_preserved_under ℓ X).map t) := by
  have hb01 := (A.stab_preserved_under ℓ).monotone map_eq_target
  have h_entropy_bound_4 := (A.stab_preserved_under ℓ).monotone hXY
  have hsplit := distance_structure_entropy_decomposition_determinant.rel_modular_law (A.pl ℓ).T.todistance_structure_entropy_decomposition_determinant
    (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono t (h_entropy_bound_4.trans hb01)) ((A.stab_preserved_under ℓ Y).map t)
  rw [sup_eq_left.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ hb01), sup_eq_right.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ h_entropy_bound_4),
    inf_eq_right.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ hb01), inf_eq_left.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ h_entropy_bound_4)] at hsplit
  exact hsplit

theorem padic_val_ennreal_bound_step_infimum_submodule_multiset {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : E.twisted_all_steps_in_complement (int_pair_to_rat_pair p)) (ℓ : Nat.Primes) (d : ℕ) (v : Fin k) (m : Multiset (Fin k)) (r : ℕ) :
    additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) m (d + 1) ≤
        additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (m + Multiset.replicate r v) (d + 1) ∧
      ENNReal.ofReal (padicValInt ℓ (E.u v p) *
          (finite_strict_complete_distance.is_pow_of_succ (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (m + Multiset.replicate r v) (d + 1)) -
            finite_strict_complete_distance.is_pow_of_succ (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) m (d + 1)))) ≤
        (A.pl ℓ).T.rel ((A.stab_preserved_under ℓ (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (m + Multiset.replicate r v) (d + 1))).map
            (row_vector_from_pair p (d + 1)))
          ((A.stab_preserved_under ℓ (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) m (d + 1))).map (row_vector_from_pair p (d + 1))) := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨hle, hrel⟩ := ih
    have hcons : m + Multiset.replicate (r + 1) v = v ::ₘ (m + Multiset.replicate r v) := by
      rw [Multiset.replicate_succ, Multiset.add_cons]
    rw [hcons]
    have height_zero_one_bound_2 : additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (m + Multiset.replicate r v) (d + 1) ≤
        additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ (m + Multiset.replicate r v)) (d + 1) :=
      additive_combinatorics_sieve.submodule_cons_monotone E.tomatrix_step_function_data_structure (by omega) v
    refine ⟨hle.trans height_zero_one_bound_2, ?_⟩
    have reduce_polynomial_identity_to_S := additive_combinatorics_sieve.padic_val_ennreal_bound_additive_combinatorics_sieve E hp hoff ℓ d v (m + Multiset.replicate r v)
    rw [rel_map_left_inverse ℓ (row_vector_from_pair p (d + 1)) hle height_zero_one_bound_2]
    have e1 : (padicValInt ℓ (E.u v p) : ℝ) *
        (finite_strict_complete_distance.is_pow_of_succ (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ (m + Multiset.replicate r v)) (d + 1)) -
          finite_strict_complete_distance.is_pow_of_succ (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) m (d + 1))) =
        padicValInt ℓ (E.u v p) *
          (finite_strict_complete_distance.is_pow_of_succ (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ (m + Multiset.replicate r v)) (d + 1)) -
            finite_strict_complete_distance.is_pow_of_succ (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (m + Multiset.replicate r v) (d + 1))) +
        padicValInt ℓ (E.u v p) *
          (finite_strict_complete_distance.is_pow_of_succ (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (m + Multiset.replicate r v) (d + 1)) -
            finite_strict_complete_distance.is_pow_of_succ (additive_combinatorics_sieve.submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) m (d + 1))) := by ring
    rw [e1]
    exact ENNReal.ofReal_add_le.trans (add_le_add reduce_polynomial_identity_to_S hrel)

end spectral_character_approximation.arithmetic_geometry_heights.step_infimum_submodule_multiset
