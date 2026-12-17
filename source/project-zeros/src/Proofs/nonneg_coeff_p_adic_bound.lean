module
public import Proofs.entropy_step_convolution
public import Proofs.matrix_prime_defect
public import Proofs.step_infimum_distance_metric
public import Proofs.step_function_matrix_poly
public import Proofs.padic_lattice_bound

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations

theorem existence_nonneg_coefficients_bounded_p_adic {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : E.twisted_all_steps_in_complement (int_pair_to_rat_pair p)) {e : ℕ} (he₁ : 1 ≤ e) (he : e ≤ 2 * E.total_rank_sum) :
    ∃ c : Fin k → ℝ, (∀ v, 0 ≤ c v) ∧ ∑ v, c v = finite_strict_complete_distance.is_pow_of_succ (E.full_convolution_bound e e) - finite_strict_complete_distance.is_pow_of_succ (E.step_infimum_submodule e) ∧
      ∀ ℓ : Nat.Primes, ENNReal.ofReal (∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
        A.prime_local_relation_measure ℓ (row_vector_from_pair p e) (E.step_infimum_submodule e) := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  have key : ∀ m : Multiset (Fin k), ∃ c : Fin k → ℝ, (∀ v, 0 ≤ c v) ∧
      ∑ v, c v = finite_strict_complete_distance.is_pow_of_succ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) m (d + 1)) - finite_strict_complete_distance.is_pow_of_succ (E.step_infimum_submodule (d + 1)) ∧
      E.step_infimum_submodule (d + 1) ≤ submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) m (d + 1) ∧
      ∀ ℓ : Nat.Primes, ENNReal.ofReal (∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
        (A.pl ℓ).T.rel ((A.stab_preserved_under ℓ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) m (d + 1))).map (row_vector_from_pair p (d + 1)))
          ((A.stab_preserved_under ℓ (E.step_infimum_submodule (d + 1))).map (row_vector_from_pair p (d + 1))) := by
    intro m
    induction m using Multiset.induction_on with
    | empty =>
      refine ⟨0, fun _ => le_rfl, ?_, ?_, fun ℓ => ?_⟩
      · simp [submodule_empty_multiset]
      · rw [submodule_empty_multiset]
      · simp
    | cons v m ih =>
      obtain ⟨c, hc0, hcs, hle, hrel⟩ := ih
      have height_zero_one_bound_2 : submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) m (d + 1) ≤ submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ m) (d + 1) :=
        submodule_cons_monotone E.tomatrix_step_function_data_structure (by omega) v
      have hlg := finite_strict_complete_distance.rank_monotone_in_naturals height_zero_one_bound_2
      set Δ : ℝ := finite_strict_complete_distance.is_pow_of_succ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ m) (d + 1)) -
        finite_strict_complete_distance.is_pow_of_succ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) m (d + 1)) with hΔ
      have h_ne_zero_right : 0 ≤ Δ := by rw [hΔ]; linarith
      refine ⟨fun w => c w + if w = v then Δ else 0, fun w => ?_, ?_, hle.trans height_zero_one_bound_2, fun ℓ => ?_⟩
      · show 0 ≤ c w + (if w = v then Δ else 0)
        split_ifs <;> linarith [hc0 w]
      · rw [Finset.sum_add_distrib, hcs, Finset.sum_ite_eq' Finset.univ v, ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ v)), hΔ]
        ring
      · have reduce_polynomial_identity_to_S := padic_val_ennreal_bound_additive_combinatorics_sieve E hp hoff ℓ d v m
        have hb01 := ((A.stab_preserved_under ℓ).monotone height_zero_one_bound_2)
        have h_entropy_bound_4 := ((A.stab_preserved_under ℓ).monotone hle)
        have hsplit := distance_structure_entropy_decomposition_determinant.rel_modular_law (A.pl ℓ).T.todistance_structure_entropy_decomposition_determinant
          (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono (row_vector_from_pair p (d + 1)) (h_entropy_bound_4.trans hb01))
          ((A.stab_preserved_under ℓ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) m (d + 1))).map (row_vector_from_pair p (d + 1)))
        rw [sup_eq_left.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ hb01), sup_eq_right.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ h_entropy_bound_4),
          inf_eq_right.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ hb01), inf_eq_left.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ h_entropy_bound_4)] at hsplit
        rw [hsplit]
        have hsum : ∑ w, (padicValInt ℓ (E.u w p) : ℝ) * (c w + if w = v then Δ else 0) =
            (padicValInt ℓ (E.u v p) : ℝ) * Δ + ∑ w, (padicValInt ℓ (E.u w p) : ℝ) * c w := by
          simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq' Finset.univ v,
            Finset.mem_univ, ite_true]
          ring
        rw [hsum]
        exact ENNReal.ofReal_add_le.trans (add_le_add reduce_polynomial_identity_to_S (hrel ℓ))
  obtain ⟨c, hc0, hcs, -, hrel⟩ := key (doubled_univ_multiset E.tomatrix_step_function_data_structure)
  rw [submodule_doubled_univ E.tomatrix_step_function_data_structure (by omega)] at hcs hrel
  refine ⟨c, hc0, hcs, fun ℓ => (hrel ℓ).trans ?_⟩
  unfold matroid_structure_entropy_decomposition_determinant_3.prime_local_relation_measure
  apply distance_structure_entropy_decomposition_determinant.rel_monotone_left (A.pl ℓ).T.todistance_structure_entropy_decomposition_determinant
  calc (A.stab_preserved_under ℓ (E.full_convolution_bound (d + 1) (d + 1))).map (row_vector_from_pair p (d + 1))
      ≤ A.stab_preserved_under ℓ ((E.full_convolution_bound (d + 1) (d + 1)).map (matrix_map_int_to_ring ℚ (row_vector_from_pair p (d + 1)))) := A.homomorphism_commutes_with_map ℓ _ _
    _ = A.stab_preserved_under ℓ ((E.step_infimum_submodule (d + 1)).map (matrix_map_int_to_ring ℚ (row_vector_from_pair p (d + 1)))) := by
      rw [euclidean_step_telescoping_bounds.int_to_field_companion_map, ← E.div_pow_map_eq_map (d + 1) hoff.1, E.eq_map_step_submodule_rank_defects (d + 1) hoff]

end additive_combinatorics_sieve
