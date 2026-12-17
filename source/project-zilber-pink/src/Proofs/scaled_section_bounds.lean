module
public import Proofs.matrix_truncation_identities

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

namespace reduction_data_field_valuation_galois
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}
  (Z : reduction_data_field_valuation_galois B ι R)

theorem field_eq (Z : reduction_data_field_valuation_galois B ι R) : R.lift_sum_formula = M.lift_sum_formula := by
  have h := Z.preserves_lattice_configuration_box_element (⊤ : M.Sub Unit)
  rw [Z.red_top_is_top_ring_hom_reduction_properties] at h
  exact h

theorem red_top_is_top_scaled_section_coefficient_bounds_2 (e : ℕ) : Z.red (⊤ : M.Sub (Fin e)) = ⊤ := by
  refine eq_of_le_of_not_lt le_top fun hlt => ?_
  have h := finite_strict_complete_distance.val_strictMono_x hlt
  rw [Z.preserves_lattice_configuration_box_element, finite_strict_complete_distance.rank_top_formula, finite_strict_complete_distance.rank_top_formula, field_eq Z] at h
  exact lt_irrefl _ h

theorem red_bot_is_bot_scaled_section_coefficient_bounds_2 (e : ℕ) : Z.red (⊥ : M.Sub (Fin e)) = ⊥ := by
  refine (eq_of_le_of_not_lt bot_le fun hlt => ?_).symm
  have h := finite_strict_complete_distance.val_strictMono_x hlt
  rw [Z.preserves_lattice_configuration_box_element, finite_strict_complete_distance.rank_bot_zero, finite_strict_complete_distance.rank_bot_zero] at h
  exact lt_irrefl _ h

theorem map_truncation (𝔟 : integral_element_structure M) (x : OnePoint (algebraic_closure_zmod P)) (q : ℕ) :
    (Z.field_supremum_map 𝔟 x (q + 1)).map (trunc (algebraic_closure_zmod P) q (q + 1)) = Z.field_supremum_map 𝔟 x q := by
  have h_norm_sq_nonneg : ∀ e, trunc (algebraic_closure_zmod P) q (q + 1) * trunc (algebraic_closure_zmod P) (q + 1) e = trunc (algebraic_closure_zmod P) q e := by
    intro e
    ext i j
    simp only [Matrix.mul_apply, trunc]
    by_cases hij : (i : ℕ) = j
    · have hn : (i : ℕ) < q + 1 := by omega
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
  unfold field_supremum_map
  rw [finite_strict_complete_distance.map_sup_commutes]
  refine iSup_congr fun e => ?_
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
  unfold trunc_times_inverse
  rw [← Matrix.mul_assoc, h_norm_sq_nonneg]

theorem nonneg_additive_combinatorics_sieve_5 {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) (x : OnePoint (algebraic_closure_zmod P)) (q : ℕ) : 0 ≤ Z.prime_exponent_existence 𝔟 x q := by
  have hg : (one_point_matrix_matrix_step_filtration_foundations x).det ≠ 0 := by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero
  have h1 := finite_strict_complete_distance.val_strictMono_x.monotone (Z.z_bound_by_sup h x q)
  rw [(Z.restrict_basis 𝔟).degree_of_group_action hg q, (Z.restrict_basis_properties h).2.1] at h1
  unfold prime_exponent_existence
  linarith

theorem monotone_scaled_section_coefficient_bounds {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) (x : OnePoint (algebraic_closure_zmod P)) : Monotone fun q => Z.prime_exponent_existence 𝔟 x q := by
  have hg : (one_point_matrix_matrix_step_filtration_foundations x).det ≠ 0 := by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero
  refine monotone_nat_of_le_succ fun q => ?_
  have hsplit := finite_strict_complete_distance.rank_map_decomposition (trunc (algebraic_closure_zmod P) q (q + 1)) (Z.field_supremum_map 𝔟 x (q + 1))
  rw [Z.map_truncation] at hsplit
  have left_kernel_of_one_minus_eps := finite_strict_complete_distance.rank_map_decomposition (trunc (algebraic_closure_zmod P) q (q + 1)) ((Z.restrict_basis 𝔟).cons_vector (one_point_matrix_matrix_step_filtration_foundations x) (q + 1))
  rw [(Z.restrict_basis 𝔟).map_trunc_compatibility_filtration_winding_number_lattice_3 hg (Nat.le_succ q), (Z.restrict_basis 𝔟).degree_of_group_action hg, (Z.restrict_basis 𝔟).degree_of_group_action hg,
    (Z.restrict_basis_properties h).2.1] at left_kernel_of_one_minus_eps
  have hk := finite_strict_complete_distance.val_strictMono_x.monotone
    (inf_le_inf_right (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (trunc (algebraic_closure_zmod P) q (q + 1)) ⊥) (Z.z_bound_by_sup h x (q + 1)))
  push_cast at left_kernel_of_one_minus_eps
  show Z.prime_exponent_existence 𝔟 x q ≤ Z.prime_exponent_existence 𝔟 x (q + 1)
  unfold prime_exponent_existence
  push_cast
  linarith

theorem const_top_zero_additive_combinatorics_sieve (x : OnePoint (algebraic_closure_zmod P)) (q : ℕ) : Z.prime_exponent_existence (integral_element_structure.const (⊤ : M.Sub Unit)) x q = 0 := by
  have hu := isUnit_iff_ne_zero.2
    (matrix_map_det_nonzero (by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero : (one_point_matrix_matrix_step_filtration_foundations x).det ≠ 0) q)
  have hF : Z.basis_to_module_map (integral_element_structure.const (⊤ : M.Sub Unit)) q = ⊤ := by
    simp only [basis_to_module_map, integral_element_structure.const_top_eval, red_top_is_top_scaled_section_coefficient_bounds_2]
  have height_one_spectrum_of_maximal : trunc (algebraic_closure_zmod P) q q = 1 := by
    ext i j
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have left_kernel_of_one_minus_eps : Z.field_supremum_map (integral_element_structure.const (⊤ : M.Sub Unit)) x q = ⊤ := by
    refine top_unique (le_iSup_of_le q ?_)
    rw [hF]
    unfold trunc_times_inverse
    rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu),
      matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_top, height_one_spectrum_of_maximal, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
  unfold prime_exponent_existence
  rw [left_kernel_of_one_minus_eps, finite_strict_complete_distance.rank_top_formula, integral_element_structure.const_step_size_eq_norm_S, finite_strict_complete_distance.rank_top_formula, field_eq Z]
  simp

theorem const_bot_zero_additive_combinatorics_sieve (x : OnePoint (algebraic_closure_zmod P)) (q : ℕ) : Z.prime_exponent_existence (integral_element_structure.const (⊥ : M.Sub Unit)) x q = 0 := by
  have left_kernel_of_one_minus_eps : Z.field_supremum_map (integral_element_structure.const (⊥ : M.Sub Unit)) x q = ⊥ :=
    iSup_eq_bot.2 fun e => by simp only [basis_to_module_map, integral_element_structure.const_bot_eval_is_bot, red_bot_is_bot_scaled_section_coefficient_bounds_2, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_bot_submodule_lattice_operations_3]
  unfold prime_exponent_existence
  rw [left_kernel_of_one_minus_eps, integral_element_structure.const_step_size_eq_norm_S]
  simp [finite_strict_complete_distance.rank_bot_zero]

end reduction_data_field_valuation_galois

end additive_combinatorics_sieve.Field
