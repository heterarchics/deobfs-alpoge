import Proofs.box_lattice_compatibility

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.Box
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace box_lattice_compatibility

theorem int_matrix_map_from_cols (K : Type) [CommRing K] :
    matrix_map_int_to_ring K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
  ext i (j | j) <;> simp

theorem bilinear_pairing_finite (A : masking_structure) (P : Nat.Primes) {U U' : A.M.Sub Unit} (h : A.sub_module_closure_inductive U) (h' : A.sub_module_closure_inductive U') :
    A.B.local_relation_at_prime P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.sum_submodule U') ≠ ∞ := by
  have sum := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.sum_submodule U') (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sum_submodule h h')
  have hP : ENNReal.ofReal (Real.log P) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast P.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top sum P (by rw [htop, ENNReal.mul_top hP])

theorem bilinear_pairing_lattice_relation (A : masking_structure) (P : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.B.local_relation_at_prime P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.sum_submodule U') =
      (A.B.pl P).T.rel (A.B.conjugate_tau P (U ⊔ U')) (A.B.conjugate_tau P U ⊔ A.B.conjugate_tau P U') := by
  rw [structure_tate_data.local_relation_at_prime, int_matrix_map_from_cols, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromCols_eq_sup, A.B.sub_module_cond, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromCols_eq_sup]
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]

theorem pairing_to_real_conversion (A : masking_structure) (P : A.e7_structure) (U U' : A.M.Sub Unit) :
    valued_lattice.D1_lt_d (A.truncated_composition_in_kernel P (U ⊔ U')) (A.truncated_composition_in_kernel P U ⊔ A.truncated_composition_in_kernel P U') =
      ((A.lift_zmod_equidistribution_approximation P).M.rel (A.truncated_composition_in_kernel P (U ⊔ U')) (A.truncated_composition_in_kernel P U ⊔ A.truncated_composition_in_kernel P U')).toReal := by
  have le : A.truncated_composition_in_kernel P U ⊔ A.truncated_composition_in_kernel P U' ≤ A.truncated_composition_in_kernel P (U ⊔ U') := (A.truncated_composition_in_kernel P).mono.le_map_sup U U'
  rw [finite_strict_complete_distance.dist_of_le le, finite_strict_complete_distance.rel_toReal_eq_rank_diff le]

theorem pairing_meet_equals_join (A : masking_structure) (P : A.e7_structure) (U U' : A.M.Sub Unit) :
    valued_lattice.D1_lt_d (A.truncated_composition_in_kernel P (U ⊓ U')) (A.truncated_composition_in_kernel P U ⊓ A.truncated_composition_in_kernel P U') =
      valued_lattice.D1_lt_d (A.truncated_composition_in_kernel P (U ⊔ U')) (A.truncated_composition_in_kernel P U ⊔ A.truncated_composition_in_kernel P U') := by
  have le₁ : A.truncated_composition_in_kernel P U ⊔ A.truncated_composition_in_kernel P U' ≤ A.truncated_composition_in_kernel P (U ⊔ U') := (A.truncated_composition_in_kernel P).mono.le_map_sup U U'
  have le₂ : A.truncated_composition_in_kernel P (U ⊓ U') ≤ A.truncated_composition_in_kernel P U ⊓ A.truncated_composition_in_kernel P U' := (A.truncated_composition_in_kernel P).mono.map_inf_le U U'
  rw [valued_lattice.dist_comm_modular_lattice_metric_3, finite_strict_complete_distance.dist_of_le le₁, finite_strict_complete_distance.dist_of_le le₂]
  have above := valued_lattice.val_add_modular U U'
  have below := valued_lattice.val_add_modular (A.truncated_composition_in_kernel P U) (A.truncated_composition_in_kernel P U')
  simp only [finite_strict_complete_distance.val_unfold, A.preserves_lattice_configuration_box_element] at above below ⊢
  linarith

theorem sum_beta_bound (A : masking_structure) {U U' : A.M.Sub Unit} (h : A.sub_module_closure_inductive U) (h' : A.sub_module_closure_inductive U') (P : Nat.Primes)
    (s : Finset (A.main_hypotheses_bundle_automorphic_transfer_framework_2 →+* witt_vector_over_Zp P)) :
    ∑ τ ∈ s, valued_lattice.D1_lt_d (A.truncated_composition_in_kernel ⟨P, τ⟩ (U ⊔ U')) (A.truncated_composition_in_kernel ⟨P, τ⟩ U ⊔ A.truncated_composition_in_kernel ⟨P, τ⟩ U') ≤ A.dim * A.B.prime_join_defect P U U' := by
  have bound := A.B.image_map_matrix_compatibility P s (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.sum_submodule U')
  have fin := bilinear_pairing_finite A P h h'
  rw [← structure_tate_data.local_relation_at_prime] at bound
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) fin) bound
  rw [ENNReal.toReal_sum fun _ _ => finite_strict_complete_distance.rel_C_L_finite _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    bilinear_pairing_lattice_relation] at real
  simp only [int_matrix_map_from_cols, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromCols_eq_sup, A.B.dual_map_preserves_submodule_join, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self] at real
  rw [Finset.sum_congr rfl fun τ _ => pairing_to_real_conversion A ⟨P, τ⟩ U U']
  exact real

end box_lattice_compatibility

open box_lattice_compatibility in
theorem box_lattice_compatibility_holds : box_lattice_compatibility := by
  intro A U U' h h'
  have sup : A.morphism_structure (fun P => valued_lattice.D1_lt_d (A.truncated_composition_in_kernel P (U ⊔ U')) (A.truncated_composition_in_kernel P U ⊔ A.truncated_composition_in_kernel P U')) (fun ℓ => A.B.prime_join_defect ℓ U U') :=
    ⟨fun P => by simp only [pairing_to_real_conversion]; exact ENNReal.toReal_nonneg, sum_beta_bound A h h'⟩
  refine ⟨sup, ?_⟩
  simpa only [pairing_meet_equals_join] using sup

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.Box
