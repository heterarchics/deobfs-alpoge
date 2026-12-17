module

public import Proofs.submodule_vertex_polynomial
public import Proofs.relation_measure_decomposition
public import Proofs.resultant_multiplicativity
public import Proofs.cyclotomic_padic_valuations
public import Proofs.incidence_matrix_rank

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.padic_submodule_bound

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial
open scoped ENNReal

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

theorem step_norm_nonneg {𝔟 : integral_element_structure A.M} (h_basis_le : 𝔟.bdd_above_condition) : 0 ≤ 𝔟.rank_in_subset := by
  have h := finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule (𝔟.truncation_submodule (1 : Matrix (Fin 2) (Fin 2) ℚ) 1)
  rw [integral_element_structure.degree_of_group_action 𝔟 (by simp) 1] at h
  simpa using h

theorem poly_map_commutes_with_construction (r : ℤ[X]) (b : ℕ) :
    matrix_map_int_to_ring ℚ (poly_coeff_matrix_matrix_step_filtration_foundations r b b) = poly_coeff_matrix_matrix_step_filtration_foundations (r.map (Int.castRingHom ℚ)) b b :=
  poly_resultant_commutes_with_ring_map (Int.castRingHom ℚ) r b b

theorem relation_bound_padic_val (ℓ : Nat.Primes) {𝔟 : integral_element_structure A.M} (h_basis_le : 𝔟.bdd_above_condition) {b : ℕ} (m : Fin k)
    {I : (A.pl ℓ).T.Sub (Fin b)} (hI : I ∈ (A.pl ℓ).T.C (Fin b)) (hIJ : I ≤ submodule_from_vertex F ℓ 𝔟 b m)
    (p q f' : ℤ[X]) (hp : p.coeff 0 ≠ 0) {c : ℤ} (hc : c ≠ 0)
    (hqf : ∀ j < b, (q * f').coeff j = if j = 0 then c else 0) :
    (A.pl ℓ).T.rel (submodule_from_vertex F ℓ 𝔟 b m)
        ((I ⊔ (submodule_from_vertex F ℓ 𝔟 b m).map (poly_coeff_matrix_matrix_step_filtration_foundations q b b)).map (poly_coeff_matrix_matrix_step_filtration_foundations p b b)) ≤
      ENNReal.ofReal (padicValInt ℓ (p.coeff 0) * (b * 𝔟.rank_in_subset)) +
        (padicValInt ℓ c : ℝ≥0∞) * ENNReal.ofReal (b * 𝔟.rank_in_subset - (A.pl ℓ).T.rank_in_subset I) := by
  have hg := cyclotomic_padic_bound.edge_matrix_determinant_nonzero F m
  have h_not_le : (A.pl ℓ).T.is_admissible_sub (submodule_from_vertex F ℓ 𝔟 b m) := (A.approx_dual_basis ℓ _).1
  have hJC : submodule_from_vertex F ℓ 𝔟 b m ∈ (A.pl ℓ).T.C (Fin b) := h_not_le.1
  have hlg : finite_strict_complete_distance.is_pow_of_succ (𝔟.truncation_submodule (F.E.g m) b) = b * 𝔟.rank_in_subset := integral_element_structure.degree_of_group_action 𝔟 hg b
  have h_rank_eq : (A.pl ℓ).T.rank_in_subset (submodule_from_vertex F ℓ 𝔟 b m) = b * 𝔟.rank_in_subset := by
    rw [← hlg]
    exact (A.approx_dual_basis ℓ _).2
  have hstab : ∀ r : ℤ[X], (submodule_from_vertex F ℓ 𝔟 b m).map (poly_coeff_matrix_matrix_step_filtration_foundations r b b) ≤ submodule_from_vertex F ℓ 𝔟 b m := fun r =>
    (A.homomorphism_commutes_with_map ℓ _ _).trans ((A.stab_preserved_under ℓ).monotone (by
      rw [poly_map_commutes_with_construction]
      exact integral_element_structure.map_le_self_filtration_winding_number_lattice_3 𝔟 hg _ b))
  have h_matrix_def_2 : poly_coeff_matrix_matrix_step_filtration_foundations q b b * poly_coeff_matrix_matrix_step_filtration_foundations f' b b = c • (1 : Matrix (Fin b) (Fin b) ℤ) := by
    rw [← Loc.padic_localization_relations.matrix_bundle.resultant_mul, ← Loc.padic_localization_relations.matrix_bundle.resultant_constant]
    exact Loc.padic_localization_relations.matrix_bundle.resultant_congr_coeff fun j hj => by rw [hqf j hj, Polynomial.coeff_C]
  have h_submodule_pow_le : (A.pl ℓ).T.power_2 (padicValInt ℓ c : ℕ) (submodule_from_vertex F ℓ 𝔟 b m) ≤
      (submodule_from_vertex F ℓ 𝔟 b m).map (poly_coeff_matrix_matrix_step_filtration_foundations q b b) := by
    rw [← A.val_is_valuation ℓ _ hJC c hc, ← h_matrix_def_2, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (hstab f')
  have hX : ((𝔟.truncation_submodule (F.E.g m) b).map (matrix_map_int_to_ring ℚ (poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.X : ℤ[X]) b b)) :
      A.M.Sub (Fin b)) ≤ 𝔟.truncation_submodule (F.E.g m) b := by
    rw [cyclotomic_padic_bound.cyclotomic_polynomial_rational_specialization]
    exact integral_element_structure.map_le_self_filtration_winding_number_lattice_3 𝔟 hg _ b
  have h1 := distance_structure_entropy_decomposition_determinant.rel_triangle_ineq (A.pl ℓ).T.todistance_structure_entropy_decomposition_determinant (submodule_from_vertex F ℓ 𝔟 b m)
    ((submodule_from_vertex F ℓ 𝔟 b m).map (poly_coeff_matrix_matrix_step_filtration_foundations p b b))
    ((I ⊔ (submodule_from_vertex F ℓ 𝔟 b m).map (poly_coeff_matrix_matrix_step_filtration_foundations q b b)).map (poly_coeff_matrix_matrix_step_filtration_foundations p b b))
  have h2 := distance_structure_entropy_decomposition_determinant.rel_monotone_map_le (A.pl ℓ).T.todistance_structure_entropy_decomposition_determinant (poly_coeff_matrix_matrix_step_filtration_foundations p b b) (submodule_from_vertex F ℓ 𝔟 b m)
    (I ⊔ (submodule_from_vertex F ℓ 𝔟 b m).map (poly_coeff_matrix_matrix_step_filtration_foundations q b b))
  have h3 : (A.pl ℓ).T.rel (submodule_from_vertex F ℓ 𝔟 b m) ((submodule_from_vertex F ℓ 𝔟 b m).map (poly_coeff_matrix_matrix_step_filtration_foundations p b b)) =
      ENNReal.ofReal (padicValInt ℓ (p.coeff 0) * (b * 𝔟.rank_in_subset)) := by
    rw [← hlg]
    exact relation_padic_val_times_multiplicity ℓ hX hp
  have h4 : (A.pl ℓ).T.rel (submodule_from_vertex F ℓ 𝔟 b m) (I ⊔ (submodule_from_vertex F ℓ 𝔟 b m).map (poly_coeff_matrix_matrix_step_filtration_foundations q b b)) ≤
      (padicValInt ℓ c : ℝ≥0∞) * ENNReal.ofReal (b * 𝔟.rank_in_subset - (A.pl ℓ).T.rank_in_subset I) := by
    refine (rank_submodule_and_taylor_bounds.rel_antitone_right_submodule_relation_properties _ (sup_le_sup_left h_submodule_pow_le I)).trans ?_
    refine (relation_bound_by_scaled_unit _ hI hJC hIJ _).trans (le_of_eq ?_)
    rw [rel_sup_eq_measure_diff _ hI h_not_le hIJ, h_rank_eq]
  calc _ ≤ _ := h1
    _ ≤ _ := add_le_add (le_of_eq h3) (h2.trans h4)

end spectral_character_approximation.arithmetic_geometry_heights.padic_submodule_bound
