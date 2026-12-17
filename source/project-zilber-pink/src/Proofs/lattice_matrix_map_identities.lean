import Proofs.box_convolution_bounds_2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.Box
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace box_reduction_bound

theorem map_commutes_with_construction_ring_hom_reduction_properties (A : masking_structure) (π : A.e7_structure) {ι κ : Type} (t : Matrix κ ι ℤ) :
    (matrix_map_int_to_ring (𝓞 A.F) t).map π.lift_zmod_equidistribution_approximation = matrix_map_int_to_ring _ t := by
  ext k i
  simp

theorem ring_hom_map_matrix_id (A : masking_structure) {ι κ : Type} (t : Matrix κ ι ℤ) : quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_map_int_to_ring (𝓞 A.F) t) = matrix_map_int_to_ring A.F t := by
  ext k i
  simp

theorem red_map_le_of_sub_le (A : masking_structure) (π : A.e7_structure) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : (A.B.red π S).map (matrix_map_int_to_ring _ t) ≤ A.B.red π (S.map (matrix_map_int_to_ring A.F t)) := by
  simpa only [map_commutes_with_construction_ring_hom_reduction_properties, ring_hom_map_matrix_id] using A.B.tate_data_axiom π (matrix_map_int_to_ring (𝓞 A.F) t) S

theorem map_le_mapped (A : masking_structure) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : (A.B.conjugate_tau ℓ S).map t ≤ A.B.conjugate_tau ℓ (S.map (matrix_map_int_to_ring A.F t)) := by
  simpa only [A.B.op_matrix_map_eq, ring_hom_map_matrix_id] using A.B.tate_data ℓ (matrix_map_int_to_ring (𝓞 A.F) t) S

theorem int_matrix_map_eq_id (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : matrix_map_int_to_ring R (indicator_matrix_entropy_decomposition_determinant_3 ℤ f) = indicator_matrix_entropy_decomposition_determinant_3 R f :=
  indicator_matrix_map_ring_hom (Int.castRingHom R) f

theorem int_matrix_map_transpose_eq_id (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) :
    matrix_map_int_to_ring R (indicator_matrix_entropy_decomposition_determinant_3 ℤ f).transpose = (indicator_matrix_entropy_decomposition_determinant_3 R f).transpose := by
  rw [← int_matrix_map_eq_id R]
  rfl

theorem int_ones_matrix_map_eq_ones (R : Type) [CommRing R] (J : Type) :
    matrix_map_int_to_ring R (fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) = fun _ _ => 1 := by
  funext _ _
  exact Int.cast_one

theorem red_sup_subadditive (A : masking_structure) (π : A.e7_structure) {J : Type} [Fintype J] (S : J → A.M.Sub Unit) :
    A.B.red π (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x S) ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j => A.B.red π (S j) := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.eq_inf_preimage fun j => A.B.red π (S j)]
  refine Finset.le_inf fun j _ => matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_comap_iff.1 ?_
  have h := red_map_le_of_sub_le A π (indicator_matrix_entropy_decomposition_determinant_3 ℤ fun i : Unit => (i, j)) (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x S)
  rw [int_matrix_map_eq_id, int_matrix_map_eq_id] at h
  refine h.trans ((A.B.red π).mono (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_comap_iff.2 ?_))
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.eq_inf_preimage S]
  exact Finset.inf_le (Finset.mem_univ j)

theorem sup_le_mapped (A : masking_structure) (ℓ : Nat.Primes) {J : Type} [Fintype J] (S : J → A.M.Sub Unit) (j : J) :
    A.B.conjugate_tau ℓ (S j) ≤ (A.B.conjugate_tau ℓ (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x S)).map (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) := by
  classical
  have one : Matrix.of (fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) * (indicator_matrix_entropy_decomposition_determinant_3 ℤ fun i : Unit => (i, j)).transpose = 1 := by
    ext a b
    simp [Matrix.mul_apply, indicator_matrix_entropy_decomposition_determinant_3]
  have inc : (S j).map (matrix_map_int_to_ring A.F (indicator_matrix_entropy_decomposition_determinant_3 ℤ fun i : Unit => (i, j)).transpose) ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x S := by
    rw [int_matrix_map_transpose_eq_id]
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.map_pairing_le S j
  have key := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : ℤ))
    ((map_le_mapped A ℓ _ (S j)).trans ((A.B.conjugate_tau ℓ).mono inc))
  rwa [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, one, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self] at key

theorem sum_red_le_finrank_times_rel (A : masking_structure) (P : Nat.Primes) (s' : Finset (A.main_hypotheses_bundle_automorphic_transfer_framework_2 →+* witt_vector_over_Zp P)) {J : Type} (s : Finset J)
    (S : J → A.M.Sub Unit) :
    ∑ τ ∈ s', (A.A₀.res P).M.rel (A.B.red ⟨P, τ⟩ (s.sup S)) (s.sup fun j => A.B.red ⟨P, τ⟩ (S j)) ≤
      Module.finrank ℚ A.F * (A.B.pl P).T.rel (A.B.conjugate_tau P (s.sup S)) (s.sup fun j => A.B.conjugate_tau P (S j)) := by
  have h := A.B.image_map_matrix_compatibility P s' (fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j : s => S j)
  rw [int_ones_matrix_map_eq_ones, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_sup_via_map_one, Finset.univ_eq_attach, Finset.sup_attach s S, int_ones_matrix_map_eq_ones] at h
  refine le_trans (Finset.sum_le_sum fun τ _ => ?_) (h.trans (mul_le_mul_of_nonneg_left ?_ zero_le))
  · refine (A.A₀.res P).M.rel_antitone_right_submodule_relation_properties _ ((matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (red_sup_subadditive A ⟨P, τ⟩ fun j : s => S j)).trans ?_)
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_sup_via_map_one, Finset.univ_eq_attach, Finset.sup_attach s fun j => A.B.red ⟨P, τ⟩ (S j)]
  · exact (A.B.pl P).T.rel_antitone_right_submodule_relation_properties _ (Finset.sup_le fun j hj => sup_le_mapped A P (fun j : s => S j) (⟨j, hj⟩ : s))

end box_reduction_bound

open box_reduction_bound in
theorem box_instance_box_convolution_bounds_3 (fin : box_index_contour_integral) : box_reduction_bound := by
  intro A y z R P s' i successor_x frobenius_lift_degree_bound_result hy hz
  have step : ∀ {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {y z : M.F}, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R →
      (y ⊞₂ z).step (i : ℝ) =
        (Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ) := by
    intro K _ M y z hy hz
    simpa only [mul_one, div_one, Nat.floor_natCast] using
      (bounded_at_one_iff.2 hy).add_step_in_D one_pos (bounded_at_one_iff.2 hz) i
  have hfin := (fin A y z R i successor_x frobenius_lift_degree_bound_result hy hz).1 P
  rw [box_local_factor, step hy hz] at hfin ⊢
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin)
    (sum_red_le_finrank_times_rel A P s' (Finset.Icc (-(R : ℤ)) R) fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ))
  rw [ENNReal.toReal_sum fun _ _ => finite_strict_complete_distance.rel_C_L_finite _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast] at real
  refine le_trans (Finset.sum_le_sum fun τ _ => ?_) real
  have low : ((Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => A.truncated_composition_in_kernel ⟨P, τ⟩ (y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ))) ≤
      A.truncated_composition_in_kernel ⟨P, τ⟩ ((Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)) :=
    Finset.sup_le fun j hj => (A.truncated_composition_in_kernel ⟨P, τ⟩).mono
      (Finset.le_sup (f := fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)) hj)
  rw [masking_structure.red_step_commutes, step hy hz, step (masking_structure.preserved_under_submodule_elimination_and_entropy_4 _ hy) (masking_structure.preserved_under_submodule_elimination_and_entropy_4 _ hz)]
  simp only [masking_structure.red_step_commutes]
  refine (valued_lattice.rel_antitone_right_submodule_relation_properties _ (Finset.sup_mono_fun fun j _ => (A.truncated_composition_in_kernel ⟨P, τ⟩).mono.map_inf_le _ _)).trans ?_
  rw [valued_lattice.rel, inf_eq_right.2 low, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold, ← finite_strict_complete_distance.rel_toReal_eq_rank_diff low]

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.Box
