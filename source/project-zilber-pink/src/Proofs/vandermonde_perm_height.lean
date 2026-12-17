module
public import Proofs.vojta_integral_functional
public import Proofs.matrix_map_height_identities
public import Proofs.submodule_lattice_operations_2
public import Proofs.step_infimum_distance_metric
public import Proofs.binary_form_coefficients
public import Proofs.submodule_convolution_bound
public import Proofs.matrix_vector_submodule_actions

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant
namespace vandermonde_permutation_height_bounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

def fin_succ_equiv_unit_sum_fin_vandermonde_permutation_height_bounds (e : ℕ) : Fin (e + 1) ≃ Unit ⊕ Fin e where
  toFun := Fin.cases (Sum.inl ()) Sum.inr
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv u := by rcases u with _ | j <;> simp

omit [NumberField L] [IsGalois ℚ L] in
theorem inverse_mul_is_one {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (σ : ι ≃ κ) : equivalence_permutation_matrix L σ * equivalence_permutation_matrix L σ.symm = 1 := by
  ext k k'
  simp only [Matrix.mul_apply, equivalence_permutation_matrix, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (σ.symm k')]
  · by_cases hk : k = k'
    · simp [hk]
    · simp [hk, Ne.symm hk]
  · intro i _ hi
    have : σ.symm k' ≠ i := fun h' => hi h'.symm
    simp [this]
  · simp

omit [NumberField L] [IsGalois ℚ L] in
theorem symm_map_vandermonde (e : ℕ) :
    equivalence_permutation_matrix L (fin_succ_equiv_unit_sum_fin_vandermonde_permutation_height_bounds e).symm * (right_inclusion_matrix Unit (Fin e)).map (Int.castRingHom L) = matrix_step_filtration_foundations.bidiagonal_matrix (1 : L) 0 e := by
  ext i j
  simp only [Matrix.mul_apply, equivalence_permutation_matrix, right_inclusion_matrix, Matrix.map_apply, matrix_step_filtration_foundations.bidiagonal_matrix, Fintype.sum_sum_type]
  cases i using Fin.cases with
  | zero =>
    simp [fin_succ_equiv_unit_sum_fin_vandermonde_permutation_height_bounds]
    exact (ite_self _).symm
  | succ i =>
    simp [fin_succ_equiv_unit_sum_fin_vandermonde_permutation_height_bounds]
    by_cases hij : j = i
    · subst hij; simp
    · have kernel_nonzero : (i : ℕ) ≠ j := fun h' => hij (Fin.ext h').symm
      simp [hij, kernel_nonzero]

omit [NumberField L] [IsGalois ℚ L] in
theorem vandermonde_map_mul (e : ℕ) :
    (left_inclusion_matrix Unit (Fin e)).map (Int.castRingHom L) * equivalence_permutation_matrix L (fin_succ_equiv_unit_sum_fin_vandermonde_permutation_height_bounds e) = matrix_step_filtration_foundations.row_vector_from_pair ((0 : L), (1 : L)) (e + 1) := by
  ext u i
  simp only [Matrix.mul_apply, equivalence_permutation_matrix, left_inclusion_matrix, Matrix.map_apply, matrix_step_filtration_foundations.row_vector_from_pair, Fintype.sum_sum_type]
  cases i using Fin.cases with
  | zero => simp [fin_succ_equiv_unit_sum_fin_vandermonde_permutation_height_bounds]
  | succ i => simp [fin_succ_equiv_unit_sum_fin_vandermonde_permutation_height_bounds]

theorem field_element_membership {k : ℕ} (E : h.matrix_family_structure k) (e : ℕ) : h.W.sub_module_closure_inductive (E.atom_collection e) := by
  unfold matrix_step_filtration_foundations.matrix_step_function_data_structure.atom_collection
  exact matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.filter_map_iInf fun v =>
    matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ (matrix_step_filtration_foundations.tensor_product_vandermonde_submodule.fintype_submodule_property fun _ => (E.fin v).2 _)

theorem height_increment_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.matrix_family_structure k), E.bounded_prime_predicate (0, 1) → ∀ e : ℕ,
    h.normalized_degree (E.atom_collection (e + 1)) ≤ h.normalized_degree (E.atom_collection e) + h.normalized_degree ((E.atom_collection (e + 1)).map (matrix_step_filtration_foundations.row_vector_from_pair ((0 : L), (1 : L)) (e + 1))) +
      c * ((e : ℝ) + 1) * Real.log (2 * ((e : ℝ) + 1)) := by
  refine ⟨1, zero_le_one, fun {k} E h₀ e => ?_⟩
  have hw := field_element_membership h E (e + 1)
  set S := E.atom_collection (e + 1) with hS
  set σ := fin_succ_equiv_unit_sum_fin_vandermonde_permutation_height_bounds e
  have sup_tangent_det_pos : h.W.sub_module_closure_inductive (S.map (equivalence_permutation_matrix L σ)) := matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ hw
  have h_k_g_snd := h.toExt.height_summation_inequality (κ := Unit) (κ' := Fin e) (S.map (equivalence_permutation_matrix L σ)) sup_tangent_det_pos
  have hasFDeriv_re_of_hasDerivAt : h.normalized_degree (S.map (equivalence_permutation_matrix L σ)) = h.normalized_degree S := h.toExt.submodule_rank_map_invariant σ S hw
  have eval_linear_fiber_at_infinity : E.bounded_prime_predicate (0, -(1 : L)) := by
    refine ⟨by simp, fun v => ?_⟩
    have := h₀.2 v
    simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, mul_zero, zero_add, mul_one, mul_neg] at this ⊢
    exact neg_ne_zero.mpr this
  have hcomap : (S.map (equivalence_permutation_matrix L σ)).preimage_2 ((right_inclusion_matrix Unit (Fin e)).map (Int.castRingHom L)) = E.atom_collection e := by
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (inverse_mul_is_one σ)
      (by simpa using inverse_mul_is_one (L := L) σ.symm), matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose,
      symm_map_vandermonde, hS]
    exact E.tomatrix_step_function_data_structure.distance_increment_step_pair eval_linear_fiber_at_infinity e
  have is_unit_preserved_under_ring_map : (S.map (equivalence_permutation_matrix L σ)).map ((left_inclusion_matrix Unit (Fin e)).map (Int.castRingHom L)) =
      S.map (matrix_step_filtration_foundations.row_vector_from_pair ((0 : L), (1 : L)) (e + 1)) := by
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, vandermonde_map_mul]
  rw [hcomap, is_unit_preserved_under_ring_map, hasFDeriv_re_of_hasDerivAt] at h_k_g_snd
  have h_measure_bound_3 : 0 ≤ h.A.delta_i (at_4 h.ω (tomain_hypotheses_bundle_automorphic_transfer_framework_2 (left_inclusion_matrix Unit (Fin e)))) (h.e (Unit ⊕ Fin e) (S.map (equivalence_permutation_matrix L σ))) /
      Fintype.card h.D :=
    div_nonneg (matrix_word_quotient_entropy.matrix_form_nonneg _ (h.free_implies_ext_free _ sup_tangent_det_pos)) (Nat.cast_nonneg _)
  have hcard : (Fintype.card (Unit ⊕ Fin e) : ℝ) = (e : ℝ) + 1 := by
    simp [Fintype.card_sum]; ring
  rw [hcard] at h_k_g_snd
  have he : (0 : ℝ) ≤ (e : ℝ) + 1 := by positivity
  have nonvanishing_log_representation : Real.log 2 ≤ Real.log (2 * ((e : ℝ) + 1)) :=
    Real.log_le_log (by norm_num) (by nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)])
  have := mul_le_mul_of_nonneg_left nonvanishing_log_representation he
  nlinarith

end vandermonde_permutation_height_bounds
end additive_combinatorics_sieve.Field
