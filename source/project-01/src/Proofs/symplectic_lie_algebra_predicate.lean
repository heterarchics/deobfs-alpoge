import Mathlib
import Proofs.theta_series_modular_2
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma symplectic_membership_iff_predicate (A : real_matrix g ℚ) : A ∈ LieAlgebra.Symplectic.sp (Fin g) ℚ ↔ subring_second_projection_condition A := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, subring_second_projection_condition, Matrix.mul_neg, eq_neg_iff_add_eq_zero]

private lemma predicate_preserved_under_ring_map_symmetric_matrix_foundation {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {a : real_matrix g R}
    (h : subring_second_projection_condition a) : subring_second_projection_condition (a.map f) := by
  have left_kernel_of_one_minus_eps : (Matrix.J (Fin g) R).map f = Matrix.J (Fin g) S := by
    simp [Matrix.J, Matrix.fromBlocks_map, Matrix.map_neg, Matrix.map_one]
  unfold subring_second_projection_condition at h ⊢
  rw [← left_kernel_of_one_minus_eps, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add f), h,
    Matrix.map_zero _ (map_zero f)]

private lemma predicate_closed_under_subtraction {R : Type} [CommRing R] {a b : real_matrix g R} (ha : subring_second_projection_condition a) (hb : subring_second_projection_condition b) :
    subring_second_projection_condition (a - b) := by
  unfold subring_second_projection_condition at ha hb ⊢
  rw [transpose_sub, sub_mul, Matrix.mul_sub, sub_add_sub_comm, ha, hb, sub_zero]

private lemma predicate_closed_under_commutator {R : Type} [CommRing R] {a b : real_matrix g R} (ha : subring_second_projection_condition a) (hb : subring_second_projection_condition b) :
    subring_second_projection_condition (a * b - b * a) := by
  unfold subring_second_projection_condition at ha hb ⊢
  have ha' : aᵀ * Matrix.J (Fin g) R = -(Matrix.J (Fin g) R * a) := eq_neg_of_add_eq_zero_left ha
  have hb' : bᵀ * Matrix.J (Fin g) R = -(Matrix.J (Fin g) R * b) := eq_neg_of_add_eq_zero_left hb
  rw [transpose_sub, transpose_mul, transpose_mul, sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, ha', hb']
  simp only [Matrix.mul_neg, ← Matrix.mul_assoc, hb', ha', Matrix.neg_mul, neg_neg, Matrix.mul_sub]
  abel

private lemma lie_elements_are_pos_def {a : real_matrix g ℝ} (h : a ∈ real_span_lie (LieAlgebra.Symplectic.sp (Fin g) ℚ)) :
    subring_second_projection_condition a := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact predicate_preserved_under_ring_map_symmetric_matrix_foundation (Rat.castHom ℝ) ((symplectic_membership_iff_predicate A).1 hA)
  | zero => simp [subring_second_projection_condition]
  | add x y _ _ hx hy =>
    unfold subring_second_projection_condition at hx hy ⊢
    rw [transpose_add, add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul c x _ hx =>
    unfold subring_second_projection_condition at hx ⊢
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

private lemma predicate_implies_rational_lie_algebra_span (nonvanishing_bound_abc : uniform_nonvanishing_bound_abc_approximation_bounds_2) (preserves_structure_2 : linear_map_preserves_structures) {a : real_matrix g ℝ} (h : subring_second_projection_condition a) :
    a ∈ real_span_lie (LieAlgebra.Symplectic.sp (Fin g) ℚ) :=
  (nonvanishing_bound_abc g _ a).2 fun l => Submodule.subset_span ((symplectic_membership_iff_predicate _).2 ((preserves_structure_2 g ⊥ a l).2 h))

private lemma evaluation_preserves_symmetry {τ : valuation_ring_structure g} (hτ : τ.IsSymm) {a : real_matrix g ℂ} (ha : subring_second_projection_condition a) : (ev τ a).IsSymm := by
  have hP : fromCols (1 : valuation_ring_structure g) (-τ) = (fromRows τ (1 : valuation_ring_structure g))ᵀ * Matrix.J (Fin g) ℂ := by
    rw [transpose_fromRows, Matrix.J, fromCols_mul_fromBlocks, hτ]
    simp
  have ha' : aᵀ * Matrix.J (Fin g) ℂ = -(Matrix.J (Fin g) ℂ * a) := eq_neg_of_add_eq_zero_left ha
  unfold ev Matrix.IsSymm
  rw [hP, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, J_transpose,
    Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc aᵀ, ha']
  simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]

private lemma sym_of_symm_is_id {M : valuation_ring_structure g} (hM : M.IsSymm) : sym (main_result_3_2 M) = M := by
  ext i j
  simp only [sym, main_result_3_2, of_apply]
  split_ifs
  · rfl
  · exact hM.apply i j

private def antisym_to_sym_linear (g : ℕ) : upper_triangle_function g →ₗ[ℂ] valuation_ring_structure g where
  toFun := sym
  map_add' v w := by ext i j; simp only [sym, of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> rfl
  map_smul' c v := by ext i j; simp only [sym, of_apply, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl

theorem main_hypotheses_conjunction_holds_symmetric_matrix_foundation : main_hypotheses_a_implies_conclusion_a := by
  intro aeval_ring_hom_transcendence_composite_result _ nonvanishing_bound_abc preserves_structure_2 dim_bound_implication_2 g τ hτ
  have left_kernel_of_one_minus_eps : ∀ τ' ∈ symm_implies g, subring_second_projection_condition (cast_to_complex τ') := fun τ' h => (aeval_ring_hom_transcendence_composite_result g τ' h).2.1.2.1
  refine ⟨LieAlgebra.Symplectic.sp (Fin g) ℚ, ⟨hτ, fun A hA => (symplectic_membership_iff_predicate A).1 hA, fun A hA => ?_⟩,
    ?_, ?_⟩
  · exact predicate_implies_rational_lie_algebra_span nonvanishing_bound_abc preserves_structure_2 (predicate_closed_under_commutator (left_kernel_of_one_minus_eps τ hτ) (predicate_preserved_under_ring_map_symmetric_matrix_foundation (Rat.castHom ℝ) ((symplectic_membership_iff_predicate A).1 hA)))
  · ext τ'
    exact ⟨fun h => h.1, fun h => ⟨h, predicate_implies_rational_lie_algebra_span nonvanishing_bound_abc preserves_structure_2 (predicate_closed_under_subtraction (left_kernel_of_one_minus_eps τ' h) (left_kernel_of_one_minus_eps τ hτ))⟩⟩
  · have hL : real_span_lie (LieAlgebra.Symplectic.sp (Fin g) ℚ) ⊓ P_monotone_decreasing τ ≤ pp (complex_structure_I τ) := fun a ha => by
      have h2 := ha.2
      simp only [P_monotone_decreasing, pp, LinearMap.mem_ker, LinearMap.add_apply] at h2 ⊢
      rw [add_comm]
      exact h2
    have hE := dim_bound_implication_2 g τ hτ _ (LinearMap.range (antisym_to_sym_linear g)) hL fun a ha =>
      ⟨main_result_3_2 (ev τ (a.map ofReal)), sym_of_symm_is_id (evaluation_preserves_symmetry hτ.1
        (predicate_preserved_under_ring_map_symmetric_matrix_foundation Complex.ofRealHom (lie_elements_are_pos_def ha.1)))⟩
    have hr : Module.finrank ℂ (LinearMap.range (antisym_to_sym_linear g)) ≤ Fintype.card (finset_inr_univ g) :=
      (LinearMap.finrank_range_le _).trans (by simp)
    unfold ex_mem_degree_sum
    omega

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
