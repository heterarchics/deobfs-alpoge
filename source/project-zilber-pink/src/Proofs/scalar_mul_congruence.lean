import Proofs.rational_span_characterization

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.L
open Matrix Module

theorem relation_M_multiplicative {n M : ℕ} {A B : sq_matrix n ℤ} (C : sq_matrix n ℤ) (h : congruent_mod_n M A B) : congruent_mod_n M (C * A) (C * B) := fun i j => by
  rw [← mul_sub, mul_apply]
  exact Finset.dvd_sum fun k _ => (h k j).mul_left _
theorem action_composition_group_action_height_bounds_2 {n : ℕ} (γ δ : gl_int n) (S : Set (vec_2 n ℝ)) : multiplicative_action_instance (γ * δ) '' S = multiplicative_action_instance γ '' (multiplicative_action_instance δ '' S) := by
  rw [Set.image_image]
  refine Set.image_congr fun x _ => ?_
  rw [multiplicative_action_instance, multiplicative_action_instance, multiplicative_action_instance, mulVec_mulVec, ← gl_int_to_matrix_R_mul]
theorem gl_rep_one {n : ℕ} (S : Set (vec_2 n ℝ)) : multiplicative_action_instance 1 '' S = S :=
  (Set.image_congr fun x _ => (congrArg (· *ᵥ x) gl_int_to_matrix_R_one).trans (one_mulVec x)).trans S.image_id'

theorem field_property_instance : F.theta_abelian_variety_heights := by
  refine fun D M => ⟨fun γ => ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩, fun γ h => ⟨(rank_of_isUnit _
    ⟨⟨_, _, (gl_int_to_matrix_R_inv γ).1, (gl_int_to_matrix_R_inv γ).2⟩, rfl⟩).trans (Fintype.card_fin _), rfl, ad_int_equivariance h, fun y a => h.2.le ⟨y, a, ?_⟩⟩⟩
  · induction h using Subgroup.closure_induction with
    | mem _ h => exact h
    | one => exact ⟨⟨fun x => by simp, gl_rep_one _⟩, fun i j => by simp⟩
    | mul γ δ _ _ h h' => exact ⟨⟨parabolic_automorphism_structure.mul h.1.1 h'.1.1, by rw [action_composition_group_action_height_bounds_2, h'.1.2, h.1.2]⟩, fun i j => by
        simpa using dvd_add (relation_M_multiplicative γ.1 h'.2 i j) (h.2 i j)⟩
    | inv γ _ h => exact ⟨⟨parabolic_automorphism_structure.action_preserves_membership h.1.1 γ.mul_inv, (congrArg _ h.1.2.symm).trans (by
        rw [← action_composition_group_action_height_bounds_2, inv_mul_cancel, gl_rep_one])⟩, fun i j => by
        have := relation_M_multiplicative γ⁻¹.1 h.2 i j
        rwa [γ.inv_mul, mul_one, Matrix.sub_apply, dvd_sub_comm] at this⟩
  · exact congrArg (· *ᵥ y) (Matrix.ext fun i j => (Rat.cast_intCast _).symm)

end almost_complex_lattice_automorphic.L
