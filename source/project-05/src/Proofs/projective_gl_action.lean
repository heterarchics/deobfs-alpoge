module
public import Proofs.cross_ratio_equivalence

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open Matrix

namespace gl2_projective_action

variable {F : Type} [Field F]

theorem gl_two_mul_vec_ne_zero (M : GL (Fin 2) F) {v : Fin 2 → F} (boolean_component_weight : v ≠ 0) :
    (M : Matrix (Fin 2) (Fin 2) F) *ᵥ v ≠ 0 := by
  intro h
  apply boolean_component_weight
  have := congrArg (fun w => ((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ w) h
  rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this

def projective_action_of_gl (M : GL (Fin 2) F) (P : Projectivization F (Fin 2 → F)) : Projectivization F (Fin 2 → F) :=
  Projectivization.mk F ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ P.rep) (gl_two_mul_vec_ne_zero M P.rep_nonzero)

theorem projective_action_mk (M : GL (Fin 2) F) (v : Fin 2 → F) (boolean_component_weight : v ≠ 0) :
    projective_action_of_gl M (Projectivization.mk F v boolean_component_weight) =
      Projectivization.mk F ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ v) (gl_two_mul_vec_ne_zero M boolean_component_weight) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v boolean_component_weight
  unfold projective_action_of_gl
  rw [Projectivization.mk_eq_mk_iff]
  exact ⟨a, by rw [← ha, Units.smul_def, Units.smul_def, Matrix.mulVec_smul]⟩

theorem projective_action_injective (M : GL (Fin 2) F) : Function.Injective (projective_action_of_gl M) := by
  intro P Q h
  unfold projective_action_of_gl at h
  rw [Projectivization.mk_eq_mk_iff] at h
  obtain ⟨a, ha⟩ := h
  rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff]
  refine ⟨a, ?_⟩
  rw [Units.smul_def, ← Matrix.mulVec_smul] at ha
  have := congrArg (fun w => ((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ w) ha
  simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at this
  rwa [Units.smul_def]

theorem gl_action_surjective (M : GL (Fin 2) F) : Function.Surjective (projective_action_of_gl M) := by
  intro Q
  refine ⟨projective_action_of_gl M⁻¹ Q, ?_⟩
  rw [show projective_action_of_gl M⁻¹ Q = Projectivization.mk F (((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).mulVec Q.rep)
      (gl_two_mul_vec_ne_zero M⁻¹ Q.rep_nonzero) from rfl, projective_action_mk]
  conv_rhs => rw [← Q.mk_rep]
  exact (Projectivization.mk_eq_mk_iff _ _ _ _ _).2 ⟨1, by rw [one_smul, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]⟩

theorem projectivization_rep_equiv (hC : gl2_matrix_properties) (hS : nondegenerate_scalar_invariance) {δ : ℕ}
    {f g : homogeneous_form_data F δ} {M : GL (Fin 2) F} (h : f.frobenius_data_unitary_approximation_setup g M) (P : Projectivization F (Fin 2 → F)) :
    g.has_degenerate_orbit (projective_action_of_gl M P).rep ↔ f.has_degenerate_orbit P.rep := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F
    ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ P.rep) (gl_two_mul_vec_ne_zero M P.rep_nonzero)
  unfold projective_action_of_gl
  rw [← ha, Units.smul_def, hS F δ g _ _ a.ne_zero]
  exact hC F δ f g M h P.rep

end gl2_projective_action

open gl2_projective_action in
theorem implies_equiv_preserves_property : gl2_projective_action := by
  intro hC hS F _ δ f g M B h
  have h_set_eq_singleton : {P : Projectivization F (Fin 2 → F) | g.has_degenerate_orbit P.rep} =
      projective_action_of_gl M '' {P | f.has_degenerate_orbit P.rep} := by
    ext Q
    obtain ⟨P, rfl⟩ := gl_action_surjective M Q
    rw [Set.mem_ofPred_eq, (projective_action_injective M).mem_set_image, Set.mem_ofPred_eq]
    exact projectivization_rep_equiv hC hS h P
  unfold homogeneous_form_data.bounded_degenerate_points
  rw [h_set_eq_singleton, (projective_action_injective M).encard_image]

end bounded_height_framework.height_conjectures_and_cross_ratio
