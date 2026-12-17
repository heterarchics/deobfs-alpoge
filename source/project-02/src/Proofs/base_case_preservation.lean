import Proofs.schmidt_frame_properties
import Proofs.identity_det_nonsingular

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

theorem base_case_preservation_holds : curve_bijection_implies_bounded_determinant := by
  intro sp deg_lex_monomial_order _ n F K _ _ _ _ _ _ C g n₀ n₁ N L X s b e hf hex
  have hx (γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q) : C.ρ γ X.x = X.x := by
    obtain ⟨j, l, l', -, -, h⟩ := hf.x
    simp [h, C.fix]
  have key (γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q) : (∀ i, ∃ j, γ (b i) = b j) ∧ ∀ w ∈ weight_set n₀ n₁, ∀ j, C.ρ γ (e w j) = e w j := by
    have hl := (sp.extend dual_algebraic_closure_Q K).2 (γ : dual_algebraic_closure_Q →+* dual_algebraic_closure_Q) (C.ρ γ) (C.aeval_intertwining γ)
    obtain ⟨σ, hσ⟩ := sp.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ dual_algebraic_closure_Q K dual_algebraic_closure_Q _ _ _ hl
    have hX : ∀ᶠ _ : Unit in (pure () : Ultrafilter Unit), X.x = C.ρ γ X.x := .of_forall fun _ => (hx γ).symm
    refine ⟨fun i => ?_, fun w hw a => ?_⟩
    · obtain ⟨_, h⟩ := ((sp.conn_near_roots _ _ dual_algebraic_closure_Q K dual_algebraic_closure_Q _ _ _ hl X (fun _ => X) σ hX hσ s b).2 hex).exists
      obtain ⟨m, h⟩ | ⟨y, h1, h2, h3⟩ := h i
      · have h' : γ (b i) = γ m := by rw [map_natCast]; exact h
        exact ⟨i, by rw [γ.injective h', map_natCast]⟩
      · obtain ⟨j, hj⟩ := hf.branch.restricted_degree y h1 h2
        exact ⟨j, (hj.trans h3).symm⟩
    · obtain ⟨h1, J, h2, h3⟩ := hf.basis w hw
      obtain ⟨_, h4⟩ := ((sp.triple_from_pair _ _ dual_algebraic_closure_Q K dual_algebraic_closure_Q _ _ _ hl X (fun _ => X) σ hX hσ w).1 _ (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 h1 a)).exists
      refine ((deg_lex_monomial_order dual_algebraic_closure_Q K X s b hf.branch C.z w _ _ h1).2 J (fun j => (h2 j).2) (identity_matrix_nonsingular h3)).2.2 _ h4 _
        (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 h1 a) fun j => ?_
      obtain ⟨_, h5⟩ := ((sp.fiber_cardinality_bound_weierstrass_curve_lattice_embedding _ _ dual_algebraic_closure_Q K dual_algebraic_closure_Q _ _ _ hl X (fun _ => X) σ hX hσ).2.1 C.z (J j) (e w a)).exists
      simp only [C.fix] at h5
      refine h5.trans ?_
      rw [h3]
      split_ifs <;> simp
  exact ⟨fun γ => (key γ).1, fun γ _ => hx γ, fun w hw j γ _ => (key γ).2 w hw j⟩

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
