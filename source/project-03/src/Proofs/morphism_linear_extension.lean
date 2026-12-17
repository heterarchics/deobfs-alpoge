import Proofs.empty_module_placeholder
import Proofs.alg_pullback_smul
import Proofs.tensor_product_ring_hom
import Proofs.algebraic_extension_countability
import Proofs.alg_closed_extension_exists
import Proofs.analytic_continuation_property
import Proofs.analytic_continuation_property_2
import Proofs.scheme_morphism_point_transfer
import Proofs.module_map_composition
import Proofs.matrix_theta_equivalence
import Proofs.galois_descend_spec_morphism
import Proofs.ring_aut_torsion

open galois_stabilizer_arithmetic kz_exponential_property group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry sigma_decomposition_and_lattice Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace lattice_reindexing_linear_maps.galois_lattice_torsion

variable {K F M M' : intermediate_field_Q_galois_stabilizer_arithmetic} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {B : proper_integral_group_object_galois_stabilizer_arithmetic F} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ low_rank_decomposition_circuit_complexity_encoding_3 A e}
  {j' : V (Fin g') →+ low_rank_decomposition_circuit_complexity_encoding_3 B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : pair_of_rational_vectors (Fin g) →+ kz_exponential_property.main_structure_unitary_approximation_setup A} {π' : pair_of_rational_vectors (Fin g') →+ kz_exponential_property.main_structure_unitary_approximation_setup B}

theorem abelian_module_periodicity_structure.morphism_extension_along_linear_map (h : abelian_module_periodicity_structure A X π) (h' : abelian_module_periodicity_structure B Y π') {ψ : pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin g')}
    (l : matrix_equivalence_via_linear_map X.Ω Y.Ω ψ) (k : ∀ a, π a = 0 → π' (ψ a) = 0) :
    ∃ φ : kz_exponential_property.main_structure_unitary_approximation_setup A →+ kz_exponential_property.main_structure_unitary_approximation_setup B, alg_pullback_condition φ ∧ ∀ a, φ (π a) = π' (ψ a) := by
  obtain ⟨j, t, p⟩ := h.cone_eval_polynomial_analytic
  obtain ⟨j', t', p'⟩ := h'.cone_eval_polynomial_analytic
  obtain ⟨N, hN⟩ := l
  obtain ⟨P, hP⟩ := t.sg.lift_equiv_from_images
  obtain ⟨P', hP'⟩ := t'.sg.lift_equiv_from_images
  have e1 : ∀ a, P'.symm (N *ᵥ P (replace_form a)) = replace_form (ψ a) := fun a => by
    rw [hP, ← hN, ← hP', P'.symm_apply_apply]
  obtain ⟨f, hf⟩ : ∃ f : low_rank_decomposition_circuit_complexity_encoding_3 A e →+ low_rank_decomposition_circuit_complexity_encoding_3 B e, ∀ a, f (j a) = j' (P'.symm (N *ᵥ P a)) :=
    ⟨_, j.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv t.surjective_cover)
      ⟨j'.comp (P'.symm.toLinearEquiv.toAddMonoidHom.comp (N.mulVecLin.toAddMonoidHom.comp
        P.toLinearEquiv.toAddMonoidHom)), fun a ha => by
          obtain ⟨b, rfl⟩ := torsion_free_lattice_embedding one_ne_zero (x := a) (by simpa using t.ker.1 ha)
          refine (congrArg j' (e1 b)).trans ?_
          rw [← p', k b (map_injective_for_fields A e rfl (((p b).trans ha).trans (map_zero _).symm)), map_zero]⟩⟩
  obtain ⟨φ, a, b⟩ := equivariant_map_lift f fun σ s => t.box_eqv t' Y.half_dim_intersection (N := N) (fun a a' q => by
    rw [hf, hP, ← q, ← hP', P'.symm_apply_apply]) s
  exact ⟨φ, a, fun x => map_injective_for_fields B e rfl (by rw [b, p, hf, e1, p'])⟩

end lattice_reindexing_linear_maps.galois_lattice_torsion

end
