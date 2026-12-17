import Proofs.fisher_metric_correction
import Proofs.euclidean_isometric_embedding
set_option autoImplicit false
noncomputable section
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic UniformSpace
namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem isometry_factorization_from_hypotheses : structure_exists → existence_and_completion → linear_map_norm_bound_spectral_sl2_analytic → characteristic_class_existence → isometry_factorization_existence := by
  intro ge om predicate_pullback_morphism family_restrict_to_inl n N d J
  obtain ⟨m, ⟨Γ⟩⟩ := ge n
  have h1 : ∀ G : J → hermitian_complex_structure N, ∃ (Z : compact_riemannian_manifold_data n) (ε : Z.M → sq_matrix N), (∃ (Z' : compact_riemannian_manifold_data n) (ε' : Z'.M → sq_matrix N), projection_structure_step_filtration_projection d G Z' ε') →
      projection_structure_step_filtration_projection d G Z ε := fun G => by
    by_cases h : ∃ (Z' : compact_riemannian_manifold_data n) (ε' : Z'.M → sq_matrix N), projection_structure_step_filtration_projection d G Z' ε'
    · exact h.imp fun _ h => h.imp fun _ h _ => h
    · exact ⟨@compact_riemannian_manifold_data.mk n Empty _ _ _ (ChartedSpace.empty _ _) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) fun x => x.elim,
        fun _ => 0, fun q => (h q).elim⟩
  choose Z ε morphism_evaluation_at_points using h1
  have K := fun G => (om n _ Γ (Z G)).1.some
  choose b hb using fun G => ((om n _ Γ (Z G)).2 (K G)).2
  have ι := fun r => (linear_embedding_extension.main_assembly (Fin r × Fin r)).some
  have h2 : ∀ G, ∃ θ : (J → hermitian_complex_structure N) →ₗ[ℂ] lp_two_complex, projection_structure_step_filtration_projection d G (Z G) (ε G) → ∀ ξ μ, homogeneous_ideal_vanishing_condition d G ξ (ε G) μ →
      θ ξ = ((√((K G).rank_in_subset : ℝ) : ℝ) : ℂ)⁻¹ • ι _ (to_int_finsupp (self_matrix_representation (b G) ((K G).a_component μ))) := fun G => by
    by_cases h : projection_structure_step_filtration_projection d G (Z G) (ε G)
    swap
    · exact ⟨0, fun q => (h q).elim⟩
    have v := fun ξ => (family_restrict_to_inl.1 n N d J G ξ _ _ h).2
    have f := fun ξ μ index_map_x μ' p q => predicate_pullback_morphism n _ Γ _ (K G) _ _ (hb G) μ μ' ((v ξ).2 μ p).1 ((v index_map_x).2 μ' q).1
    refine (linear_embedding_extension.exists_derivation_extending (fun ξ μ => homogeneous_ideal_vanishing_condition d G ξ (ε G) μ) _ (v 0).1 (fun a ξ μ index_map_x μ' p q => ⟨_, ((v ξ).2 μ p).2.2 a index_map_x μ' q, ?_⟩)
      fun μ μ' p q => ?_).imp fun _ h _ => h
    · rw [((f _ _ _ _ p q).1 a).2, map_add, map_add, map_add, map_smul, map_smul, map_smul, smul_add, smul_comm]
    · rw [(f _ _ _ _ p q).2.1 (((v 0).2 μ p).2.1 μ' q)]
  choose θ hθ using h2
  refine ⟨θ, m, Γ, Z, ε, K, fun G h => ⟨morphism_evaluation_at_points G h, ?_⟩⟩
  rintro _ rfl
  exact ⟨b G, ι _, hb G, hθ G (morphism_evaluation_at_points G h)⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic
