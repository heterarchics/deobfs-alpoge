import Proofs.covering_structure_spectral
import Proofs.euclidean_isometric_embedding
set_option autoImplicit false
noncomputable section
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic UniformSpace
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
theorem extended_hypotheses_imply_approximant_existence : extended_hypotheses_spectral_sl2_analytic_2 → existence_of_approximant_spectral_sl2_analytic := by
  intro o n N d a J
  have om := o.ideal_witness_finite_set_property
  have predicate_pullback_morphism := o.linear_map_algebraic_identities
  obtain ⟨m, ⟨𝒢⟩⟩ := o.ideal_dimension_formula n
  have h1 : ∀ G : J → hermitian_complex_structure N, ∃ (Z Y : compact_riemannian_manifold_data n) (ε : Z.M → sq_matrix N) (Γ : Z.M → ℂ) (π : Y.M → Z.M) (Ω : Y.M → ℂ),
      (∃ (Z' : compact_riemannian_manifold_data n) (ε' : Z'.M → sq_matrix N) (Γ' : Z'.M → ℂ), projection_structure_step_filtration_projection d G Z' ε' ∧ nonvanishing_det_condition a Z' Γ') → projection_structure_step_filtration_projection d G Z ε ∧ covering_structure a Z Γ Y π Ω := fun G => by
    by_cases h : ∃ (Z' : compact_riemannian_manifold_data n) (ε' : Z'.M → sq_matrix N) (Γ' : Z'.M → ℂ), projection_structure_step_filtration_projection d G Z' ε' ∧ nonvanishing_det_condition a Z' Γ'
    · obtain ⟨Z, ε, Γ, p, q⟩ := h
      obtain ⟨Y, π, Ω, r⟩ := o.tau_le_W n a Z Γ q
      exact ⟨Z, Y, ε, Γ, π, Ω, fun _ => ⟨p, r⟩⟩
    · have Z : compact_riemannian_manifold_data n := @compact_riemannian_manifold_data.mk n Empty _ _ _ (ChartedSpace.empty _ _) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) fun x => x.elim
      exact ⟨Z, Z, fun _ => 0, fun _ => 0, id, fun _ => 0, fun q => (h q).elim⟩
  choose Z Y ε Γ π Ω morphism_evaluation_at_points using h1
  have K := fun G => (om n _ 𝒢 (Y G)).1.some
  choose b hb using fun G => ((om n _ 𝒢 (Y G)).2 (K G)).2
  have ι := fun r => (linear_embedding_extension.main_assembly (Fin r × Fin r)).some
  have h2 : ∀ G, ∃ θ : (J → hermitian_complex_structure N) →ₗ[ℂ] lp_two_complex, projection_structure_step_filtration_projection d G (Z G) (ε G) ∧ covering_structure a (Z G) (Γ G) (Y G) (π G) (Ω G) → ∀ ξ μ, homogeneous_ideal_vanishing_condition d G ξ (ε G) μ →
      θ ξ = ((√((K G).rank_in_subset : ℝ) : ℝ) : ℂ)⁻¹ • ι _ (to_int_finsupp (self_matrix_representation (b G) ((K G).a_component (μ ∘ π G)))) := fun G => by
    by_cases h : projection_structure_step_filtration_projection d G (Z G) (ε G) ∧ covering_structure a (Z G) (Γ G) (Y G) (π G) (Ω G)
    swap
    · exact ⟨0, fun q => (h q).elim⟩
    have v := fun ξ => (o.Box_g6_eval.1 n N d J G ξ _ _ h.1).2
    have c := (o.matrix_determinant_diophantine_approximation n a _ _ _ _ _ h.2).2.2.2.2.1
    have f := fun ξ μ index_map_x μ' p q => predicate_pullback_morphism n _ 𝒢 _ (K G) _ _ (hb G) (μ ∘ π G) (μ' ∘ π G) ((c _).1 ((v ξ).2 μ p).1) ((c _).1 ((v index_map_x).2 μ' q).1)
    refine (linear_embedding_extension.exists_derivation_extending (fun ξ μ => homogeneous_ideal_vanishing_condition d G ξ (ε G) μ) _ (v 0).1 (fun t ξ μ index_map_x μ' p q => ⟨_, ((v ξ).2 μ p).2.2 t index_map_x μ' q, ?_⟩)
      fun μ μ' p q => ?_).imp fun _ h _ => h
    · rw [show (t • μ + μ') ∘ π G = t • (μ ∘ π G) + μ' ∘ π G from rfl, ((f _ _ _ _ p q).1 t).2, map_add, map_add, map_add, map_smul, map_smul,
        map_smul, smul_add, smul_comm]
    · have e := (c (μ - μ')).2.1 (((v 0).2 μ p).2.1 μ' q)
      rw [show (μ - μ') ∘ π G = μ ∘ π G - μ' ∘ π G from rfl] at e
      rw [(f _ _ _ _ p q).2.1 e]
  choose θ hθ using h2
  refine ⟨θ, m, 𝒢, Z, Y, ε, Γ, π, Ω, K, fun G h => ⟨(morphism_evaluation_at_points G h).1, (morphism_evaluation_at_points G h).2, ?_⟩⟩
  rintro _ rfl
  exact ⟨b G, ι _, hb G, hθ G (morphism_evaluation_at_points G h)⟩
end ideal_saturation_main_theorems.spectral_sl2_analytic
