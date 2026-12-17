import Proofs.bounded_degree_family_2
import Proofs.transcendence_basis_transfer_3

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.delta_integrality_discriminant.V
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
open derivation_approximation_framework
theorem V_from_conditions (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (rel : derivation_approximation_framework.multivariate_polynomial_vanishing_condition) : transcendence_main_conjectures.V.bounded_degree_transfer_bounded_degree_family_properties := by
  intro wp F _ _ Q main_upper_bound_expression hQ Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D tangent_struct tb teichmuller_rep_eval property_transfer_to_module gt
  obtain ⟨σ, _, s, hs⟩ := derivation_approximation_framework.nonvanishing_rank_stop.transcendence_basis_exists_field_embedding_algebraic_transfer main_upper_bound_expression
  letI := Fintype.ofFinite σ
  letI := Classical.decEq σ
  letI : Algebra dual_algebraic_closure_Q Ω := ((algebraMap F Ω).comp (algebraMap dual_algebraic_closure_Q F)).toAlgebra
  letI : Algebra dual_algebraic_closure_Q R := ((algebraMap F R).comp (algebraMap dual_algebraic_closure_Q F)).toAlgebra
  haveI : IsScalarTower dual_algebraic_closure_Q F Ω := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower dual_algebraic_closure_Q Ω R := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω R _
  obtain ⟨m, m0, l, r, ψ, bi, h1, h2⟩ := wp Ω R (σ ⊕ τ) κ (Sum.elim (algebraMap F Ω ∘ s) t) y D (field_extension_finitely_generated.trans main_upper_bound_expression tangent_struct) (transcendence_basis_glue hs tb) teichmuller_rep_eval property_transfer_to_module gt
  have box_theta_transform : Fintype.card σ ≤ Q := by
    rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_fintype] at hQ
    exact_mod_cast hQ
  refine ⟨m, m0, l, r, ψ, bi, h1, fun Λ _ _ => (h2 Λ).imp fun a h => ⟨h.1, fun L _ _ _ _ ι power_2 D' f' O o => ?_⟩⟩
  letI : Algebra dual_algebraic_closure_Q L := ((algebraMap F L).comp (algebraMap dual_algebraic_closure_Q F)).toAlgebra
  haveI : IsScalarTower dual_algebraic_closure_Q F L := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower dual_algebraic_closure_Q Ω L := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω L _
  have g := h.2 L ι power_2
  have poly_size_bound : IsTranscendenceBasis dual_algebraic_closure_Q (Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι) := by
    have := (transcendence_basis_glue hs f'.tb).comp_equiv (Equiv.sumAssoc σ τ ((Λ × Fin r) × κ))
    convert this using 1
    ext ((i | i) | i)
    · exact (IsScalarTower.algebraMap_apply F Ω L _).symm
    · rfl
    · rfl
  obtain ⟨⟨D₁, f₁, -⟩, -⟩ := lifted_char_poly_eval dual_algebraic_closure_Q L (field_extension_finitely_generated.trans main_upper_bound_expression f'.fg) _ _ poly_size_bound
  let e : τ ⊕ (Λ × Fin r) × κ ↪ (σ ⊕ τ) ⊕ (Λ × Fin r) × κ := Function.Embedding.inr.sumMap (Function.Embedding.refl _)
  have int_mv_polynomial_eval : Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι ∘ e = Z t y ι := by ext (i | i) <;> rfl
  refine ((rel dual_algebraic_closure_Q F L _ _ _ D₁ D' e f₁ (by rw [int_mv_polynomial_eval]; exact f') ?_).2 O o _ _ _).1 ((g D₁ f₁ O o.val_tendsto_inf).mono ((pow_le_pow_left' (ht_monotone_in_diameter (height_one_le_derivation_approximation_framework _ _) fun i => ?_) _).trans
    (pow_le_pow_right' (height_one_le_derivation_approximation_framework _ _) (Nat.mul_le_mul_right _ (by rw [Fintype.card_sum]; omega)))))
  swap
  · show O.valuation (algebraMap Ω L (Sum.elim (algebraMap F Ω ∘ s) t ((Fintype.equivFin _).symm i))) ≤ _
    rcases (Fintype.equivFin (σ ⊕ τ)).symm i with j | j
    · exact ((O.valuation_le_one_iff _).2 (IsScalarTower.algebraMap_apply F Ω L (s j) ▸ o.2 _)).trans (height_one_le_derivation_approximation_framework _ _)
    · simpa using valuation_le_height (algebraMap Ω L ∘ transcendence_main_conjectures.V.over_of_apply t) O (Fintype.equivFin τ j)
  rintro ((i | i) | i) hi
  · exact ⟨s i, IsScalarTower.algebraMap_apply F Ω L _⟩
  · exact (hi ⟨.inl i, rfl⟩).elim
  · exact (hi ⟨.inr i, rfl⟩).elim
end transcendence_main_conjectures.delta_integrality_discriminant.V
