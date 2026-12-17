import Proofs.transcendence_basis_transfer_3
import Proofs.transcendence_basis_transfer_5

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.valuation_power_bounds_2
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
theorem real_exponential_relation_implies_approximation_transfer (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (rel : derivation_approximation_framework.poly_property_implication) : derivation_approximation_framework.approximation_property_transfer_derivation_approximation_framework := by
  intro wp F _ _ main_upper_bound_expression Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D tangent_struct tb G_composition holds_commutation_under_algebra_map gt
  obtain ⟨σ, _, s, hs⟩ := derivation_approximation_framework.nonvanishing_rank_stop.transcendence_basis_exists_field_embedding_algebraic_transfer main_upper_bound_expression
  letI := Fintype.ofFinite σ
  letI := Classical.decEq σ
  letI : Algebra dual_algebraic_closure_Q Ω := ((algebraMap F Ω).comp (algebraMap dual_algebraic_closure_Q F)).toAlgebra
  letI : Algebra dual_algebraic_closure_Q R := ((algebraMap F R).comp (algebraMap dual_algebraic_closure_Q F)).toAlgebra
  haveI : IsScalarTower dual_algebraic_closure_Q F Ω := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower dual_algebraic_closure_Q Ω R := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω R _
  obtain ⟨m, m0, c, l, r, b, ψ, h1, h2⟩ := wp Ω R (σ ⊕ τ) κ (Sum.elim (algebraMap F Ω ∘ s) t) y D (field_extension_finitely_generated.trans main_upper_bound_expression tangent_struct) (transcendence_basis_glue hs tb) G_composition holds_commutation_under_algebra_map gt
  refine ⟨m, m0, c, l, r, b, ψ, h1, fun n L _ _ _ _ ι power_sum_product_bound => ?_⟩
  letI : Algebra dual_algebraic_closure_Q L := ((algebraMap F L).comp (algebraMap dual_algebraic_closure_Q F)).toAlgebra
  haveI : IsScalarTower dual_algebraic_closure_Q F L := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower dual_algebraic_closure_Q Ω L := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω L _
  obtain ⟨a, g, ne⟩ := h2 n L ι power_sum_product_bound
  refine ⟨a, fun D' f' O o => ?_, ne⟩
  have poly_size_bound : IsTranscendenceBasis dual_algebraic_closure_Q (Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι) := by
    have := (transcendence_basis_glue hs f'.tb).comp_equiv (Equiv.sumAssoc σ τ (Fin n × κ))
    convert this using 1
    ext ((i | i) | i)
    · exact (IsScalarTower.algebraMap_apply F Ω L _).symm
    · rfl
    · rfl
  obtain ⟨⟨D₁, f₁, -⟩, -⟩ := main_result_6_2 dual_algebraic_closure_Q L (field_extension_finitely_generated.trans main_upper_bound_expression f'.fg) _ _ poly_size_bound
  let e : τ ⊕ Fin n × κ ↪ (σ ⊕ τ) ⊕ Fin n × κ := Function.Embedding.inr.sumMap (Function.Embedding.refl _)
  have int_mv_polynomial_eval : Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι ∘ e = Z t y ι := by ext (i | i) <;> rfl
  refine ((rel dual_algebraic_closure_Q F L _ _ _ D₁ D' e f₁ (by rw [int_mv_polynomial_eval]; exact f') ?_).2 O o _ _ _).1 (g D₁ f₁ O o.alg_indep_elim)
  rintro ((i | i) | i) hi
  · exact ⟨s i, IsScalarTower.algebraMap_apply F Ω L _⟩
  · exact (hi ⟨.inl i, rfl⟩).elim
  · exact (hi ⟨.inr i, rfl⟩).elim
end derivation_approximation_framework.valuation_power_bounds_2
