module
public import Proofs.valuation_extension_complex

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.algebraic_closure_adjoin_properties
open bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds bounded_height_framework_2.gaussian_theta_transformations.Dual bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems NumberField Polynomial IntermediateField
open scoped NNReal ENNReal
variable [Algebra dual_algebraic_closure_Q ℂ]

omit [Algebra dual_algebraic_closure_Q ℂ] in
theorem algebraic_independence_preserved_under_embedding_algebraic_closure_adjoin_properties {L F : Type} [Field L] [Field F] [Algebra L F] [Algebra L ℂ] {ι : Type}
    (x : ι → F) (χ : F →ₐ[L] ℂ) (M : IntermediateField L ℂ) (hM : ∀ i, χ (x i) ∈ M) {y : F}
    (hy : IsAlgebraic (adjoin L (Set.range x)) y) : IsAlgebraic M (χ y) := by
  have hle : (adjoin L (Set.range x)).map χ ≤ M := by
    rw [adjoin_map, adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact hM i
  let f : adjoin L (Set.range x) →+* M :=
    (χ.toRingHom.comp (algebraMap (adjoin L (Set.range x)) F)).codRestrict M
      fun e => hle ((map_mem_map _ χ).mpr e.2)
  exact hy.ringHom_of_comp_eq f χ f.injective (by ext e; rfl)

theorem alg_indep_and_algebraic_under_embedding {K : intermediate_field_Q_abelian_variety_classification} {F : Type} [Field F] [Algebra K F] {g : ℕ} {x : Fin g → F} (hx : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 K x)
    (χ : F →+* ℂ) (hχ : χ.comp (algebraMap K F) = lift_to_extended_index K) :
    AlgebraicIndependent dual_algebraic_closure_Q (χ ∘ x) ∧ ∀ y, algebraic_over_adjoined (χ ∘ x) (χ y) := by
  let alg_hom_extend : F →ₐ[K] ℂ := { χ with commutes' := fun k => RingHom.congr_fun hχ k }
  refine ⟨(hx.1.map' (f := alg_hom_extend) χ.injective).extendScalars dual_algebraic_closure_Q, fun y => ?_⟩
  have := hx.2
  exact algebraic_independence_preserved_under_embedding_algebraic_closure_adjoin_properties x alg_hom_extend ((adjoin dual_algebraic_closure_Q (Set.range (χ ∘ x))).restrictScalars K)
    (fun i => subset_adjoin dual_algebraic_closure_Q _ (Set.mem_range_self i)) (Algebra.IsAlgebraic.isAlgebraic y)

theorem algebraic_under_algebra_map {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F] {g : ℕ} {T : Fin g → F} (hT : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q T)
    (a : F →ₐ[dual_algebraic_closure_Q] ℂ) (y : F) : algebraic_over_adjoined (a ∘ T) (a y) := by
  have := hT.2
  exact algebraic_independence_preserved_under_embedding_algebraic_closure_adjoin_properties T a _ (fun i => subset_adjoin dual_algebraic_closure_Q _ (Set.mem_range_self i))
    (Algebra.IsAlgebraic.isAlgebraic y)

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.algebraic_closure_adjoin_properties
