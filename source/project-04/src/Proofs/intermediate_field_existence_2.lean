import Proofs.adjoin_algebraic_transcendence
import Proofs.transcendence_basis_fg_2
import Proofs.alg_independence_galois

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.transcendence_basis_module_bounds
open IntermediateField GT Set
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)

theorem make_instance (q : Type) {Ω R : Type} [Field q] [Field Ω] [Field R] [Algebra q Ω] [Algebra Ω R] (f : field_extension_finitely_generated Ω R) (property_transfer_to_module : algebraic_elements_in_bottom Ω R) :
    ∃ (Ω₀ : IntermediateField q Ω) (R₀ : IntermediateField Ω₀ R), independent_pair_structure Ω R₀.val ∧ field_extension_finitely_generated q Ω₀ ∧ field_extension_finitely_generated Ω₀ R₀ ∧ algebraic_elements_in_bottom Ω₀ R₀ := by
  let _ : Algebra q R := ((algebraMap Ω R).comp (algebraMap q Ω)).toAlgebra
  have : IsScalarTower q Ω R := .of_algebraMap_eq fun _ => rfl
  obtain ⟨s, G, fs, constraint_function, -, top, tr⟩ := wronskian_resultant_transcendence_invariance.reduction_map_lift_addMonoidHom f finite_empty
  obtain ⟨R₁, f₁, hs, hG⟩ : ∃ R₁ : IntermediateField q R, R₁.FG ∧ (∀ x ∈ s, algebraMap Ω R x ∈ R₁) ∧ ∀ a ∈ G, a ∈ R₁ :=
    ⟨adjoin q (algebraMap Ω R '' s ∪ G), fg_adjoin_of_finite ((fs.image _).union constraint_function), fun x m => subset_adjoin _ _ (.inl ⟨x, m, rfl⟩), fun a m => subset_adjoin _ _ (.inr m)⟩
  obtain ⟨Ω₀, h₀⟩ : ∃ Ω₀ : IntermediateField q Ω, ∀ x, x ∈ Ω₀ ↔ algebraMap Ω R x ∈ R₁ := ⟨R₁.comap (IsScalarTower.toAlgHom q Ω R), fun _ => Iff.rfl⟩
  refine ⟨Ω₀, adjoin Ω₀ G, ⟨top_unique (top.ge.trans (adjoin.mono _ _ _ fun a m => ⟨⟨a, subset_adjoin _ _ m⟩, rfl⟩)), tr Ω₀ fun x m => ⟨⟨x, (h₀ x).2 (hs x m)⟩, rfl⟩⟩,
    ?_, wronskian_resultant_transcendence_invariance.finite_transcendence_degree_transcendence_degree_adjoin constraint_function, fun a al => ?_⟩
  · have l : Ω₀.map (IsScalarTower.toAlgHom q Ω R) ≤ R₁ := by
      rintro _ ⟨x, m, rfl⟩
      exact (h₀ x).1 m
    have := essFiniteType_iff.2 (GT.algebraic_independence_finite_generation.fg_subfield_inheritance l f₁)
    exact fg_top_iff.2 (Algebra.EssFiniteType.of_surjective (Ω₀.equivMap (IsScalarTower.toAlgHom q Ω R)).symm.toAlgHom (AlgEquiv.surjective _))
  · obtain ⟨x, hx⟩ := mem_bot.1 (property_transfer_to_module a ((al.algebraMap (A := R)).tower_top Ω))
    have m : (a : R) ∈ R₁ := adjoin_mem_subfield (RingHom.id R) R₁.toSubfield (fun c => (h₀ c.1).1 c.2) hG a.2
    exact mem_bot.2 ⟨⟨x, (h₀ x).2 (hx.symm ▸ m)⟩, Subtype.ext hx⟩

theorem gen (lifted_char_poly_eval : implies_full_data) (sub : height_transfer_through_algebraic_map_derivation_approximation_framework) (down : height_property_simplified_transfer) (to_function : height_property_existence_and_transfer_derivation_approximation_framework) (pow : steinberg_definition) (cmp : property_closed_under_supremum) (gal_action_on_points : torus_fourier_theta_series) (partial_sum_mul_element : existence_algebraic_intermediate_field) (q : Type) {k Ω R : Type} [Field q] [Field k] [Field Ω] [Field R] [CharZero q]
    [Algebra q dual_algebraic_closure_Q] [Algebra.IsAlgebraic q dual_algebraic_closure_Q] [Algebra q k] [Algebra k Ω] [Algebra Ω R] (property_transfer_to_module : algebraic_elements_in_bottom Ω R) (g : transcendence_basis_derivation_property Ω R) :
    ∃ n₀, ∀ n ≥ n₀, universal_embedding_property k Ω R (Fin n) fun L _ _ _ _ _ => ∃ W : IntermediateField k L, transcendence_basis_derivation_property k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L := by
  let _ : Algebra q Ω := ((algebraMap k Ω).comp (algebraMap q k)).toAlgebra
  obtain ⟨Ω₀, R₀, fr, f, f₀, compat_cond⟩ := make_instance q g.1 property_transfer_to_module
  have e (x : q) : algebraMap Ω₀ Ω (algebraMap q Ω₀ x) = algebraMap k Ω (algebraMap q k x) := (IsScalarTower.algebraMap_apply q Ω₀ Ω x).symm
  exact fin (q := q) (k := k) (Ω₀ := Ω₀) (R₀ := R₀) lifted_char_poly_eval sub down to_function pow gal_action_on_points partial_sum_mul_element cmp e R₀.val fr f f₀ compat_cond property_transfer_to_module g

theorem intermediate_field_existence_via_implication_chain : derivation_approximation_framework.main_theorem_implication_chain_2_derivation_approximation_framework := by
  intro lifted_char_poly_eval sub down to_function pow cmp gal_action_on_points partial_sum_mul_element k Ω R _ _ _ _ _ _ _ _ property_transfer_to_module g
  have : Algebra.IsAlgebraic ℚ dual_algebraic_closure_Q := AlgebraicClosure.isAlgebraic ℚ
  exact gen (k := k) lifted_char_poly_eval sub down to_function pow cmp gal_action_on_points partial_sum_mul_element ℚ property_transfer_to_module g
end derivation_approximation_framework.transcendence_basis_module_bounds
