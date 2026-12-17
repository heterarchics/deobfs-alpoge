import Proofs.bounded_degree_implications
import Proofs.degree_representation
import Proofs.interpolation_degree_bounds

set_option autoImplicit false
namespace transcendence_main_conjectures.polynomial_representation_degree.Y
open MvPolynomial Set IntermediateField
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
open effective_complexity_bounds (U)
open transcendence_main_conjectures.W (iterated_ack bounded_by_m)

theorem eval_witness_bounded_height (opaque_result : transcendence_main_conjectures.S.transcendence_basis_embedding_bound) (S_implies : transcendence_main_conjectures.S.principal_ideal_degree_bound) (limit_result_composition_covering_transfer_prime_ideals : transcendence_main_conjectures.Y.main_conclusion_two) (pulled_back_tangent : transcendence_main_conjectures.Y.prop_minimal_prime_membership) (binomial_poly_def : effective_complexity_bounds.ranking_property) (arbitrary_element_extension : effective_complexity_bounds.effective_transfer_property) (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) : transcendence_main_conjectures.Y.prop_field_generation_by_ratios := by
  intro va
  obtain ⟨C, c1, c2⟩ := pulled_back_tangent
  refine ⟨iterated_ack 7 (100 ^ 4), fun _ => le_rfl, fun s K ι _ _ _ _ _ N T κ c hT L _ _ ξ val_polynomial_sup W le gt => ?_⟩
  have := charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q K).injective
  refine valuation_reduced_set sub (fun L _ _ ξ val_polynomial_sup top W gt => ?_) ξ val_polynomial_sup W le gt
  let _ : Algebra dual_algebraic_closure_Q L := ((algebraMap K L).comp (algebraMap dual_algebraic_closure_Q K)).toAlgebra
  have : IsScalarTower dual_algebraic_closure_Q K L := .of_algebraMap_eq' rfl
  obtain ⟨d, diagonal_twist, V, τ, p₀, k, hV, hτ, rfl, H⟩ := combined_construction (κ := κ) binomial_poly_def arbitrary_element_extension hT val_polynomial_sup S_implies opaque_result va c top gt
  have b : bounded_by_m 7 12 s (iterated_ack 7 12 s) := le_rfl
  have index_three : bounded_by_m 7 (100 ^ 4) s (iterated_ack 7 12 s) := b.mono
  have box_power : bounded_by_m 7 (100 ^ 4) s (C (U 27 (iterated_ack 7 12 s))) := (bounded_by_m.ack_le_add_iter (c1 _) (bounded_by_m.ack_le_add_iter (transcendence_main_conjectures.valuation_approximation_interpolation.W.U_bound_by 27 _) b)).mono
  have box_scalar_multiple : bounded_by_m 7 (100 ^ 4) s 2 := bounded_by_m.mono (j := 1) .le_of_le_default
  obtain ⟨q, m, z, ir⟩ := minimal_prime_zero_locus_membership (S := {p | Sum.elim κ p ∈ {z | effective_complexity_bounds.cost_structure (U 27 (iterated_ack 7 12 s)) (Sum.elim κ p₀) z}}) (p := p₀) fun _ _ => Iff.rfl
  obtain ⟨p, s1, s2, main_theorem_chain_2_main_implication_chains⟩ := c2 (U 27 (iterated_ack 7 12 s)) K ι _ {z | effective_complexity_bounds.cost_structure (U 27 (iterated_ack 7 12 s)) (Sum.elim κ p₀) z} κ (k.trans (effective_complexity_bounds.U_lower_bound _ _)) (fun _ _ a b => effective_complexity_bounds.cost_structure.trans b a) q m
  obtain ⟨T', -, t⟩ := transcendence_main_conjectures.valuation_height_quasi_finite.S.linear_comb_expansion (k := K) τ (monomial_eval_polynomial_representation_degree V ξ) hτ
  have e := limit_result_composition_covering_transfer_prime_ideals K L _ V (Fin d) (monomial_eval_polynomial_representation_degree V ξ) (fun o l => .inl (o, l)) (transcendence_main_conjectures.valuation_height_quasi_finite.S.gen K _ τ) _ (top ▸ fg_adjoin_of_finite (finite_range ξ) : (⊤ : IntermediateField K L).FG) ir
    (fun p' a b => (t p' b).1 fun A r => a A (m.1.2 fun x y => (t x (H x y).1.1).2 (H x y).2 A r)) p₀ ⟨z, (H p₀ fun _ _ => Iff.rfl).1⟩ p ⟨fun A r => s2 r, (H p s1).1⟩ gt
  obtain ⟨a, a1, a2, a3⟩ := fin V diagonal_twist (fun l r => (hV l r).trans index_three) ξ (fun o l => p (.inl (o, l))) (H p s1).1.1 (Φ := transcendence_main_conjectures.Y.filtration_structure_valuation_submodule_constructions (iterated_ack 7 (100 ^ 4) s) κ)
    ⟨X none, effective_complexity_bounds.mvpoly_variable_in_norm_set box_scalar_multiple _, aeval_X _ _, 1, (aeval_X _ _).trans_ne one_ne_zero⟩ fun o l => (main_theorem_chain_2_main_implication_chains _).imp fun P r => ⟨r.1.mono box_power, r.2⟩
  exact ⟨a, a1, a2, e.trans a3⟩
end transcendence_main_conjectures.polynomial_representation_degree.Y
