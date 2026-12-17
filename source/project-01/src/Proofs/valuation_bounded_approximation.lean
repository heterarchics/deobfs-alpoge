import Proofs.valuation_height_framework
import Proofs.adjoin_homomorphism_lift
import Proofs.valuation_adjoin_units
import Proofs.discriminant_valuation_bounds
set_option autoImplicit false
noncomputable section
namespace valuation_height_framework.separating_poly_degree
open Set reduction_valuation_roth derivation_approximation_framework transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J
theorem valuation_bounded_approximation_from_factorization (derivation_order_bound_from_hypotheses : valuation_height_framework.derivation_order_bound) (namespace_derivation_extension_result : derivation_approximation_framework.def_factorization_condition) (differential_ideal_condition_holds_algebraic_independence_transfer_4 : derivation_approximation_framework.def_differential_ideal_condition) (compact_set_of_matrices : valuation_height_framework.jordan_decomposition_limit) : valuation_height_framework.valuation_bounded_approximation_property := by
  intro Ω R _ _ _ _ n z D co ι _ J x ⟨j₀, _, x₀⟩ m m0 g block_map kl
  have key : ∀ O : ValuationSubring R, Over Ω O → ∃ u : Fin n → R, (exists_nonvanishing_homogeneous J O.valuation x → ∀ j, O.valuation (u j) = 1) ∧
      ∃ _ : Unit, O.valuation g ≤ O.valuation (normalized_jacobian_ratio D u ^ m) := fun O o => by
    by_cases g_at_base : g = 0
    · exact ⟨1, fun _ _ => map_one _, (), by rw [g_at_base, map_zero]; exact zero_le⟩
    by_cases off : exists_nonvanishing_homogeneous J O.valuation x
    · obtain ⟨j, valuation_ratio_of_bases, l⟩ := off
      have xj : x j ≠ 0 := (Valuation.pos_iff _).1 (((Valuation.pos_iff O.valuation).2 x₀).trans_le (l j₀))
      have q : ∀ (V : ValuationSubring R) i, x i / x j ∈ V ↔ V.valuation (x i) ≤ V.valuation (x j) := fun V i => by
        rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 xj)]
      have a := ((differential_ideal_condition_holds_algebraic_independence_transfer_4 Ω R co.1 _ z D co.G_composition _ m _).2.2 g block_map).2.2 _ (fun i => x ((Fintype.equivFin ι).symm i) / x j) fun V _ h => by
        have b : exists_nonvanishing_homogeneous J V.valuation x := ⟨j, valuation_ratio_of_bases, fun i => (q V i).1 (by simpa using h (Fintype.equivFin ι i))⟩
        exact ite_eq_left fun _ => b
      obtain ⟨u, valuation_subring_from_family, b⟩ := derivation_order_bound_from_hypotheses Ω R n z D co m m0 _ _ m g (fun V v => (a V v).mono (one_mul _).le) O o fun i => (q O _).2 (l _)
      rw [one_mul] at b
      obtain ⟨y, -, parameter_y_at_least_one, y2⟩ := discriminant_valuation_bounds.single_embedding_main_theorem_framework (D := D) valuation_subring_from_family fun e => g_at_base (by simpa [e, m0.ne'] using b)
      exact ⟨y, fun _ => parameter_y_at_least_one, (), by rwa [map_pow, y2]⟩
    obtain ⟨l, e, h, e_maps_into_O, -, q⟩ := namespace_derivation_extension_result Ω R co.1 _ z D co.G_composition m m0 g g_at_base kl O o
    have h0 : ∏ c, h c ≠ 0 := fun a => g_at_base (by rw [q, a, div_zero, zero_pow m0.ne', mul_zero])
    refine ⟨h, fun a => absurd a off, (), ?_⟩
    rw [q, discriminant_valuation_bounds.j_invariant_like fun j => Finset.prod_ne_zero_iff.1 h0 j (Finset.mem_univ j), mul_div_cancel_left₀ _ h0, map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (prod_mem fun j _ => e_maps_into_O j))
  obtain ⟨U, T, H⟩ := unit_group_valuation_control.exp_linear_map (Ω := Ω) compact_set_of_matrices J x (fun u : Fin n → R => u) g (fun u (_ : Unit) => normalized_jacobian_ratio D u ^ m) key
  refine ⟨U, T, fun O => ?_⟩
  obtain ⟨u, units_map_matrix, a, c, c1, -, b⟩ := H O
  refine ⟨u, units_map_matrix, b.trans ?_, a⟩
  rw [map_mul, map_pow]
  refine mul_le_mul' ?_ le_rfl
  rcases c1 with rfl | c1
  · rw [map_one, map_one]
    exact height_one_le_derivation_approximation_framework _ _
  · exact valuation_le_height (fun c : T => algebraMap Ω R c) O ⟨c, c1⟩
end valuation_height_framework.separating_poly_degree
