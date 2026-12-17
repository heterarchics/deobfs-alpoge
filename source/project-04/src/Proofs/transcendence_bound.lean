import Proofs.transcendence_conditions
import Proofs.derivation_transcendence_basis_3
import Proofs.transcendence_degree_bounds_2
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.computable_transcendence_bounds
open IntermediateField GT Set MvPolynomial
theorem def_reindex_slice (le : transcendence_main_conjectures.uniform_bounded_property) : ∃ c : ℕ → ℕ, Computable c ∧ (∀ σ, σ ≤ c σ) ∧ ∀ (σ N : ℕ), N ≤ σ → ∀ {k L W : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Field W] [Algebra k L] [Algebra k W]
    (ξ : Fin N → L) (j : W →ₐ[k] L), (∀ w, j w ∈ adjoin k (range ξ)) → transcendence_basis_derivation_property k W → orbit_quotient_type (c σ) k W := by
  obtain ⟨m, cm, hm⟩ := le
  refine ⟨fun n => n + m n, computable_add_self cm, fun _ => Nat.le_add_right _ _, ?_⟩
  intro σ N l k L W _ _ _ _ _ _ _ ξ j h gt
  obtain ⟨n, z, D, a, g, h1, h2, h3, h4, h5⟩ := transcendence_main_conjectures.span_power_intermediate_field.tag_of (hm σ).1 ((hm σ).2 k W derivation_approximation_framework.span_power_intermediate_field.property_transfer_to_module ((trdeg_bound_via_adjoin_membership j h).trans (Nat.cast_le.2 l)) gt)
  exact ⟨n, z, D, a, g, h1, h2, h3, h4.trans (Nat.le_add_left _ _), h5⟩
theorem step_indicator_diff_orthogonal_pair_lattice_steps {k : Type} [Field k] {N δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : derivation_approximation_framework.span_relation_weighted_sum_generators.main_sieve_estimate δ X) : derivation_approximation_framework.span_relation_weighted_sum_generators.main_sieve_estimate δ' X := c.imp fun _ c => ⟨fun A hA => (c.1 A hA).trans h, c.2⟩
end transcendence_main_conjectures.computable_transcendence_bounds
