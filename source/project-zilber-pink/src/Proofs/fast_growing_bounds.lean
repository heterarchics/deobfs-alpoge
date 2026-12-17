import Proofs.coefficient_transfer_property
import Proofs.aeval_congruence_bounds
import Proofs.valuation_integrality_spectral

set_option autoImplicit false
namespace fast_growing_bounds_algebraic
open almost_complex_lattice_automorphic
def X.X_definition (F : ℕ → ℕ) (S : zeta_measure_structure) : Prop := ∀ D U₀ R, basis_existence_decomposition.good_subspace_with_prime_rank R D U₀ → gl_scaling_invariance.setup_structure S D U₀ (F R)
theorem J.J_fast_growing_bounds_algebraic {F : J.Sc} {S : zeta_measure_structure} (b : basis_existence_decomposition.prime_existence_in_cover) (g : fast_growing_structure F) (n : uniform_filtration_lift_structure F S) (a : X.existence_of_c_n F S) (o : X.secondary_theorem_hypotheses F S) : X.X_definition F S := fun D U₀ R h => by
  obtain ⟨r₀, l, _, r2, submatrix_2⟩ := b R D U₀ h
  obtain ⟨-, box_projection_property, E, ⟨s, -, p, al, -⟩, r, -, q⟩ := h
  have k := n.nm D 3 R s (J.compatible_structure_from_base s.1)
  exact ⟨⟨box_projection_property, E, p, al, r, q⟩, J.weight_function_sieve_bilinear_intersection_axioms (J.sd_bounded_by_dim s (J.infl_le_one_step g R)), ⟨k.r, k.ζ⟩, a D R s ⟨E, p, al⟩, r₀, l.trans (J.infl_le_one_step g R), _, r2, submatrix_2,
    o D R r₀ s ⟨E, p, al⟩ r2 l⟩
end fast_growing_bounds_algebraic
