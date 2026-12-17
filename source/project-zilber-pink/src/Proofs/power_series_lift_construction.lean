module
public import Proofs.field_valuation_data

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field.basis_representation_round_trip
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : field_data_structure_field_valuation_galois b c)

def lam : saturation_set → 𝓞 L := fun ω => ∑ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * inv_apply_2 b (G.X k ω)

def top (j : ℕ) : saturation_set → uniform_ball D (G.M 0) := fun ω =>
  basis_repr_to_zmod b (G.M 0) (lam G ω + G.restrict_last_coords * inv_apply_2 b (G.right_divisibility j ω) + (G.S : 𝓞 L) * inv_apply_2 b (G.polynomial_closure j ω))

end additive_combinatorics_sieve.Field.basis_representation_round_trip
