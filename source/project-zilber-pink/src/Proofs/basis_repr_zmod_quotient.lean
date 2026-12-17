module
public import Proofs.galois_matrix_unramified_prime
public import Proofs.event_probability_bounds

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant probabilistic_independence_bounds

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

def basis_repr_to_zmod (b : Module.Basis D ℤ O) (q : ℕ) (t : O) : uniform_ball D q := fun j => ((b.repr t j : ℤ) : ZMod q)

def add_basis_repr_to_zmod (b : Module.Basis D ℤ O) {q : ℕ} (x : uniform_ball D q) (t : O) : uniform_ball D q := x + basis_repr_to_zmod b q t

def basis_repr_max_nat_abs (b : Module.Basis D ℤ O) (t : O) : ℕ := Finset.univ.sup fun j => (b.repr t j).natAbs

def quotient_by_omega {q : ℕ} (Ω : ℕ) (x : uniform_ball D q) : D → ℕ := fun j => (x j).val / Ω

end additive_combinatorics_sieve.Field
