import Proofs.symplectic_complex_fundamentals

namespace vanishing_ideal_cone_geometry

open Matrix MvPolynomial ring_automorphism_lifting.K
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

abbrev pair_of_rational_vectors (n : Type) : Type := (n → ℚ) × (n → ℚ)

def alternating_dot_product (a b : pair_of_rational_vectors n) : ℚ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def integer_lattice_vanishing_ideal_cone_geometry (n : Type) : AddSubgroup (pair_of_rational_vectors n) :=
  (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1).prod
    (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1)

def scaled_rational_vector_pair {m : ℕ} (b : connected_decomposition_group_action n m) : pair_of_rational_vectors n := (fun i => (b.1 i : ℚ) / m, fun i => (b.2 i : ℚ) / m)

def replace_form (a : pair_of_rational_vectors n) : V n := (fun i => a.1 i, fun i => a.2 i)

structure theta_function_axiomatization (r : ℕ) (e : ℚ → k) (θ : pair_of_rational_vectors n → k) : Prop where
  add : ∀ s t, e (s + t) = e s * e t
  one : e 1 = -1
  even : ∀ a, θ (-a) = θ a
  affine_transform : ∀ a, ∀ l ∈ integer_lattice_vanishing_ideal_cone_geometry n, θ (a + l) = e (l.1 ⬝ᵥ l.2 + alternating_dot_product a l) * θ a
  exists_beta_product_norm_inequality : ∃ c : connected_decomposition_group_action n r → ℚ, ∀ a : Fin (2 * r) → pair_of_rational_vectors n,
    r ^ Fintype.card n * ∏ i, θ (a i - (r : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b, e (c b + alternating_dot_product (scaled_rational_vector_pair b) (∑ j, a j)) * ∏ i, θ (a i + scaled_rational_vector_pair b)

def theta_non_degenerate (r : ℕ) (θ : pair_of_rational_vectors n → k) : Prop := ∀ a, ∃ b, r • b ∈ integer_lattice_vanishing_ideal_cone_geometry n ∧ θ (a + b) ≠ 0

def theta_term_vanishing_ideal_cone_geometry (m : ℕ) (e : ℚ → k) (θ : pair_of_rational_vectors n → k) (a : pair_of_rational_vectors n) (b : connected_decomposition_group_action n m) : k :=
  e (alternating_dot_product (scaled_rational_vector_pair b) (m • a)) * θ (m • a + scaled_rational_vector_pair b)

end vanishing_ideal_cone_geometry
