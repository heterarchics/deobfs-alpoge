import Proofs.lattice_map_compatibility
import Proofs.theta_function_lattice_4
import Proofs.standard_etale_chart

namespace sigma_decomposition_and_lattice.J

open Matrix galois_stabilizer_arithmetic group_action_lifting group_action_lifting.T vanishing_ideal_cone_geometry ring_automorphism_lifting.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : intermediate_field_Q_galois_stabilizer_arithmetic}
  {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}

structure analytic_group_data (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (Λ : AddSubgroup (Fin g → ℂ))
    (K : AddSubgroup (V (Fin g))) (G : AddSubgroup ((Fin g → ℂ) × V (Fin g))) : Prop where
  sg : symmetric_positive_definite_imaginary Ω
  energy_vector : is_lattice Λ
  le : K ≤ polarization_lattice g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ polarization_lattice g, m • l ∈ K
  left : ∀ z, ∃ a, (z, a) ∈ G
  right : ∀ a, ∃ z, (z, a) ∈ G
  fst : ∀ z, (z, 0) ∈ G ↔ z ∈ Λ
  snd : ∀ a, (0, a) ∈ G ↔ a ∈ K
  gaussians_is_gaussian : ∀ x, ∃ q : (Fin g → ℂ) → connected_decomposition_group_action (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (one_point_coords 4 Ω a b)) = c • q z

def local_differentiability_condition_galois_lattice_decomposition (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ A) (σ : RingAut ℂ) (φ : A → A) : Prop :=
  ∀ x, ∃ q : (Fin g → ℂ) → connected_decomposition_group_action (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a a', φ (j a) = j a' → affine_transform Ω a' = z → ∃ c : ℂ, (fun b => σ (one_point_coords 4 Ω a b)) = c • q z

structure galois_module_structure_galois_lattice_decomposition (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ A)
    (φ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' M) →* Module.End ℤ A) : Prop where
  sg : symmetric_positive_definite_imaginary Ω
  ker : j.ker ≤ polarization_lattice g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ polarization_lattice g, j (m • l) = 0
  mem : ∀ σ a, φ σ (j a) ∈ j.range
  tor : ∀ (n : ℕ) y, n ≠ 0 → n • y = 0 → ∃ S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ σ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' M),
    (∀ z ∈ S, σ.1 (e z) = e z) → φ σ y = y
  gaussians_is_gaussian : ∀ σ, local_differentiability_condition_galois_lattice_decomposition Ω j σ.1 (φ σ)

structure continuity_law_structure {n : Type} [Fintype n] [DecidableEq n] (E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic) (θ : pair_of_rational_vectors n → algebraic_closure_Q_galois_stabilizer_arithmetic)
    (Φ : stabilizer_of_intermediate_field M →* AddMonoid.End (pair_of_rational_vectors n ⧸ integer_lattice_vanishing_ideal_cone_geometry n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, linear_map_compatibility_group_action_lifting E θ g.1 N U ∧ ∀ a : pair_of_rational_vectors n, N • a ∈ integer_lattice_vanishing_ideal_cone_geometry n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ g : stabilizer_of_intermediate_field M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

end sigma_decomposition_and_lattice.J
