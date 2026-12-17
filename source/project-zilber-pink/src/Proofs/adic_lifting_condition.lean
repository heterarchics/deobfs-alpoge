import Proofs.equivariant_scaling_property

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_degree_bounded

variable {p : ℕ} [Fact p.Prime] {v : transcendental_witness p} {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData}
def ultrafilter_limit_structure_probabilistic_independence_bounds_3 (𝒜 : ∀ M, Set (refined_local_solution_data v C s M)) : Prop := ∀ L M, L ∣ 3 * M → M.Coprime p → ∀ b ∈ 𝒜 L, ∀ x' y E', b.is_pull_family x' y E' →
  ∃ a ∈ 𝒜 (3 * M), ∃ x η c, (∃ E, a.is_pull_family x y E) ∧ RingHom.comp x η = x' ∧ Over a b η c 1

end almost_complex_lattice_automorphic.matrix_degree_bounded
