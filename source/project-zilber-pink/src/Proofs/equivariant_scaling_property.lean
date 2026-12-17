import Proofs.adic_over_ring_existence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_degree_bounded
open Matrix

variable {p : ℕ} [Fact p.Prime] {v : transcendental_witness p} {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData}
def structure_equivalence_section_bundle_quotient (D : data_bundle_almost_complex_lattice_automorphic) (r m : ℕ) (U : nat_le_mul_class D.n) (α : sq_matrix D.n ℚ) : Prop := (∃ j, multiplier_structure D D (r ^ j) α) ∧ Eqv r m α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧
  ∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a
def unit_sum_preservation (𝒜 : ∀ M, Set (refined_local_solution_data v C s M)) (r m : ℕ) (c : vec_2 D.n ℝ) (𝔱 : nat_le_mul_class D.n) : Prop := ∀ M, M.Coprime p → ∀ a ∈ 𝒜 (3 * M),
  ∀ U, U = ⊤ ∨ good_submodule_condition c 𝔱 U → ∀ x, ∀ y ∈ D.shifted_set U c, ∀ E (n : ℕ) (b : Fin n → v.V) (h : Fin n → a.R), a.is_pull_family x y E →
    IsUnit (∑ l, b l * x (h l)) → ∃ α x' E', structure_equivalence_section_bundle_quotient D r m U α ∧ a.is_pull_family x' (transpose_2 α c) E' ∧ IsUnit (∑ l, b l * x' (h l))
def over_composition_property (𝒜 : ∀ M, Set (refined_local_solution_data v C s M)) : Prop := ∀ M, ∀ a ∈ 𝒜 M, ∀ c ∈ 𝒜 M, ∀ η g x y E, Over c a η g 1 →
  a.is_pull_family (RingHom.comp x η) y E → ∃ E', c.is_pull_family x y E'

end almost_complex_lattice_automorphic.matrix_degree_bounded
