import Proofs.tower_growth_lattice_bound

namespace bounded_height_framework_2.witt_vector_valuation_filtration
open bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure

namespace lattice_monotone

theorem poly_degree_monotone_algebraic_independence_bounding {τ : Type} {g g' : ℕ} (hg : g ≤ g') {P : MvPolynomial τ ℤ}
    (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

end lattice_monotone

theorem lattice_index_monotonicity : lattice_monotone := by
  intro σ r 𝓛 g g' hg h
  exact ⟨h.1.trans hg, fun i => lattice_monotone.poly_degree_monotone_algebraic_independence_bounding hg (h.2.1 i),
    fun i => lattice_monotone.poly_degree_monotone_algebraic_independence_bounding hg (h.2.2 i)⟩

end bounded_height_framework_2.witt_vector_valuation_filtration
