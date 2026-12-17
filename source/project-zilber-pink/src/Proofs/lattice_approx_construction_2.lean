import Proofs.schanuel_approximation_bounds
import Proofs.valuation_approximation

namespace bounded_height_framework.E.lattice_approximation_construction

def def_lattice_approximation_construction_2 (n : ℕ) : ℕ := (108 * n + 72) * (n + 1) + mem_sup_iff_sub_mul 2000 n + 10
def def_lattice_approximation_construction_3 (n : ℕ) : ℕ := 530 + 224 * n
def def_lattice_approximation_construction_4 (n : ℕ) : ℕ := 2 * (def_lattice_approximation_construction_2 n * def_lattice_approximation_construction_3 n) + 10 * (def_lattice_approximation_construction_2 n + 30)

open entropy_decomposition_determinant in
def main_hypothesis_statement_lattice_approximation_construction : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A), d.good_curve_structure 2000 → ∀ (n : ℕ) (J t : ℝ), 0 < n →
  10 ^ 6 * ((mem_sup_iff_sub_mul 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (def_lattice_approximation_construction_2 n * def_lattice_approximation_construction_3 n) ≤ J → Real.log J ≤ t →
  schanuel_constants_2.house_bound_automorphism d (fun p _ _ _ 𝒥 => module_map_teichmuller.good_combinatorial_property (p := p) 𝒥) n 10 2 (def_lattice_approximation_construction_2 n) (def_lattice_approximation_construction_2 n * def_lattice_approximation_construction_3 n) J t

end bounded_height_framework.E.lattice_approximation_construction
