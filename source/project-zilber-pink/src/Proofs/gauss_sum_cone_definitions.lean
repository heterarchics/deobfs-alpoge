module
public import Proofs.cone_construction_error_bound
public import Proofs.p_adic_cone_construction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space

def one_point_zmod_conversion (p : ℕ) (s : Option ℤ) : OnePoint (ZMod p) :=
  s.elim OnePoint.infty fun s => ((s : ZMod p) : OnePoint (ZMod p))

def linear_combination_mod_pn {p n : ℕ} {I : Type} (E : I → saturation_set → ZMod (p ^ n)) (i j : I) (s : Option ℤ) : saturation_set → ZMod (p ^ n) :=
  s.elim (E j) fun s ω => E i ω + (s : ZMod (p ^ n)) * E j ω

def cone_bound_expression (p n : ℕ) [Fact p.Prime] {I : Type} (b : I → ℕ → ℝ → ℝ≥0) (i j : I) (A : Finset I) (t : ℝ≥0) : ℝ :=
  t * Cone.lift_sum_formula p n (b j) +
    ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p fun μ => b i m μ - b j m μ) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p fun μ => min t μ.toNNReal) +
    t * ∑ α ∈ A, Cone.lift_sum_formula p n (b α)

end additive_combinatorics_sieve.Field
