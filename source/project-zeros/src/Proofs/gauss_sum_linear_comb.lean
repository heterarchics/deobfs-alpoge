module
public import Proofs.cone_error_bound_2
public import Proofs.p_adic_cone_construction

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space

def one_point_zmod_conversion (p : ℕ) (s : Option ℤ) : OnePoint (ZMod p) :=
  s.elim OnePoint.infty fun s => ((s : ZMod p) : OnePoint (ZMod p))

def linear_combination_mod_pn {p n : ℕ} {I : Type} (E : I → product_finite_type → ZMod (p ^ n)) (i j : I) (s : Option ℤ) : product_finite_type → ZMod (p ^ n) :=
  s.elim (E j) fun s ω => E i ω + (s : ZMod (p ^ n)) * E j ω

def cone_bound_expression (p n : ℕ) [Fact p.Prime] {I : Type} (b : I → ℕ → ℝ → ℝ≥0) (i j : I) (A : Finset I) (t : ℝ≥0) : ℝ :=
  t * Cone.top_val p n (b j) +
    ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => b i m μ - b j m μ) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => min t μ.toNNReal) +
    t * ∑ α ∈ A, Cone.top_val p n (b α)

end additive_combinatorics_sieve.Field
