module
public import Proofs.sieve_truncated_sequence
public import Proofs.multilinear_form_pairing

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space

def truncate_at_j (j : ℕ) (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W}

def cone_module_from_family {σ : Type} [Fintype σ] (S : zeta_measure_structure D) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0)
    (E : saturation_set → σ → ZMod (p ^ n)) : W.M.F :=
  span_of_finset_pairwise Finset.univ fun α => mollifier_function_construction S n (a α) fun ω => E ω α

def inner_product_of_Z_up (p n : ℕ) [Fact p.Prime] (a b : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ i ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a i)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (b i))

def lift_sum_formula (p n : ℕ) [Fact p.Prime] (a : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ i ∈ Finset.range n, integral_single p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a i))

def defect_log (p n : ℕ) [Fact p.Prime] (a b : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ i ∈ Finset.range n, l2_distance_squared p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a i)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (b i))

def cone_construction_cone_evaluation_decomposition_2 (S : zeta_measure_structure D) (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) (E₁ E₂ : saturation_set → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    W.M.F :=
  scaled_ker_projection (mollifier_function_construction S n a) (mollifier_function_construction S n c) E₁ E₂ v

end additive_combinatorics_sieve.Cone
