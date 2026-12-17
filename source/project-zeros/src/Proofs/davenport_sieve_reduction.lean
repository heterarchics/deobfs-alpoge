module
public import Proofs.cone_integral_square_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.security_energy_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p}

def reduce_mod_p_davenport_sieve_inequalities {r n : ℕ} (Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)) (j : ℕ) : product_finite_type → Fin (r + 1) → ZMod p :=
  fun ω α => tensor_decomposition_constrained p j (Z ω α)

def shifted_weight_function_davenport_sieve_inequalities (r : ℕ) (ω c : ℝ → ℝ≥0) (i : Fin (r + 1)) : ℝ → ℝ≥0 := (r - (i : ℕ)) • ω + c

def construct_mf_from_data (D : dense_data_structure W) {r : ℕ} (γ : Fin (r + 1) → ℝ → ℝ≥0) (e : product_finite_type → Fin (r + 1) → ZMod p) : option_int_type → W.M.F
  | none => span_of_finset_pairwise Finset.univ fun i => D.filter_set_def (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (γ (Fin.rev i))) fun ω => e ω i
  | some u => span_of_finset_pairwise Finset.univ fun i => D.filter_set_def (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (γ i)) fun ω => binomial_power_matrix (u : ZMod p) (e ω) i

end spectral_character_approximation.cone_evaluation_bounds.security_energy_estimates
