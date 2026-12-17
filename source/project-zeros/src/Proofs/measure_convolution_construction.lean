module
public import Proofs.binomial_cone_transform
public import Proofs.gamma_bound_majorant
public import Proofs.teichmuller_rep_linear_map
public import Proofs.separated_section

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.cone_separation_and_measure
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} (S : zeta_measure_structure D)

def index_split (ι : ℕ ↪ ℕ) (r : ℕ) : product_finite_type → Fin (r + 1) → ZMod (p ^ 1) :=
  fun ω l => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (l : ℕ) : finsupp_zmod_p_pow p 0) ω

def def_height_bounds_and_constructions_3 (U : Set ℝ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (r : ℕ) (v : option_int_type) : W.M.F :=
  cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (index_split ι r) v ⊞₂ ((r : ℝ≥0) / 2) • S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1)

end spectral_character_approximation.cone_evaluation_bounds.cone_separation_and_measure
