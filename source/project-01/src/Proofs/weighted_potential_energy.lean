import Proofs.truncated_log_weighted_sum
import Proofs.degree_truncation_shift
import Proofs.step_function_entropy
import Proofs.height_prime_eventual_bound
import Proofs.height_prime_bounds_2
import Proofs.hasse_deriv_submodule_bound
import Proofs.cone_partial_sum_bounds
import Proofs.clamp_lipschitz_bounds

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.compatible_shift_sequences
open entropy_decomposition_determinant entropy_decomposition_determinant.adelic_structure normed_smul_metric_space

variable {A : adelic_structure} (d : entropy_structure A)

def local_height (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ := d.deg T + Real.log q * A.prime_eval_at_point q T n

def dual_weighted_def (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ := d.D y - Real.log q * (A.pl q).b y n

def prime_excluded_weighted_sum_group_action_invariance (A : adelic_structure) (q : Nat.Primes) (U U' : A.M.Sub Unit) : ℝ :=
  relation_path_of_length.full_log_weighted_sum A U U' - Real.log q * A.prime_join_defect q U U'

def product_formula_admissible {k : ℕ} (E : bounded_matrix_family A k) : ℝ :=
  ∑ v, d.D (E.z v) - d.D (E.ef (0, 1)) + 186 * (E.is_real_vector : ℝ) ^ 2 * Real.log (2 * E.H * E.is_real_vector)

abbrev act_on_subgroup (A : adelic_structure) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (T : A.M.Sub Unit) : A.M.Sub Unit := (A.act.hom g).app Unit T

def renaming_disjoint_prop (I : Finset pair_index_type_entropy_decomposition_determinant) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : Prop := ∃ K, Disjoint I K ∧ Renaming g.1 K

structure weighted_potential_structure (A : adelic_structure) (I : Finset pair_index_type_entropy_decomposition_determinant) (Φ : A.M.F → ℝ) (quadratic_fourier_condition : ℕ) (a a' μ : ℝ) : Prop where
  box : ∀ y z, A.finite_step_range_condition y → A.finite_step_range_condition z → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y quadratic_fourier_condition → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z quadratic_fourier_condition → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ g y, renaming_disjoint_prop I g → A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y quadratic_fourier_condition → Φ y - a' * hermitian_norm y.shift_by_neg_mean ≤ Φ (A.toadmissible_structure_entropy_decomposition_determinant.sigma_fst_is_type_fn g y)
  le : ∀ y, A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y quadratic_fourier_condition → Φ y ≤ a * hermitian_norm y.shift_by_neg_mean

end bounded_height_framework_2.E.compatible_shift_sequences
