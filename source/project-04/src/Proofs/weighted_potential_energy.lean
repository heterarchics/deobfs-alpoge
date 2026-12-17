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
namespace bounded_height_framework.E.compatible_shift_sequences
open entropy_decomposition_determinant entropy_decomposition_determinant.adelic_structure normed_smul_metric_space

variable {A : adelic_structure} (d : entropy_structure A)

def product_over_j (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ := d.deg T + Real.log q * A.local_weight_at_prime q T n

def dual_weighted_def (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ := d.D y - Real.log q * (A.pl q).b y n

def prime_excluded_weighted_sum_group_action_invariance (A : adelic_structure) (q : Nat.Primes) (U U' : A.M.Sub Unit) : ℝ :=
  polynomial_conditions_structure.full_log_weighted_sum A U U' - Real.log q * A.prime_join_defect q U U'

def energy_sum_def {k : ℕ} (E : bounded_matrix_family A k) : ℝ :=
  ∑ v, d.D (E.z v) - d.D (E.ef (0, 1)) + 186 * (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * E.H * E.total_rank_sum)

abbrev witt_vector_main_existence (A : adelic_structure) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (T : A.M.Sub Unit) : A.M.Sub Unit := (A.act.hom g).app Unit T

def renaming_disjoint_prop (I : Finset pair_index_type_entropy_decomposition_determinant) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : Prop := ∃ K, Disjoint I K ∧ Renaming g.1 K

structure weighted_potential_structure (A : adelic_structure) (I : Finset pair_index_type_entropy_decomposition_determinant) (Φ : A.M.F → ℝ) (cubic_rational_function_identity : ℕ) (a a' μ : ℝ) : Prop where
  box : ∀ y z, A.finite_step_range_condition y → A.finite_step_range_condition z → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y cubic_rational_function_identity → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z cubic_rational_function_identity → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ g y, renaming_disjoint_prop I g → A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y cubic_rational_function_identity → Φ y - a' * norm_from_origin y.shift_by_neg_mean ≤ Φ (A.toadmissible_structure_entropy_decomposition_determinant.to_mv_poly_unit g y)
  le : ∀ y, A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y cubic_rational_function_identity → Φ y ≤ a * norm_from_origin y.shift_by_neg_mean

end bounded_height_framework.E.compatible_shift_sequences
