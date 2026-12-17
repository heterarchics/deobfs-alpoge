import Proofs.truncated_log_weighted_sum
import Proofs.step_function_degree_bounds
import Proofs.entropy_step_convolution_2
import Proofs.eventual_height_prime_bounds
import Proofs.elliptic_height_prime_bounds
import Proofs.hasse_deriv_bounds
import Proofs.convex_cone_partial_sums
import Proofs.clamp_lipschitz_components

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.global_zeta_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A)

def epsilon_lift (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ := d.deg T + Real.log q * A.prime_eval_at_point q T n

def dual_weighted_def (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ := d.D y - Real.log q * (A.pl q).b y n

def prime_excluded_weighted_sum_group_action_invariance (A : matroid_structure_entropy_decomposition_determinant_3) (q : Nat.Primes) (U U' : A.M.Sub Unit) : ℝ :=
  relation_path_of_length.full_log_weighted_sum A U U' - Real.log q * A.prime_join_defect q U U'

def full_point {k : ℕ} (E : bounded_matrix_family A k) : ℝ :=
  ∑ v, d.D (E.z v) - d.D (E.box_sum_over_finite_set (0, 1)) + 186 * (E.is_real_vector : ℝ) ^ 2 * Real.log (2 * E.H * E.is_real_vector)

abbrev act_on_subgroup (A : matroid_structure_entropy_decomposition_determinant_3) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (T : A.M.Sub Unit) : A.M.Sub Unit := (A.act.hom g).app Unit T

def renaming_disjoint_prop (I : Finset pair_index_type_entropy_decomposition_determinant) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : Prop := ∃ K, Disjoint I K ∧ Renaming g.1 K

structure weighted_potential_structure (A : matroid_structure_entropy_decomposition_determinant_3) (I : Finset pair_index_type_entropy_decomposition_determinant) (Φ : A.M.F → ℝ) (cubic_rational_function_identity : ℕ) (a a' μ : ℝ) : Prop where
  box : ∀ y z, A.finite_step_range_condition y → A.finite_step_range_condition z → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y cubic_rational_function_identity → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z cubic_rational_function_identity → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ g y, renaming_disjoint_prop I g → A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y cubic_rational_function_identity → Φ y - a' * p_adic_norm_formula y.is_rat_of ≤ Φ (A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g y)
  le : ∀ y, A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y cubic_rational_function_identity → Φ y ≤ a * p_adic_norm_formula y.is_rat_of

end bounded_height_framework.E.global_zeta_properties
