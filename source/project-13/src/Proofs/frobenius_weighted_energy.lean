import Proofs.log_weighted_prime_sums
import Proofs.degree_truncation_shift
import Proofs.step_function_entropy
import Proofs.height_prime_eventual_bound
import Proofs.height_prime_bounds
import Proofs.hasse_deriv_submodule_bound
import Proofs.cone_partial_sum_bounds
import Proofs.clamp_lipschitz_bounds

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.global_zeta_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.adelic_structure normed_smul_metric_space

variable {A : adelic_structure} (d : entropy_structure A)

def submodule_e (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ := d.deg T + Real.log q * A.prime_eval_at_point q T n

def dual_weighted_def (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ := d.D y - Real.log q * (A.pl q).b y n

def prime_excluded_weighted_sum_group_action_invariance (A : adelic_structure) (q : Nat.Primes) (U U' : A.M.Sub Unit) : ℝ :=
  step_function_submodule_bounds.full_log_weighted_sum A U U' - Real.log q * A.sup_relation_real q U U'

def energy_sum_def {k : ℕ} (E : bounded_matrix_family A k) : ℝ :=
  ∑ v, d.D (E.z v) - d.D (E.ef (0, 1)) + 186 * (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * E.H * E.total_rank_sum)

abbrev act_on_subgroup (A : adelic_structure) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (T : A.M.Sub Unit) : A.M.Sub Unit := (A.act.hom g).app Unit T

end bounded_height_framework.E.global_zeta_properties
