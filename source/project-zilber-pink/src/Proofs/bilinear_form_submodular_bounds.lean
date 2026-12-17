import Proofs.sieve_bilinear_intersection_axioms

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

def bilinear_form_nonneg_bounded_bilinear_form_box_bounds : Prop :=
  ∀ (A : masking_structure) (q : Nat.Primes) (a : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (U U' : A.M.Sub Unit), a ≠ 0 →
    0 ≤ A.B.prime_sum_log_relation q a U U' ∧ A.B.prime_sum_log_relation q a U U' ≤ local_height_weight a * valued_lattice.rel U U'

def bilinear_form_triangle_ineq_bilinear_form_box_bounds : Prop :=
  ∀ (A : masking_structure) (q : Nat.Primes) (a : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (U U' u_sub : A.M.Sub Unit), a ≠ 0 →
    A.B.prime_sum_log_relation q a U u_sub ≤ A.B.prime_sum_log_relation q a U U' + A.B.prime_sum_log_relation q a U' u_sub

def bilinear_form_submodular_bound : Prop :=
  ∀ (A : masking_structure) (q : Nat.Primes) (a : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (U U' V : A.M.Sub Unit), a ≠ 0 → A.sub_module_closure_inductive U → A.sub_module_closure_inductive U' →
    A.B.prime_sum_log_relation q a (U ⊔ U') V ≤ A.B.prime_sum_log_relation q a U V + A.B.prime_sum_log_relation q a U' V + A.B.prime_excluded_weighted_sum_group_action_invariance q U U' ∧
    A.B.prime_sum_log_relation q a V (U ⊓ U') ≤ A.B.prime_sum_log_relation q a V U + A.B.prime_sum_log_relation q a V U' + A.B.prime_excluded_weighted_sum_group_action_invariance q U U' ∧
    adjusted_log_norm q a * valued_lattice.rel U U' - A.B.prime_sum_log_relation q a U U' ≤ A.B.prime_excluded_weighted_sum_group_action_invariance q U U'

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
