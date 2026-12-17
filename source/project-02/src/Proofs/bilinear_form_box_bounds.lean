import Proofs.sieve_bilinear_intersection_axioms

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

def equivariance_condition_bilinear_form_box_bounds : Prop :=
  ∀ (A : masking_structure) (q : Nat.Primes) (g : exists_renaming_subgroup) (n : A.X q), (∀ T, A.sub_module_closure_inductive T → A.local_height q (g • n) (A.act_on_subgroup g T) = A.local_height q n T) ∧
    ∀ y, A.finite_step_range_condition y → A.dual_weighted_def q (g • n) (g • y) = A.dual_weighted_def q n y

def lipschitz_bound_adelic : Prop :=
  ∀ (A : masking_structure) (q : Nat.Primes) (n n' : A.X q), (A.prime_subgroup q).atom_2 n = 0 → (A.prime_subgroup q).atom_2 n' = 0 →
    (∀ T, |A.local_height q n T - A.local_height q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |A.dual_weighted_def q n y - A.dual_weighted_def q n' y| ≤ Real.log q * (norm_from_origin y.shift_by_neg_mean * dist n n')) ∧
    ∀ S T : A.M.Sub Unit, |A.B.prime_eval_at_point q S n - A.B.prime_eval_at_point q T n| ≤ √(valued_lattice.join_meet_val_diff S T) * dist n chain_of_boxes.o

def linear_scaling_identity : Prop :=
  ∀ (A : masking_structure) (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (x : ℝ≥0), (A.prime_subgroup q).atom_2 n = 0 →
    A.dual_weighted_def q n (x • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T) = -(x * A.local_height q n T)

def subadditivity_bound_bilinear_form_box_bounds_2 : Prop :=
  ∀ (A : masking_structure) (q : Nat.Primes) (n : A.X q) (y z : A.M.F) (R : ℕ), (A.prime_subgroup q).atom_2 n = 0 → 1 ≤ R → A.finite_step_range_condition y →
    A.finite_step_range_condition z → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R →
    A.dual_weighted_def q n (y ⊞₂ z) ≤ A.dual_weighted_def q n y + A.dual_weighted_def q n z + 2000 * R * Real.log (2 * R)

def lattice_parallelogram_inequality : Prop :=
  ∀ (A : masking_structure) (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.sub_module_closure_inductive S → A.sub_module_closure_inductive T → 0 ≤ A.B.prime_excluded_weighted_sum_group_action_invariance q S T ∧
    A.local_height q n S + A.local_height q n T + A.B.prime_excluded_weighted_sum_group_action_invariance q S T ≤ A.local_height q n (S ⊔ T) + A.local_height q n (S ⊓ T) + 4

def step_approximation_property_bilinear_form_box_bounds : Prop :=
  ∀ (A : masking_structure) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ), (A.prime_subgroup q).atom_2 n = 0 → A.finite_step_range_condition y →
    matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R → 0 < L → A.equivariant_module (R + L) (A.D y) (measure_minkowski_constructions.parameter_conditions.epsilon_index (a : ℝ) (L : ℝ≥0) y) ∧
    norm_from_origin (measure_minkowski_constructions.parameter_conditions.epsilon_index (a : ℝ) (L : ℝ≥0) y).shift_by_neg_mean ≤ norm_from_origin y.shift_by_neg_mean ∧
    (∀ P, A.fiber_map_x P (measure_minkowski_constructions.parameter_conditions.epsilon_index (a : ℝ) (L : ℝ≥0) y) = measure_minkowski_constructions.parameter_conditions.epsilon_index (a : ℝ) (L : ℝ≥0) (A.fiber_map_x P y)) ∧
    ∃ l : ℤ, a < l ∧ l ≤ a + L ∧
      A.dual_weighted_def q n (measure_minkowski_constructions.parameter_conditions.epsilon_index (a : ℝ) (L : ℝ≥0) y) - A.dual_weighted_def q n y ≤ L * A.local_height q n (y.step l)

def bilinear_subadditivity_bilinear_form_box_bounds : Prop :=
  ∀ (A : masking_structure) (q : Nat.Primes) (x Θ T : A.M.F), (A.prime_subgroup q).b T ((A.prime_subgroup q).scale_selection x) + inner_product_form T.shift_by_neg_mean Θ.shift_by_neg_mean -
    norm_from_origin T.shift_by_neg_mean * √(2 * A.B.bilinear_form_difference_local_relation_admissible_filter q Θ x) ≤ (A.prime_subgroup q).b T ((A.prime_subgroup q).scale_selection (x ⊞₂ Θ))

def quadratic_form_bound_bilinear_form_box_bounds : Prop :=
  ∀ (A : masking_structure) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0), A.finite_step_range_condition w → A.finite_step_range_condition Θ → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations w R →
    matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations Θ R → 0 < N →
    A.B.bilinear_form_difference_local_relation_admissible_filter q (m • Θ) (m • w) ≤ m * (A.B.mod_index q ((N : ℝ≥0) • w) Θ + m * norm_from_origin Θ.shift_by_neg_mean ^ 2 / (2 * N))

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
