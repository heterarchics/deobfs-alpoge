import Proofs.lattice_reduction_valuation
import Proofs.step_pairing_bound
import Proofs.step_function_components
import Proofs.boolean_free_lattice_eval
import Proofs.entropy_determinant_submodule_degree
import Proofs.counting_function_gaussian
import Proofs.distinguished_subset
import Proofs.translated_set_distance
import Proofs.scaled_metric_witness
import Proofs.submodule_vanishing_filter
import Proofs.entropy_step_convolution
import Proofs.continuous_lub_selection
import Proofs.matrix_map_lattice_preservation
import Proofs.step_function_matrix_poly

open scoped NNReal BigOperators

noncomputable section

namespace multivariate_polynomial_homogeneous.gaussian_prime_sum_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space valued_lattice
open entropy_decomposition_determinant.measure_minkowski_constructions.mirror_pair_structure (support_function_set)

def truncated_log_sum (A : adelic_structure) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ support_function_set m, Real.log ℓ * translated_relation_scaled_measure.rel_translated_distance ℓ (φ * m.factorization ℓ) U U'

def full_log_series (A : adelic_structure) (U U' : A.M.Sub Unit) : ℝ :=
  ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_join_defect ℓ U U'

def tree_leaf_count_gaussian_prime_sum_bounds {α : Type} : boolean_formula α → ℕ
  | .atom _ => 1
  | .sup x y => tree_leaf_count_gaussian_prime_sum_bounds x + tree_leaf_count_gaussian_prime_sum_bounds y
  | .inf x y => tree_leaf_count_gaussian_prime_sum_bounds x + tree_leaf_count_gaussian_prime_sum_bounds y

def tree_evaluate {α : Type} (g : α → ℝ) : boolean_formula α → ℝ
  | .atom a => g a
  | .sup x y => tree_evaluate g x + tree_evaluate g y
  | .inf x y => tree_evaluate g x + tree_evaluate g y

def tree_pairwise_interaction (A : adelic_structure) (P : Nat.Primes) {α : Type} (f : α → A.M.Sub Unit) : boolean_formula α → ℝ
  | .atom _ => 0
  | .sup x y => tree_pairwise_interaction A P f x + tree_pairwise_interaction A P f y + A.prime_join_defect P (x.eval f) (y.eval f)
  | .inf x y => tree_pairwise_interaction A P f x + tree_pairwise_interaction A P f y + A.prime_join_defect P (x.eval f) (y.eval f)

def truncated_sum_bound : Prop := ∀ (A : adelic_structure) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ →
  0 ≤ truncated_log_sum A m φ U U' ∧ truncated_log_sum A m φ U U' ≤ Real.log m * φ * rel U U'

def truncated_sum_subadditivity : Prop :=
  ∀ (A : adelic_structure) (m : ℕ) (φ : ℝ) (U U' u_sub : A.M.Sub Unit), 0 ≤ φ →
    truncated_log_sum A m φ U u_sub ≤ truncated_log_sum A m φ U U' + truncated_log_sum A m φ U' u_sub

def full_series_bound_property : Prop :=
  ∀ (A : adelic_structure) (d : entropy_structure A) (U U' : A.M.Sub Unit), A.sub_module_closure_inductive U → A.sub_module_closure_inductive U' →
    0 ≤ full_log_series A U U' ∧ full_log_series A U U' ≤ 4 - d.deg U - d.deg U' ∧
    d.deg U + d.deg U' - 4 ≤ d.deg (U ⊔ U') ∧ d.deg U + d.deg U' - 4 ≤ d.deg (U ⊓ U')

def tree_degree_bound_property : Prop :=
  ∀ (A : adelic_structure) (d : entropy_structure A) (α : Type) (f : α → A.M.Sub Unit) (D : ℝ) (x : boolean_formula α),
    x.holds_free_lattice_evaluation (fun a => A.sub_module_closure_inductive (f a) ∧ -D ≤ d.deg (f a)) →
      A.sub_module_closure_inductive (x.eval f) ∧ -d.deg (x.eval f) + 4 ≤ tree_leaf_count_gaussian_prime_sum_bounds x * (D + 4)

def prime_sum_small_tail : Prop :=
  ∀ (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P, 0 ≤ f P) →
    Summable (fun P : Nat.Primes => Real.log P * f P) →
    ∑' P : Nat.Primes, Real.log P * f P ≤ X → 0 < η →
    ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P, P ∉ B → f P ≤ η

def prime_subset_bound : Prop := ∀ (s : Finset Nat.Primes) (f : Nat.Primes → ℝ) (X η : ℝ),
  (∀ P ∈ s, 0 ≤ f P) → ∑ P ∈ s, Real.log P * f P ≤ X → 0 < η →
  ∃ B ⊆ s, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P ∈ s, P ∉ B → f P ≤ η

def reduction_exceptional_primes : Prop :=
  ∀ (A : adelic_structure) (d : entropy_structure A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : boolean_formula α),
    x.holds_free_lattice_evaluation (fun a => A.sub_module_closure_inductive (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
    ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ tree_leaf_count_gaussian_prime_sum_bounds x * (4 + tree_leaf_count_gaussian_prime_sum_bounds x * (D + 4)) / (η * Real.log 2) ∧
      ∀ P, P ∉ B → tree_pairwise_interaction A P f x ≤ tree_leaf_count_gaussian_prime_sum_bounds x * η

def reduction_preserves_lattice_ops : Prop :=
  ∀ (A : adelic_structure) (_ : entropy_structure A) (P : Nat.Primes) (U U' : A.M.Sub Unit), A.sub_module_closure_inductive U → A.sub_module_closure_inductive U' →
    join_meet_val_diff (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U') ≤ A.prime_join_defect P U U' ∧
    join_meet_val_diff (A.red P (U ⊓ U')) (A.red P U ⊓ A.red P U') ≤ A.prime_join_defect P U U'

def reduction_eval_triangle_ineq : Prop :=
  ∀ (A : adelic_structure) (_ : entropy_structure A) (P : Nat.Primes) (α : Type) (f : α → A.M.Sub Unit)
    (V : α → (A.res P).M.Sub Unit) (x : boolean_formula α), x.holds_free_lattice_evaluation (fun a => A.sub_module_closure_inductive (f a)) →
    join_meet_val_diff (A.red P (x.eval f)) (x.eval V) ≤
      tree_evaluate (fun a => join_meet_val_diff (A.red P (f a)) (V a)) x + tree_pairwise_interaction A P f x

def reduction_eval_exceptional_primes : Prop :=
  ∀ (A : adelic_structure) (d : entropy_structure A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : boolean_formula α),
    x.holds_free_lattice_evaluation (fun a => A.sub_module_closure_inductive (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
    ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ tree_leaf_count_gaussian_prime_sum_bounds x * (4 + tree_leaf_count_gaussian_prime_sum_bounds x * (D + 4)) / (η * Real.log 2) ∧
      ∀ P, P ∉ B → ∀ V : α → (A.res P).M.Sub Unit,
        join_meet_val_diff (A.red P (x.eval f)) (x.eval V) ≤
          tree_evaluate (fun a => join_meet_val_diff (A.red P (f a)) (V a)) x + tree_leaf_count_gaussian_prime_sum_bounds x * η

def gaussian_cdf_lipschitz : Prop := ∀ (d b b' : ℝ), 0 < d →
  |gaussian_tail_probability_entropy_decomposition_determinant d b - gaussian_tail_probability_entropy_decomposition_determinant d b'| ≤ |b - b'| / (d * Real.sqrt (2 * Real.pi))

def gaussian_step_value_gaussian_prime_sum_bounds : Prop := ∀ (L : Type) [valued_complete_lattice L] (y : step_function_structure_entropy_decomposition_determinant L) (v : ℝ≥0), 0 < v →
  y.C_measure_equals = ProbabilityTheory.gaussianReal 0 v →
    ∀ c : ℝ, val (y.step c) = gaussian_tail_probability_entropy_decomposition_determinant (Real.sqrt v) c

def gaussian_step_distance_bound_gaussian_prime_sum_bounds : Prop :=
  ∀ (L : Type) [valued_complete_lattice L] (x w : step_function_structure_entropy_decomposition_determinant L) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
    w.C_measure_equals = ProbabilityTheory.gaussianReal 0 v → dist x w ≤ e →
    join_meet_val_diff (x.step b) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def reduced_gaussian_step_distance_bound : Prop :=
  ∀ (A : adelic_structure) (P : Nat.Primes) (y : A.M.F) (w : (A.res P).M.F) (v : ℝ≥0) (e r b : ℝ),
    0 < v → 0 < r → w.C_measure_equals = ProbabilityTheory.gaussianReal 0 v →
    dist (A.res_functorial_map P y) w ≤ e →
    join_meet_val_diff (A.red P (y.step b)) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def all_hypotheses_conjunction_gaussian_prime_sum_bounds : Prop :=
  truncated_sum_bound ∧ truncated_sum_subadditivity ∧ full_series_bound_property ∧ tree_degree_bound_property ∧
    prime_sum_small_tail ∧ prime_subset_bound ∧ reduction_exceptional_primes ∧ reduction_preserves_lattice_ops ∧ reduction_eval_triangle_ineq ∧
    reduction_eval_exceptional_primes ∧ gaussian_cdf_lipschitz ∧ gaussian_step_value_gaussian_prime_sum_bounds ∧ gaussian_step_distance_bound_gaussian_prime_sum_bounds ∧
    reduced_gaussian_step_distance_bound

end multivariate_polynomial_homogeneous.gaussian_prime_sum_bounds
