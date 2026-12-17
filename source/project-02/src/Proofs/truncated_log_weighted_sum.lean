module

public import Proofs.lattice_reduction_valuation
public import Proofs.step_pairing_bound
public import Proofs.step_function_components
public import Proofs.boolean_free_lattice_eval
public import Proofs.entropy_determinant_submodule_degree
public import Proofs.counting_function_gaussian
public import Proofs.distinguished_subset
public import Proofs.translated_set_distance
public import Proofs.scaled_metric_witness
public import Proofs.submodule_vanishing_filter
public import Proofs.entropy_step_convolution
public import Proofs.continuous_lub_selection
public import Proofs.matrix_map_lattice_preservation
public import Proofs.step_function_matrix_poly

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace bounded_height_framework.E.polynomial_conditions_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space valued_lattice
open entropy_decomposition_determinant.measure_minkowski_constructions.ramification_data_hahn_series_order_ramification (support_function_set)

def truncated_log_weighted_sum (A : adelic_structure) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ support_function_set m, Real.log ℓ * translated_relation_scaled_measure.rel_translated_distance ℓ (φ * m.factorization ℓ) U U'

theorem truncated_sum_independent_of_subring {R : ultrafilter_growth_data} (S : ramification_data_hahn_series_order_ramification R) (m : ℕ) (φ : ℝ) (U U' : S.A.M.Sub Unit) :
    S.truncated_log_weighted_sum m φ U U' = truncated_log_weighted_sum S.A m φ U U' := rfl

def full_log_weighted_sum (A : adelic_structure) (U U' : A.M.Sub Unit) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_join_defect ℓ U U'

def tree_leaf_count_rational_projection_lattice_bounds {α : Type} : boolean_formula α → ℕ
  | .atom _ => 1
  | .sup x y => tree_leaf_count_rational_projection_lattice_bounds x + tree_leaf_count_rational_projection_lattice_bounds y
  | .inf x y => tree_leaf_count_rational_projection_lattice_bounds x + tree_leaf_count_rational_projection_lattice_bounds y

def tree_sum_eval {α : Type} (g : α → ℝ) : boolean_formula α → ℝ
  | .atom a => g a
  | .sup x y => tree_sum_eval g x + tree_sum_eval g y
  | .inf x y => tree_sum_eval g x + tree_sum_eval g y

def tree_local_correction_sum (A : adelic_structure) (P : Nat.Primes) {α : Type} (f : α → A.M.Sub Unit) : boolean_formula α → ℝ
  | .atom _ => 0
  | .sup x y => tree_local_correction_sum A P f x + tree_local_correction_sum A P f y + A.prime_join_defect P (x.eval f) (y.eval f)
  | .inf x y => tree_local_correction_sum A P f x + tree_local_correction_sum A P f y + A.prime_join_defect P (x.eval f) (y.eval f)

def weighted_finsupp_sum_def : Prop := ∀ (A : adelic_structure) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ →
  0 ≤ truncated_log_weighted_sum A m φ U U' ∧ truncated_log_weighted_sum A m φ U U' ≤ Real.log m * φ * rel U U'

def euclidean_plane : Prop := ∀ (A : adelic_structure) (m : ℕ) (φ : ℝ) (U U' u_sub : A.M.Sub Unit), 0 ≤ φ →
  truncated_log_weighted_sum A m φ U u_sub ≤ truncated_log_weighted_sum A m φ U U' + truncated_log_weighted_sum A m φ U' u_sub

def lie_adjugation_intertwining : Prop := ∀ (A : adelic_structure) (d : entropy_structure A) (m : ℕ) (φ : ℝ) (U U' V : A.M.Sub Unit), 0 ≤ φ → A.sub_module_closure_inductive U → A.sub_module_closure_inductive U' →
  truncated_log_weighted_sum A m φ (U ⊔ U') V ≤ truncated_log_weighted_sum A m φ U V + truncated_log_weighted_sum A m φ U' V + full_log_weighted_sum A U U' ∧
  truncated_log_weighted_sum A m φ V (U ⊓ U') ≤ truncated_log_weighted_sum A m φ V U + truncated_log_weighted_sum A m φ V U' + full_log_weighted_sum A U U'

def defect_bound : Prop := ∀ (A : adelic_structure) (d : entropy_structure A) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ → A.sub_module_closure_inductive U → A.sub_module_closure_inductive U' →
  Real.log m * φ * rel U U' - truncated_log_weighted_sum A m φ U U' ≤ full_log_weighted_sum A U U'

def weight_decomposition_proximity : Prop := ∀ (A : adelic_structure) (d : entropy_structure A) (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ) (U U' : A.M.Sub Unit),
  (∀ f, 0 ≤ φ f) → Pairwise (fun f f' => Nat.Coprime (m f) (m f')) → A.sub_module_closure_inductive U → A.sub_module_closure_inductive U' →
  ∑ f, (Real.log (m f) * φ f * rel U U' - truncated_log_weighted_sum A (m f) (φ f) U U') ≤ full_log_weighted_sum A U U'

def full_sum_bounds_and_degree_inequality : Prop := ∀ (A : adelic_structure) (d : entropy_structure A) (U U' : A.M.Sub Unit), A.sub_module_closure_inductive U → A.sub_module_closure_inductive U' →
  0 ≤ full_log_weighted_sum A U U' ∧ full_log_weighted_sum A U U' ≤ 4 - d.deg U - d.deg U' ∧
  d.deg U + d.deg U' - 4 ≤ d.deg (U ⊔ U') ∧ d.deg U + d.deg U' - 4 ≤ d.deg (U ⊓ U')

def product_triple_family : Prop := ∀ (A : adelic_structure) (d : entropy_structure A) (α : Type) (f : α → A.M.Sub Unit) (D : ℝ) (x : boolean_formula α),
  x.holds_free_lattice_evaluation (fun a => A.sub_module_closure_inductive (f a) ∧ -D ≤ d.deg (f a)) → A.sub_module_closure_inductive (x.eval f) ∧ -d.deg (x.eval f) + 4 ≤ tree_leaf_count_rational_projection_lattice_bounds x * (D + 4)

def integral_extension_automorphism : Prop := ∀ (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P, 0 ≤ f P) → Summable (fun P : Nat.Primes => Real.log P * f P) →
  ∑' P : Nat.Primes, Real.log P * f P ≤ X → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P, P ∉ B → f P ≤ η

def finite_prime_sum_large_values_bound_rational_projection_lattice_bounds_3 : Prop := ∀ (s : Finset Nat.Primes) (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P ∈ s, 0 ≤ f P) →
  ∑ P ∈ s, Real.log P * f P ≤ X → 0 < η →
  ∃ B ⊆ s, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P ∈ s, P ∉ B → f P ≤ η

def local_term_lattice_bound : Prop := ∀ (A : adelic_structure) (d : entropy_structure A) (P : Nat.Primes) (U U' : A.M.Sub Unit), A.sub_module_closure_inductive U → A.sub_module_closure_inductive U' →
  join_meet_val_diff (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U') ≤ A.prime_join_defect P U U' ∧
  join_meet_val_diff (A.red P (U ⊓ U')) (A.red P U ⊓ A.red P U') ≤ A.prime_join_defect P U U'

def galois_root_adjoin : Prop := ∀ (A : adelic_structure) (d : entropy_structure A) (P : Nat.Primes) (α : Type) (f : α → A.M.Sub Unit)
  (V : α → (A.res P).M.Sub Unit) (x : boolean_formula α), x.holds_free_lattice_evaluation (fun a => A.sub_module_closure_inductive (f a)) →
  join_meet_val_diff (A.red P (x.eval f)) (x.eval V) ≤ tree_sum_eval (fun a => join_meet_val_diff (A.red P (f a)) (V a)) x + tree_local_correction_sum A P f x

def small_exceptional_set_existence : Prop := ∀ (A : adelic_structure) (d : entropy_structure A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : boolean_formula α),
  x.holds_free_lattice_evaluation (fun a => A.sub_module_closure_inductive (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ tree_leaf_count_rational_projection_lattice_bounds x * (4 + tree_leaf_count_rational_projection_lattice_bounds x * (D + 4)) / (η * Real.log 2) ∧
    ∀ P, P ∉ B → tree_local_correction_sum A P f x ≤ tree_leaf_count_rational_projection_lattice_bounds x * η

end bounded_height_framework.E.polynomial_conditions_structure
