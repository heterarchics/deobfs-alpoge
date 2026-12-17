import Proofs.bilinear_form_submodular_bounds

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility

def b_map_preserves_meet : Prop :=
  ∀ (A : masking_structure) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit), A.B.map_stab ℓ (U ⊓ U') = A.B.map_stab ℓ U ⊓ A.B.map_stab ℓ U'

def summable_log_times_b : Prop :=
  ∀ (A : masking_structure) (U U' : A.M.Sub Unit), A.sub_module_closure_inductive U → A.sub_module_closure_inductive U' →
    (∀ ℓ : Nat.Primes, (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ (U ⊔ U')) (A.B.map_stab ℓ U ⊔ A.B.map_stab ℓ U') ≠ ∞) ∧
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.prime_join_defect ℓ U U'

def partial_sum_bound_local_height_subadditivity : Prop :=
  ∀ (A : masking_structure) (q : Nat.Primes) (U U' : A.M.Sub Unit) (s : Finset Nat.Primes), A.sub_module_closure_inductive U → A.sub_module_closure_inductive U' → q ∉ s →
    ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_join_defect ℓ U U' ≤ A.B.prime_excluded_weighted_sum_group_action_invariance q U U'

def local_height_upper_bound : Prop :=
  ∀ (A : masking_structure) (ℓ : Nat.Primes) (a : A.computable_with_exp_bound) (U U' : A.M.Sub Unit), a ≠ 0 →
    A.B.submodule_rel_value ℓ a U U' ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * valued_lattice.rel U U'

def ennreal_to_real_bound : Prop :=
  ∀ (A : masking_structure) (ℓ : Nat.Primes) (a : A.computable_with_exp_bound) (U U' V : A.M.Sub Unit), a ≠ 0 → A.sub_module_closure_inductive U → A.sub_module_closure_inductive U' →
    A.B.submodule_rel_value ℓ a (U ⊔ U') V ≤ A.B.submodule_rel_value ℓ a U V + A.B.submodule_rel_value ℓ a U' V + A.B.prime_join_defect ℓ U U'

def rel_subadditive_lattice_bounds : Prop :=
  ∀ (A : masking_structure) (ℓ : Nat.Primes) (a : A.computable_with_exp_bound) (U U' V : A.M.Sub Unit), a ≠ 0 → A.sub_module_closure_inductive U → A.sub_module_closure_inductive U' →
    A.B.submodule_rel_value ℓ a V (U ⊓ U') ≤ A.B.submodule_rel_value ℓ a V U + A.B.submodule_rel_value ℓ a V U' + A.B.prime_join_defect ℓ U U'

def rel_decomposition_difference_bounds : Prop :=
  ∀ (A : masking_structure) (ℓ : Nat.Primes) (a : A.computable_with_exp_bound) (U U' : A.M.Sub Unit), a ≠ 0 → A.sub_module_closure_inductive U → A.sub_module_closure_inductive U' →
    (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * valued_lattice.rel U U' ≤
      A.B.submodule_rel_value ℓ a U U' + A.B.prime_join_defect ℓ U U'

def norm_log_sum_formulas : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : Nat.Primes) (a : 𝓞 F), a ≠ 0 →
    cone_height a = ∑ ℓ ∈ measure_minkowski_constructions.ramification_data_hahn_series_order_ramification.support_function_set (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) ∧
    adjusted_log_norm q a = ∑ ℓ ∈ (measure_minkowski_constructions.ramification_data_hahn_series_order_ramification.support_function_set (Algebra.norm ℤ a).natAbs).erase q,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F)

def height_formula_implication : Prop := local_height_upper_bound → norm_log_sum_formulas → bilinear_form_nonneg_bounded_bilinear_form_box_bounds

def sum_log_pointwise_comparison : Prop := ennreal_to_real_bound → rel_subadditive_lattice_bounds → rel_decomposition_difference_bounds → norm_log_sum_formulas → partial_sum_bound_local_height_subadditivity → bilinear_form_submodular_bound

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
