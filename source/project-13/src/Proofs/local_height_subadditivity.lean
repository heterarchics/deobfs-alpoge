import Proofs.bilinear_form_bounds

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility

def b_multiplicative_on_meet : Prop :=
  ∀ (A : masking_structure) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit), A.B.map_stab ℓ (U ⊓ U') =
      A.B.map_stab ℓ U ⊓ A.B.map_stab ℓ U'

def summable_log_times_b : Prop :=
  ∀ (A : masking_structure) (U U' : A.M.Sub Unit), A.sub_module_closure_inductive U → A.sub_module_closure_inductive U' →
    (∀ ℓ : Nat.Primes, (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ (U ⊔ U')) (A.B.map_stab ℓ U ⊔ A.B.map_stab ℓ U') ≠ ∞) ∧
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.sup_relation_real ℓ U U'

def log_sum_bound_by_q_term : Prop :=
  ∀ (A : masking_structure) (q : Nat.Primes) (U U' : A.M.Sub Unit) (s : Finset Nat.Primes), A.sub_module_closure_inductive U →
      A.sub_module_closure_inductive U' → q ∉ s →
    ∑ ℓ ∈ s, Real.log ℓ * A.B.sup_relation_real ℓ U U' ≤ A.B.prime_excluded_weighted_sum_group_action_invariance q U U'

def rel_additive_decomposition : Prop :=
  ∀ (A : masking_structure) (ℓ : Nat.Primes) (a : A.computable_with_exp_bound) (U U' : A.M.Sub Unit), a ≠ 0 →
    A.B.submodule_rel_value ℓ a U U' ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F *
        valued_lattice.rel U U'

def ennreal_to_real_bound : Prop :=
  ∀ (A : masking_structure) (ℓ : Nat.Primes) (a : A.computable_with_exp_bound) (U U' V : A.M.Sub Unit), a ≠ 0 → A.sub_module_closure_inductive U → A.sub_module_closure_inductive U' →
    A.B.submodule_rel_value ℓ a (U ⊔ U') V ≤ A.B.submodule_rel_value ℓ a U V + A.B.submodule_rel_value ℓ a U' V + A.B.sup_relation_real ℓ U U'

def rel_subadditive_lattice_bounds : Prop :=
  ∀ (A : masking_structure) (ℓ : Nat.Primes) (a : A.computable_with_exp_bound) (U U' V : A.M.Sub Unit), a ≠ 0 → A.sub_module_closure_inductive U → A.sub_module_closure_inductive U' →
    A.B.submodule_rel_value ℓ a V (U ⊓ U') ≤ A.B.submodule_rel_value ℓ a V U + A.B.submodule_rel_value ℓ a V U' + A.B.sup_relation_real ℓ U U'

def rel_decomposition_difference_bounds : Prop :=
  ∀ (A : masking_structure) (ℓ : Nat.Primes) (a : A.computable_with_exp_bound) (U U' : A.M.Sub Unit), a ≠ 0 → A.sub_module_closure_inductive U → A.sub_module_closure_inductive U' →
    (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * valued_lattice.rel U U' ≤
      A.B.submodule_rel_value ℓ a U U' + A.B.sup_relation_real ℓ U U'

def norm_log_sum_formulas : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : Nat.Primes) (a : 𝓞 F), a ≠ 0 →
    normalized_norm a = ∑ ℓ ∈ measure_minkowski_constructions.mirror_pair_structure.support_function_set (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) ∧
    adjusted_log_norm q a = ∑ ℓ ∈ (measure_minkowski_constructions.mirror_pair_structure.support_function_set (Algebra.norm ℤ a).natAbs).erase q,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F)

def height_formula_implication : Prop := rel_additive_decomposition → norm_log_sum_formulas → bilinear_form_nonneg_bounded_bilinear_form_box_bounds

def sum_log_pointwise_comparison : Prop := ennreal_to_real_bound → rel_subadditive_lattice_bounds → rel_decomposition_difference_bounds → norm_log_sum_formulas → log_sum_bound_by_q_term →
    bilinear_form_submodular_bound

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance

end

end

namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
open bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility

theorem bilinear_form_nonneg_bounded_local_height_subadditivity (assemble : height_formula_implication) (le : rel_additive_decomposition) (wronskian_to_basis_cond : norm_log_sum_formulas) :
    bilinear_form_nonneg_bounded_bilinear_form_box_bounds :=
  assemble le wronskian_to_basis_cond

theorem derive_from_components (assemble : sum_log_pointwise_comparison) (type_alias_identity : b_multiplicative_on_meet) (summable : summable_log_times_b)
    (h_intro_var_15 : summable_log_times_b → log_sum_bound_by_q_term) (sup : summable_log_times_b → ennreal_to_real_bound)
    (inf : b_multiplicative_on_meet → summable_log_times_b → rel_subadditive_lattice_bounds) (lower : summable_log_times_b → rel_decomposition_difference_bounds)
    (wronskian_to_basis_cond : norm_log_sum_formulas) :
    bilinear_form_submodular_bound :=
  assemble (sup summable) (inf type_alias_identity summable) (lower summable) wronskian_to_basis_cond (h_intro_var_15 summable)

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
open entropy_decomposition_determinant bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

theorem type_alias_identity : b_multiplicative_on_meet := by
  intro A ℓ U U'
  have h := A.B.index_map_matrix ℓ (1 : Matrix Unit Unit ℤ) U U'
  have hc : matrix_map_int_to_ring A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_one] using h

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility

namespace sum_log_pointwise_comparison

theorem sum_log_leq_pointwise (s : Finset Nat.Primes) {f g : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ g ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * g ℓ :=
  Finset.sum_le_sum fun ℓ _ =>
    mul_le_mul_of_nonneg_left (h ℓ) (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))

end sum_log_pointwise_comparison

open sum_log_pointwise_comparison in
theorem main_implication_proved : sum_log_pointwise_comparison := by
  intro sup inf lower wronskian_to_basis_cond h_intro_var_15 A q a U U' V ha hU hU'
  classical
  set s := (measure_minkowski_constructions.mirror_pair_structure.support_function_set (Algebra.norm ℤ a).natAbs).erase q with hs
  have hq : q ∉ s := Finset.notMem_erase q _
  have hidx := h_intro_var_15 A q U U' s hU hU' hq
  have hlen : ∀ W W', A.B.prime_sum_log_relation q a W W' = ∑ ℓ ∈ s, Real.log ℓ * A.B.submodule_rel_value ℓ a W W' :=
      fun W W' => by
    simp only [witt_vector_structure_algebraic_number_theory_minkowski.prime_sum_log_relation, hs]
  refine ⟨?_, ?_, ?_⟩
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.submodule_rel_value ℓ a (U ⊔ U') V ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.submodule_rel_value ℓ a U V + ∑ ℓ ∈ s, Real.log ℓ * A.B.submodule_rel_value ℓ a U' V +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.sup_relation_real ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact sum_log_leq_pointwise s fun ℓ => sup A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.submodule_rel_value ℓ a V (U ⊓ U') ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.submodule_rel_value ℓ a V U + ∑ ℓ ∈ s, Real.log ℓ * A.B.submodule_rel_value ℓ a V U' +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.sup_relation_real ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact sum_log_leq_pointwise s fun ℓ => inf A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have h_key := (wronskian_to_basis_cond A.F q a ha).2
    have key : adjusted_log_norm q a * valued_lattice.rel U U' ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.submodule_rel_value ℓ a U U' + ∑ ℓ ∈ s, Real.log ℓ * A.B.sup_relation_real ℓ U U' := by
      rw [h_key, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ℓ _ => ?_
      rw [mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (lower A ℓ a U U' ha hU hU')
        (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
    rw [hlen]
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance

end

end
