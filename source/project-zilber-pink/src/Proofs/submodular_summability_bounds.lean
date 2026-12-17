import Proofs.bilinear_form_box_bounds

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.matrix_valuation_lattice_height
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

def submodular_like_inequality : Prop :=
  ∀ (A : masking_structure) (S S' : A.M.Sub Unit), A.sub_module_closure_inductive S → A.sub_module_closure_inductive S' →
    A.degree_2 S + A.degree_2 S' + A.B.exists_isometry_embedding_qbar_to_C S S' - 4 ≤ A.degree_2 (S ⊔ S') + A.degree_2 (S ⊓ S')

def summable_log_times_b : Prop :=
  ∀ (A : masking_structure) (S S' : A.M.Sub Unit), A.sub_module_closure_inductive S → A.sub_module_closure_inductive S' →
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.prime_join_defect ℓ S S'

def submodular_inequality_b : Prop :=
  ∀ (A : masking_structure) (q : Nat.Primes) (S S' : A.M.Sub Unit) (n : A.X q), A.sub_module_closure_inductive S → A.sub_module_closure_inductive S' →
    A.B.prime_eval_at_point q S n + A.B.prime_eval_at_point q S' n - A.B.prime_join_defect q S S' ≤ A.B.prime_eval_at_point q (S ⊔ S') n + A.B.prime_eval_at_point q (S ⊓ S') n

def integral_step_decomposition_matrix_valuation_lattice_height : Prop :=
  ∀ (A : masking_structure) (y : A.M.F) (R : ℕ), matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R → ∀ (a : ℤ) (L : ℕ) (χ : A.M.Sub Unit → ℝ), χ ⊥ = 0 → χ ⊤ = 0 →
    ∫ c, χ (y.step c) = (∫ c, χ ((measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.matrix_valuation_lattice_height
