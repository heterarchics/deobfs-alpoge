module
public import Proofs.empty_module_17

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
section matrix_step_filtration_foundations
variable {K : Type} [Field K] (M : finite_strict_complete_distance.{0} K)
abbrev lattice_relation_data := M.Sub Unit
abbrev filtration_structure_filtration_weight_decomposition := step_function_structure_entropy_decomposition_determinant (lattice_relation_data M)
variable {M}
theorem one_point_cross_ratio_nonzero (N : Finset (OnePoint K)) : Pairwise fun v w : Fin N.card =>
    one_point_matrix_matrix_step_filtration_foundations (N.equivFin.symm v).1 0 0 * one_point_matrix_matrix_step_filtration_foundations (N.equivFin.symm w).1 0 1 ≠
      one_point_matrix_matrix_step_filtration_foundations (N.equivFin.symm v).1 0 1 * one_point_matrix_matrix_step_filtration_foundations (N.equivFin.symm w).1 0 0 := by
  intro v w hvw
  have kernel_nonzero : (N.equivFin.symm v).1 ≠ (N.equivFin.symm w).1 := fun h => hvw (by simpa using h)
  generalize (N.equivFin.symm v).1 = s, (N.equivFin.symm w).1 = t at kernel_nonzero ⊢
  induction s <;> induction t <;> simp_all [one_point_matrix_matrix_step_filtration_foundations, eq_comm]
def construct_structured_object_probabilistic_independence_bounds (N : Finset (OnePoint K)) (z : OnePoint K → filtration_structure_filtration_weight_decomposition M) (R : ℕ) : matrix_step_function_data_structure M N.card where
  g v := one_point_matrix_matrix_step_filtration_foundations (N.equivFin.symm v).1
  det v := by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero
  reduced_matrix_construction := one_point_cross_ratio_nonzero N
  z v := trunc_id_of_bounded R (z (N.equivFin.symm v).1)
  R _ := R
  int _ := trunc_satisfies_bound R _
variable [Infinite K]
def evaluate_at_onepoint (N : Finset (OnePoint K)) (z : OnePoint K → filtration_structure_filtration_weight_decomposition M) (R : ℕ) (s : OnePoint K) : filtration_structure_filtration_weight_decomposition M :=
  (construct_structured_object_probabilistic_independence_bounds N z R).prime_power_vanishing.box_sum_over_finite_set (scaled_y0 s)
open Classical in
def construct_twisted_object (Λ : chain_threshold_structure K) (N : Finset (OnePoint K)) (z : OnePoint K → filtration_structure_filtration_weight_decomposition M) (f : ℕ) : matrix_step_function_data_structure M (N.image (Λ.factorization_exponent_stability_result f)).card :=
  construct_structured_object_probabilistic_independence_bounds (N.image (Λ.factorization_exponent_stability_result f)) (fun v => Λ.Q f • z (Λ.up f v)) (f * Λ.q ^ f)
def frobenius_twist_evaluation (Λ : chain_threshold_structure K) (N : Finset (OnePoint K)) (z : OnePoint K → filtration_structure_filtration_weight_decomposition M) (s : OnePoint K) (f : ℕ) : filtration_structure_filtration_weight_decomposition M :=
  (Λ.Q f)⁻¹ • (construct_twisted_object Λ N z f).prime_power_vanishing.box_sum_over_finite_set (scaled_y0 (Λ.factorization_exponent_stability_result f s))
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
abbrev factorization_exponent_stability_result (e : ℕ) : OnePoint K → OnePoint K := (chain_threshold_structure.main_conclusion_under_induction K p).factorization_exponent_stability_result e
def limit_of_frobenius_twists (N : Finset (OnePoint K)) (z : OnePoint K → filtration_structure_filtration_weight_decomposition M) (s : OnePoint K) : filtration_structure_filtration_weight_decomposition M :=
  haveI : Nonempty (filtration_structure_filtration_weight_decomposition M) := ⟨0⟩
  limUnder atTop (frobenius_twist_evaluation (chain_threshold_structure.main_conclusion_under_induction K p) N z s)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem one_point_map_injective [Algebra (ZMod p) K] :
    Function.Injective (OnePoint.map (algebraMap (ZMod p) K)) := fun a b h => by
  induction a <;> induction b <;> simp_all [(algebraMap (ZMod p) K).injective.eq_iff]
def proportional_entries_from [Algebra (ZMod p) K] : OnePoint (ZMod p) ↪ OnePoint K := ⟨OnePoint.map (algebraMap _ _), one_point_map_injective p⟩

end matrix_step_filtration_foundations
end entropy_decomposition_determinant.probabilistic_independence_bounds
