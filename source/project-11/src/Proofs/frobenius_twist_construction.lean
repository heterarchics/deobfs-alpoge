module

public import Proofs.empty_module_16

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
section matrix_step_filtration_foundations
variable {K : Type} [Field K] (M : finite_strict_complete_distance.{0} K)
abbrev matrix_over_unit := M.Sub Unit
abbrev weight_support_and_adic_conditions := step_function_structure_entropy_decomposition_determinant (matrix_over_unit M)
variable {M}
theorem one_point_det_nonzero_measure_minkowski_constructions (N : Finset (OnePoint K)) : Pairwise fun v w : Fin N.card =>
    one_point_to_matrix_matrix_step_filtration_foundations (N.equivFin.symm v).1 0 0 * one_point_to_matrix_matrix_step_filtration_foundations (N.equivFin.symm w).1 0 1 ≠
      one_point_to_matrix_matrix_step_filtration_foundations (N.equivFin.symm v).1 0 1 * one_point_to_matrix_matrix_step_filtration_foundations (N.equivFin.symm w).1 0 0 := by
  have key : ∀ a b : OnePoint K, a ≠ b → one_point_to_matrix_matrix_step_filtration_foundations a 0 0 * one_point_to_matrix_matrix_step_filtration_foundations b 0 1 ≠ one_point_to_matrix_matrix_step_filtration_foundations a 0 1 * one_point_to_matrix_matrix_step_filtration_foundations b 0 0 := by
    intro a b h
    cases a <;> cases b <;> simp_all [one_point_to_matrix_matrix_step_filtration_foundations, eq_comm]
  exact fun v w hvw => key _ _ fun h => hvw (N.equivFin.symm.injective (Subtype.ext h))
def construct_structured_object_probabilistic_independence_bounds (N : Finset (OnePoint K)) (z : OnePoint K → weight_support_and_adic_conditions M) (R : ℕ) : matrix_step_function_data_structure M N.card where
  g v := one_point_to_matrix_matrix_step_filtration_foundations (N.equivFin.symm v).1
  det v := by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_2]; exact one_ne_zero
  reduced_matrix_construction := one_point_det_nonzero_measure_minkowski_constructions N
  z v := step_function_truncate R (z (N.equivFin.symm v).1)
  R _ := R
  int _ := exists_bounded_of_nat R _
variable [Infinite K]
def evaluate_at_onepoint (N : Finset (OnePoint K)) (z : OnePoint K → weight_support_and_adic_conditions M) (R : ℕ) (s : OnePoint K) : weight_support_and_adic_conditions M :=
  (construct_structured_object_probabilistic_independence_bounds N z R).mk_step_function_data.support_pair (embed_pair_at_index s)
open Classical in
def construct_twisted_object (Λ : chain_threshold_structure K) (N : Finset (OnePoint K)) (z : OnePoint K → weight_support_and_adic_conditions M) (f : ℕ) : matrix_step_function_data_structure M (N.image (Λ.tensor_decomposition_full f)).card :=
  construct_structured_object_probabilistic_independence_bounds (N.image (Λ.tensor_decomposition_full f)) (fun v => Λ.Q f • z (Λ.up f v)) (f * Λ.q ^ f)
def frobenius_twist_evaluation (Λ : chain_threshold_structure K) (N : Finset (OnePoint K)) (z : OnePoint K → weight_support_and_adic_conditions M) (s : OnePoint K) (f : ℕ) : weight_support_and_adic_conditions M :=
  (Λ.Q f)⁻¹ • (construct_twisted_object Λ N z f).mk_step_function_data.support_pair (embed_pair_at_index (Λ.tensor_decomposition_full f s))
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
abbrev tensor_decomposition_full (e : ℕ) : OnePoint K → OnePoint K := (chain_threshold_structure.iterated_frobenius K p).tensor_decomposition_full e
def limit_of_frobenius_twists (N : Finset (OnePoint K)) (z : OnePoint K → weight_support_and_adic_conditions M) (s : OnePoint K) : weight_support_and_adic_conditions M :=
  haveI : Nonempty (weight_support_and_adic_conditions M) := ⟨0⟩
  limUnder atTop (frobenius_twist_evaluation (chain_threshold_structure.iterated_frobenius K p) N z s)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem onepoint_map_injective [Algebra (ZMod p) K] :
    Function.Injective (OnePoint.map (algebraMap (ZMod p) K)) :=
  Option.map_injective (algebraMap (ZMod p) K).injective
def onepoint_embedding_zmodp_to_k [Algebra (ZMod p) K] : OnePoint (ZMod p) ↪ OnePoint K := ⟨OnePoint.map (algebraMap _ _), onepoint_map_injective p⟩

end matrix_step_filtration_foundations
end entropy_decomposition_determinant.probabilistic_independence_bounds
