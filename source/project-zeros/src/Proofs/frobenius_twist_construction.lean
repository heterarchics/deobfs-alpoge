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
theorem one_point_cross_ratio_nonzero (N : Finset (OnePoint K)) : Pairwise fun v w : Fin N.card =>
    matrix_from_fin3 (N.equivFin.symm v).1 0 0 * matrix_from_fin3 (N.equivFin.symm w).1 0 1 ≠
      matrix_from_fin3 (N.equivFin.symm v).1 0 1 * matrix_from_fin3 (N.equivFin.symm w).1 0 0 := by
  intro v w hvw
  have kernel_nonzero_2 : (N.equivFin.symm v).1 ≠ (N.equivFin.symm w).1 := fun h => hvw (by simpa using h)
  generalize (N.equivFin.symm v).1 = s, (N.equivFin.symm w).1 = t at kernel_nonzero_2 ⊢
  induction s <;> induction t <;> simp_all [matrix_from_fin3, eq_comm]
def construct_structured_object_probabilistic_independence_bounds (N : Finset (OnePoint K)) (z : OnePoint K → weight_support_and_adic_conditions M) (R : ℕ) : matrix_step_function_data_structure M N.card where
  g v := matrix_from_fin3 (N.equivFin.symm v).1
  det v := by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero
  reduced_matrix_construction := one_point_cross_ratio_nonzero N
  z v := trunc_id_of_bounded R (z (N.equivFin.symm v).1)
  R _ := R
  int _ := trunc_satisfies_bound R _
variable [Infinite K]
def evaluate_at_onepoint (N : Finset (OnePoint K)) (z : OnePoint K → weight_support_and_adic_conditions M) (R : ℕ) (s : OnePoint K) : weight_support_and_adic_conditions M :=
  (construct_structured_object_probabilistic_independence_bounds N z R).mk_step_function_data.support_pair (def_height_bounds_and_constructions_3 s)
open Classical in
def construct_twisted_object (Λ : chain_threshold_structure K) (N : Finset (OnePoint K)) (z : OnePoint K → weight_support_and_adic_conditions M) (f : ℕ) : matrix_step_function_data_structure M (N.image (Λ.tensor_decomposition_full f)).card :=
  construct_structured_object_probabilistic_independence_bounds (N.image (Λ.tensor_decomposition_full f)) (fun v => Λ.Q f • z (Λ.up f v)) (f * Λ.q ^ f)
def frobenius_twist_evaluation (Λ : chain_threshold_structure K) (N : Finset (OnePoint K)) (z : OnePoint K → weight_support_and_adic_conditions M) (s : OnePoint K) (f : ℕ) : weight_support_and_adic_conditions M :=
  (Λ.Q f)⁻¹ • (construct_twisted_object Λ N z f).mk_step_function_data.support_pair (def_height_bounds_and_constructions_3 (Λ.tensor_decomposition_full f s))
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
abbrev tensor_decomposition_full (e : ℕ) : OnePoint K → OnePoint K := (chain_threshold_structure.up_one_order_equiv K p).tensor_decomposition_full e
def limit_of_frobenius_twists (N : Finset (OnePoint K)) (z : OnePoint K → weight_support_and_adic_conditions M) (s : OnePoint K) : weight_support_and_adic_conditions M :=
  haveI : Nonempty (weight_support_and_adic_conditions M) := ⟨0⟩
  limUnder atTop (frobenius_twist_evaluation (chain_threshold_structure.up_one_order_equiv K p) N z s)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem one_point_map_injective [Algebra (ZMod p) K] :
    Function.Injective (OnePoint.map (algebraMap (ZMod p) K)) := fun a b h => by
  induction a <;> induction b <;> simp_all [(algebraMap (ZMod p) K).injective.eq_iff]
def onepoint_embedding_zmodp_to_k [Algebra (ZMod p) K] : OnePoint (ZMod p) ↪ OnePoint K := ⟨OnePoint.map (algebraMap _ _), one_point_map_injective p⟩

end matrix_step_filtration_foundations
end entropy_decomposition_determinant.probabilistic_independence_bounds
