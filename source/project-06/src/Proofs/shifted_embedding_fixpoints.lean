import Proofs.weighted_submodule_membership
import Proofs.bivariate_swap_homogeneity

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition.polynomial_data_structure
open MvPolynomial bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition

namespace shifted_embedding_fixpoints

theorem rename_commutes_with_aeval_shifted_embedding_fixpoints {σ τ ι K : Type} [Field K] (f : σ → τ) (g : ι → MvPolynomial σ K)
    (h : MvPolynomial ι K) : rename f (aeval g h) = aeval (fun i => rename f (g i)) h := by
  induction h using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, algebraMap_eq, rename_C, algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, aeval_X]

theorem shifted_embedding_fixes_index_zero (r : ℕ) : sum_elim_shifted_fin_embedding r height_bound_framework.move_type.index_zero_index_type_constructors_3 = move_type.index_zero_index_type_constructors_3 := rfl

theorem shifted_embedding_fixes_index_one (r : ℕ) : sum_elim_shifted_fin_embedding r height_bound_framework.move_type.index_one_index_type_constructors_3 = move_type.index_one_index_type_constructors_3 := rfl

theorem shifted_embedding_fixes_var_seven (r : ℕ) : sum_elim_shifted_fin_embedding r height_bound_framework.move_type.eta_index = move_type.eta_index := rfl

theorem shifted_embedding_fixes_var_eight (r : ℕ) : sum_elim_shifted_fin_embedding r height_bound_framework.move_type.theta_index = move_type.theta_index := rfl

end shifted_embedding_fixpoints

open shifted_embedding_fixpoints in
theorem homogeneous_bivariate_polynomial_decomposition : shifted_embedding_fixpoints := by
  intro K _ r h δ G c h0 hh hc
  obtain ⟨Q₁, Q₂, Q₃, h₁, h₂, h₃, hQ⟩ :=
    bounded_height_framework.height_bound_framework.polynomial_data_structure.main_result_weighted_homogeneous_ideal_bound_3 K 1 r (fun _ => h) (fun _ => δ) G c 0 h0 hh hc
  refine ⟨rename (fun y => sum_elim_shifted_fin_embedding r y.1) Q₁, rename (fun y => sum_elim_shifted_fin_embedding r y.1) Q₂,
    rename (fun y => sum_elim_shifted_fin_embedding r y.1) Q₃, (totalDegree_rename_le _ _).trans h₁,
    (totalDegree_rename_le _ _).trans h₂, (totalDegree_rename_le _ _).trans h₃, ?_⟩
  have hR := congrArg (rename (fun y : height_bound_framework.move_type r × Fin 1 => sum_elim_shifted_fin_embedding r y.1)) hQ
  simp only [bounded_height_framework.height_bound_framework.polynomial_data_structure.evaluate_two_var_poly, bounded_height_framework.height_bound_framework.polynomial_data_structure.quadratic_relation_polynomial_weighted_homogeneous_ideal_bound, map_add, map_mul, map_sub, map_pow,
    rename_X, rename_C, rename_commutes_with_aeval_shifted_embedding_fixpoints, shifted_embedding_fixes_index_zero, shifted_embedding_fixes_index_one, shifted_embedding_fixes_var_seven,
    shifted_embedding_fixes_var_eight] at hR
  have boolean_component_weight : (fun i => rename (fun y : height_bound_framework.move_type r × Fin 1 => sum_elim_shifted_fin_embedding r y.1)
      (![X (height_bound_framework.move_type.index_zero_index_type_constructors_3, 0), X (height_bound_framework.move_type.index_one_index_type_constructors_3, 0)] i)) =
      ![(X move_type.index_zero_index_type_constructors_3 : MvPolynomial (move_type r) K), X move_type.index_one_index_type_constructors_3] := by
    funext i
    fin_cases i <;> simp [shifted_embedding_fixes_index_zero, shifted_embedding_fixes_index_one]
  rw [boolean_component_weight] at hR
  exact hR

end bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition.polynomial_data_structure
