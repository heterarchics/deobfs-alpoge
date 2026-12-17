import Proofs.hilbert_nullstellensatz_core
import Proofs.graded_ideal_witt_constructions
import Proofs.witt_vector_evaluation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {K : Type} [Field K]

theorem finrank_bound_via_valuation {b : Submodule K (filtration_dual p dep K N)} {F : computable_with_exp_bound K dep} {z : tree_lift_data p ι K} {θ : ℝ}
    (hF : ev K dep z F ≠ 0) (hb : ∀ Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K 1 θ, F * Q ∈ coannihilator_map_to_series p dep K N b) :
    (Module.finrank K (weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K 1 θ) : ℝ) ≤
        relative_rank_complement (dual_annihilator_of_submodule p dep K N (comap_submodule_graded_ideal_witt_constructions dep K z (indicator_function_graded_ideal_witt_constructions Finset.univ) θ)) b := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  have hinj : Function.Injective (LinearMap.mulLeft K F) := fun a b h => mul_left_cancel₀ hF0 h
  have h1 : indicator_function_graded_ideal_witt_constructions (Finset.univ : Finset ι) = 1 := by
    funext l
    simp [indicator_function_graded_ideal_witt_constructions]
  have := coannihilator_disjoint_dim_bound (a := dual_annihilator_of_submodule p dep K N (comap_submodule_graded_ideal_witt_constructions dep K z (indicator_function_graded_ideal_witt_constructions Finset.univ) θ)) (b := b)
    (M := (weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K 1 θ).map (LinearMap.mulLeft K F))
        (by rintro _ ⟨Q, hQ, rfl⟩; exact hb Q hQ) (by
      rw [coannihilator_galois_upper, h1, Submodule.disjoint_def]
      rintro _ ⟨Q, hQ, rfl⟩ ⟨h2, -⟩
      have h3 : sqrt_eight_lambda_eta dep K z Q ∈ weight_gt_submodule p dep K 1 θ := eval_divisibility_cancellation hF h2
      have h4 := shift_preserves_weighted_ideal_membership (fun _ => zero_le_one) z hQ
      have h5 : sqrt_eight_lambda_eta dep K z Q = 0 := by
        by_contra reduction_coordinate_height_dichotomy
        obtain ⟨a, ha⟩ := support_nonempty.2 reduction_coordinate_height_dichotomy
        exact lt_asymm (mem_open_superlevel_iff.1 h3 a ha) (mem_open_sublevel_iff.1 h4 a ha)
      have h7 := teichmuller_add_composition (-z) z Q
      rw [h5, map_zero, neg_add_cancel, teichmuller_zero_is_identity_graded_ideal_witt_constructions] at h7
      simp [show Q = 0 from h7])
  rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq] at this
  rw [relative_rank_complement, le_sub_iff_add_le]
  exact_mod_cast this
end

end bounded_height_framework.hilbert_nullstellensatz_core
