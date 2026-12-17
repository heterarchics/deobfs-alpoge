import Proofs.shifted_poly_evaluation

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development

open Height

namespace resultant_cons_evaluation

theorem resultant_cons_zero_index {F τ : Type} [Field F] (Λ : Set τ) (z : τ → F) (y : Fin 0 → τ → F) (l : τ) :
    weighted_minor_determinant Λ z (Fin.cons z y) (fun _ => l) (fun _ => l) = z l := by
  classical
  unfold weighted_minor_determinant
  erw [Matrix.det_fin_one]
  by_cases h : z l = 0 <;> simp [h]

end resultant_cons_evaluation

theorem log_height_bound_base_case_main : resultant_cons_evaluation := by
  intro F τ _ _ _ Λ z y
  unfold auxiliary_log_height_bound
  have hz : z = (fun p : (Fin (0 + 1) → τ) × (Fin (0 + 1) → τ) => weighted_minor_determinant Λ z (Fin.cons z y) p.1 p.2) ∘
      fun l => ((fun _ => l), (fun _ => l)) := by
    funext l
    exact (resultant_cons_evaluation.resultant_cons_zero_index Λ z y l).symm
  conv_lhs => rw [hz]
  exact logHeight_comp_le _ _

end bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development
