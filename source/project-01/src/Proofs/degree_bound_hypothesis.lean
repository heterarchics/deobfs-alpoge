import Proofs.langlands_chamber_conditions

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField Module bounded_height_framework_2.field_jacobian_criterion_main
open diophantine_approximation_height_bounds (ht)

theorem degree_bound_from_hypothesis_instance : degree_bound_from_hypothesis := by
  intro multi_index_state_construction F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_extra_37, -, -, -, -, hK, -, -, ht₀⟩ := hP
  have h_degree_cond : ∀ κ, κ.monomial_kind_bounded d.W → ∀ τ, ch.shape (ch.cls κ τ) = κ :=
    fun κ hκ τ => (hC.2.1 κ hκ τ).1
  have hsum := multi_index_state_construction F (Fin s ⊕ Fin r) φ d.K d.D d.W d.x d.J d.u d.infinite_place_coefficient_data d.κ₁ S ch.shape
    (d.classify_infinite_place ch) (d.classify_finite_place ch) ch.l₁ e d.t h_extra_37.ne_zero hK
    (fun w => h_degree_cond _ (hK.2.1 w).1 _) (fun w => h_degree_cond _ (hK.2.2.1 w).1 _)
  have left_kernel_of_one_minus_eps : d.J ≤ (d.t : ℝ) * ht (d.x ch.l₁) := by
    rw [ht₀]; exact hC.2.2.2
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  calc finrank ℚ F * d.J ≤ finrank ℚ F * ((d.t : ℝ) * ht (d.x ch.l₁)) :=
        mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps hd
    _ = finrank ℚ F * d.t * ht (d.x ch.l₁) := by ring
    _ ≤ _ := hsum

end bounded_height_framework_2.witt_vector_valuation_filtration
