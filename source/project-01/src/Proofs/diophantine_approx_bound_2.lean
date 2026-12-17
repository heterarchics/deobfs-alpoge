import Proofs.witt_vector_filtration_6
import Proofs.transcendence_criterion_2

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial NumberField bounded_height_framework_2.V bounded_height_framework_2.height_bound_implications.ratio_in_submodule number_field_data bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller
open bounded_height_framework_2.V.primcodable_structure (bounded_height_number_field_conditions)

theorem diophantine_approximation_bound_witt_vector_valuation_filtration_3_3 (f_is_additive : degree_function_properties) (cancel : approximate_inverse_element) {G : ℕ → ℕ}
    (bound : primcodable_structure.matrix_word_data.specialization_height_bound_teichmuller_lift_construction G) {γ α β : Type} (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) {g B : ℕ} (hden : bounded_height_number_field_conditions g den) (hB : 1 ≤ B) {F : Type} [Field F]
    [NumberField F] {ρ J : ℝ} {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : 𝓞 F}
    (hP : solution_size_constraints den num g B ρ J c z τ M) (h_delta_bound_7 : 0 < ρ) (hρ : ρ ≤ 1 / 2) :
    1 ≤ J ∧ 1 ≤ ρ * J ∧ log_house (ring_hom_from_pq c (z ∘ Sum.inl) den) ≤ G g * ((g + 1) * J) ∧
      ∃ a : 𝓞 F, log_house a ≤ J + 2 ∧ J ≤ mean_log_abs_norm (1 + a * ring_hom_from_pq c (z ∘ Sum.inl) den) ∧
        log_house (1 + a * ring_hom_from_pq c (z ∘ Sum.inl) den) ≤ (G g * (g + 1) + 4) * J := by
  obtain ⟨hfE, sl_condition⟩ := f_is_additive F
  have hl := bounded_height_framework_2.V.number_field_p_adic_transfer.height_function_axioms_number_field_p_adic_transfer_3 F
  have h_height_bound_19 : 1 ≤ height_bound_constant_def F := hfE ▸ (sl_condition 1).1
  have height_bound_le_product : height_bound_constant_def F ≤ ρ * J := by rw [← hfE]; exact ((sl_condition 1).2.2 B hB).trans hP.lift_scale_factor
  have j_squared_eq_neg_one : 0 < J := pos_of_mul_pos_right (by linarith) h_delta_bound_7.le
  have rho_j_le_j_2 : ρ * J ≤ J / 2 := by nlinarith
  have h_second_component_8 : 1 ≤ ρ * J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_j_le_span : J ≤ (g + 1) * J := by nlinarith
  have gj_nonneg : (g : ℝ) * J ≤ (g + 1) * J := by nlinarith
  have h_obtain_mid : log_house (ring_hom_from_pq c (z ∘ Sum.inl) den) ≤ G g * ((g + 1) * J) :=
    ((bound γ α den g hden).2 F c ((g + 1) * J) (hJ1.trans h_j_le_span)
      (fun j => (hP.small j).trans (by linarith))).2 (z ∘ Sum.inl) fun l =>
        ((hP.size (.inl l)).1.trans
          (mul_le_mul_of_nonneg_right (hP.size (.inl l)).2 j_squared_eq_neg_one.le)).trans gj_nonneg
  refine ⟨hJ1, h_second_component_8, h_obtain_mid, ?_⟩
  obtain ⟨a, ha, hU⟩ := cancel F (ring_hom_from_pq c (z ∘ Sum.inl) den) (J + 1) hP.positive_det_nonzero_entry (by linarith)
  refine ⟨a, by linarith, by linarith, ?_⟩
  have h1 := (hl.2 1 (a * ring_hom_from_pq c (z ∘ Sum.inl) den)).2.1
  rw [bounded_height_framework_2.diophantine_approximation_bounds.approximation_teichmuller.birational_geometry_bundle_valuation_extension_main_theorems.valuation_coefficient_bounds_2.valuation_one_valuation_coefficient_bounds_2 bounded_height_framework_2.V.number_field_p_adic_transfer.height_function_axioms_number_field_p_adic_transfer_3,
    max_eq_right (hl.2 _ 0).2.2.2.1] at h1
  have h2 := (hl.2 a (ring_hom_from_pq c (z ∘ Sum.inl) den)).1
  have h4 : ((G g : ℝ) * (g + 1) + 4) * J = G g * ((g + 1) * J) + 4 * J := by ring
  linarith

end bounded_height_framework_2.witt_vector_valuation_filtration
