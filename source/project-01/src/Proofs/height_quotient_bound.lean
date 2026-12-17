import Proofs.witt_vector_filtration_6

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.height_bound_implications.ratio_in_submodule number_field_data
open bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller
open bounded_height_framework_2.V.number_field_p_adic_transfer (specialize cone_lift_structure independent_pair_structure coordinate_dependence)
open bounded_height_framework_2.V.primcodable_structure (bounded_height_number_field_conditions height_bound_from_witness)
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

private theorem eval_mv_poly_eq_aeval {γ ι F : Type} [Field F] (c : γ → F) (t : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    ring_hom_from_pq c t P = aeval (Sum.elim c t) P := by
  simp [ring_hom_from_pq, aeval_def, algebraMap_int_eq]

private theorem height_quotient_bound_witt_vector_valuation_filtration_3 {γ ι : Type} [Fintype γ] [Fintype ι] {G : ℕ → ℕ} (quot : height_bound_from_witness G) {g : ℕ}
    (hγ : card γ ≤ g) (hι : card ι ≤ g) (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F)
    (left_kernel_of_one_minus_eps : 1 ≤ J) (hc : ∀ a, ht (c a) ≤ J) (hct : ∀ l, ht (t l) ≤ g * J) {P D : MvPolynomial (γ ⊕ ι) ℤ}
    (hP : bounded_height_number_field_conditions g P) (h_param_power_bound : bounded_height_number_field_conditions g D) (hD : ring_hom_from_pq c t D ≠ 0) :
    ht (ring_hom_from_pq c t P / ring_hom_from_pq c t D) ≤ (G g * (g * g + g + 1) : ℕ) * J := by
  have hq : bounded_height_framework_2.V.primcodable_structure.bounded_rational_expression g (Sum.elim c t) (ring_hom_from_pq c t P / ring_hom_from_pq c t D) := by
    refine ⟨P, D, hP, h_param_power_bound, ?_, ?_⟩
    · rwa [← eval_mv_poly_eq_aeval]
    · rw [← eval_mv_poly_eq_aeval, ← eval_mv_poly_eq_aeval, mul_div_cancel₀ _ hD]
  have h := quot g F (γ ⊕ ι) (Sum.elim c t) _ hq
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J := zero_le_one.trans left_kernel_of_one_minus_eps
  have hsum : ∑ l, ht (Sum.elim c t l) ≤ (g : ℝ) * J + g * (g * J) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ a, ht (c a) ≤ (g : ℝ) * J := by
      calc ∑ a, ht (c a) ≤ ∑ _a : γ, J := Finset.sum_le_sum fun a _ => hc a
        _ = (card γ : ℝ) * J := by simp
        _ ≤ (g : ℝ) * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) j_squared_eq_neg_one
    have h2 : ∑ l, ht (t l) ≤ (g : ℝ) * (g * J) := by
      calc ∑ l, ht (t l) ≤ ∑ _l : ι, (g : ℝ) * J := Finset.sum_le_sum fun l _ => hct l
        _ = (card ι : ℝ) * (g * J) := by simp
        _ ≤ (g : ℝ) * (g * J) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hι) (mul_nonneg (Nat.cast_nonneg _) j_squared_eq_neg_one)
    linarith
  have hG : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  calc ht (ring_hom_from_pq c t P / ring_hom_from_pq c t D) ≤ G g * (1 + ∑ l, ht (Sum.elim c t l)) := h
    _ ≤ G g * (((g : ℝ) * g + g + 1) * J) := by
      refine mul_le_mul_of_nonneg_left ?_ hG
      nlinarith
    _ = (G g * (g * g + g + 1) : ℕ) * J := by push_cast; ring
theorem height_bound_for_system_witt_vector_valuation_filtration_3_2 {γ ι ζ φ μ κ : Type} [Fintype γ] [Fintype ι] (𝒜 : multivariate_polynomial_data_witt_vector_valuation_filtration_3 γ ι ζ φ μ κ) {G : ℕ → ℕ}
    (quot : height_bound_from_witness G) {g : ℕ} (hsize : 𝒜.size_bound_class g) (hγ : card γ ≤ g) (hι : card ι ≤ g) (F : Type) [Field F]
    [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F) (left_kernel_of_one_minus_eps : 1 ≤ J) (hc : ∀ a, ht (c a) ≤ J)
    (hct : ∀ l, ht (t l) ≤ g * J) (hD : ring_hom_from_pq c t 𝒜.D ≠ 0) :
    (∀ j f i, ht (ring_hom_from_pq c t (𝒜.z j f i) / ring_hom_from_pq c t 𝒜.D) ≤ (G g * (g * g + g + 1) : ℕ) * J) ∧
      ∀ j f, ht (ring_hom_from_pq c t (𝒜.β j f) / ring_hom_from_pq c t 𝒜.D) ≤ (G g * (g * g + g + 1) : ℕ) * J := by
  obtain ⟨h_param_power_bound, hz, hβ, -⟩ := hsize
  exact ⟨fun j f i => height_quotient_bound_witt_vector_valuation_filtration_3 quot hγ hι F J c t left_kernel_of_one_minus_eps hc hct (hz j f i) h_param_power_bound hD,
    fun j f => height_quotient_bound_witt_vector_valuation_filtration_3 quot hγ hι F J c t left_kernel_of_one_minus_eps hc hct (hβ j f) h_param_power_bound hD⟩

end bounded_height_framework_2.witt_vector_valuation_filtration
