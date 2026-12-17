module

public import Proofs.quadratic_field_height_bounds_4

@[expose] public section

noncomputable section

namespace valuation_height_bounds_3.quadratic_field_height_bounds

open Module valuation_height_bounds_3.collinear_cospherical_decomposition ComplexConjugate

private lemma affine_map_preserves_pairwise_rational_distance {S : Set ℂ} (hS : pairwise_rational_distance S)
    {α : ℂ} (β : ℂ) {r : ℚ} (hα : ‖α‖ = r) :
    pairwise_rational_distance ((fun z ↦ α * z + β) '' S) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
  obtain ⟨q, hq⟩ := hS z hz z' hz'
  exact ⟨r * q, by rw [add_sub_add_right_eq_sub, ← mul_sub, norm_mul, hα, hq]; push_cast; ring⟩

variable {K : Type} [Field K] [NumberField K]

private lemma galois_conj_preimage_property {σ : K ≃ₐ[ℚ] K} {τ : K →+* ℂ}
    (hτ : ∀ x, τ (σ x) = conj (τ x)) {S : Set ℂ} (hS : pairwise_rational_distance S) :
    is_square_conjugate_pair σ (τ ⁻¹' S) := by
  intro x hx y hy
  obtain ⟨q, hq⟩ := hS _ hx _ hy
  refine ⟨q, τ.injective ?_⟩
  rw [map_mul, hτ, Complex.mul_conj', map_sub, hq, map_pow, map_ratCast]
  push_cast
  rfl

private lemma bounded_collinear_count_under_affine {σ : K ≃ₐ[ℚ] K} {τ : K →+* ℂ}
    (hτ : ∀ x, τ (σ x) = conj (τ x)) (hC : hermitian_form_collinear_or_cospherical) {S : Set ℂ} {α β : ℂ} (hα : α ≠ 0)
    {B : ℕ} (h_j_bound_2 : ∀ T ⊆ S, Collinear ℝ T ∨ EuclideanGeometry.Cospherical T → T.encard ≤ B) :
    bounded_quadratic_roots σ (τ ⁻¹' ((fun z ↦ α * z + β) '' S)) B := by
  intro a b c d kernel_nonzero
  have hne' : (τ a, τ b, τ c, τ d) ≠ (0, 0, 0, 0) := by
    contrapose! kernel_nonzero
    simp only [Prod.mk.injEq, map_eq_zero_iff τ τ.injective] at kernel_nonzero ⊢
    exact kernel_nonzero
  let T := {z ∈ S | τ a * (α * z + β) * conj (α * z + β) + τ b * (α * z + β) +
    τ c * conj (α * z + β) + τ d = 0}
  have hT : T.encard ≤ B :=
    h_j_bound_2 T (Set.sep_subset _ _) (hC α β _ _ _ _ T hα hne' fun z hz ↦ hz.2)
  refine le_trans ?_ hT
  rw [← τ.injective.encard_image]
  refine (Set.encard_le_encard ?_).trans (Set.encard_image_le (fun z ↦ α * z + β) T)
  rintro _ ⟨x, ⟨⟨z, hz, hzx⟩, hx⟩, rfl⟩
  refine ⟨z, ⟨hz, ?_⟩, hzx⟩
  have h := congrArg τ hx
  simp only [map_add, map_mul, hτ, map_zero] at h
  simp only at hzx
  rw [hzx]
  exact h

theorem main_complex_implication_result : main_complex_implication := by
  intro hU hQ hI hC B N hCB cone_element_from_finset S hS hlt
  by_cases h_case_split : ∃ T ⊆ S, B < T.encard ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)
  · obtain ⟨T, hTS, hT, h_degree_cond⟩ := h_case_split
    exact cone_element_from_finset S T hS hTS hT h_degree_cond
  exfalso
  have h_j_bound_2 : ∀ T ⊆ S, Collinear ℝ T ∨ EuclideanGeometry.Cospherical T → T.encard ≤ B :=
    fun T hTS h ↦ not_lt.1 fun hB ↦ h_case_split ⟨T, hTS, hB, h⟩
  have hB : (B : ℕ∞) < S.encard := lt_of_le_of_lt (by exact_mod_cast (by omega : B ≤ B + N + 1)) hlt
  have hN : (N : ℕ∞) < S.encard := lt_of_le_of_lt (by exact_mod_cast (by omega : N ≤ B + N + 1)) hlt
  obtain ⟨U, O, hU', hO, h_formally_rational_2⟩ := Set.one_lt_encard_iff.1
    (lt_of_le_of_lt (by exact_mod_cast (by omega : 1 ≤ B + N + 1)) hlt)
  set α : ℂ := (U - O)⁻¹ with h_alpha_def
  have hα : α ≠ 0 := inv_ne_zero (sub_ne_zero.2 h_formally_rational_2)
  let w : ℂ → ℂ := fun z ↦ α * z + (-O * α)
  have alpha_mul_inv_eq : α * (U - O) = 1 := inv_mul_cancel₀ (sub_ne_zero.2 h_formally_rational_2)
  have hw : Function.Injective w := fun z z' h ↦ mul_left_cancel₀ hα (add_right_cancel h)
  obtain ⟨q, hq⟩ := hS U hU' O hO
  have hS₁ : pairwise_rational_distance (w '' S) :=
    affine_map_preserves_pairwise_rational_distance hS (-O * α) (r := q⁻¹) (by
      rw [h_alpha_def, norm_inv, hq]; push_cast; rfl)
  by_cases finrank_eq_3 : ∀ z ∈ S, (w z).im = 0
  · refine hB.not_ge (h_j_bound_2 S subset_rfl (hC α (-O * α) 0 1 (-1) 0 S hα (by simp) ?_))
    intro z hz
    rw [Complex.conj_eq_iff_im.2 (finrank_eq_3 z hz)]
    ring
  obtain ⟨z₀, hz₀, hasFDeriv_im_of_hasDerivAt⟩ := not_forall₂.1 finrank_eq_3
  have h0 : (0 : ℂ) ∈ w '' S := ⟨O, hO, by simp only [w]; ring⟩
  have h1 : (1 : ℂ) ∈ w '' S := ⟨U, hU', by simp only [w]; linear_combination alpha_mul_inv_eq⟩
  obtain ⟨k, hk, bounded_integer_matrix_span⟩ := hU _ hS₁ h0 h1 ⟨w z₀, ⟨z₀, hz₀, rfl⟩, hasFDeriv_im_of_hasDerivAt⟩
  obtain ⟨K, _, _, σ, τ, hτ, hfix, hsurj⟩ := hQ k hk
  have hrange : w '' S ⊆ Set.range τ := by
    intro u hu
    obtain ⟨a, b, rfl⟩ := bounded_integer_matrix_span u hu
    exact hsurj a b
  have h_involution : ∀ x, σ (σ x) = x := fun x ↦ τ.injective (by rw [hτ, hτ, Complex.conj_conj])
  obtain ⟨x₀, hx₀⟩ := hrange ⟨z₀, hz₀, rfl⟩
  have sigma_moves_point : ∃ x, σ x ≠ x := ⟨x₀, fun h ↦ hasFDeriv_im_of_hasDerivAt (Complex.conj_eq_iff_im.1 (by
    rw [← hx₀, ← hτ, h]))⟩
  have hcard : (τ ⁻¹' (w '' S)).encard = S.encard := by
    rw [← τ.injective.encard_image, Set.image_preimage_eq_of_subset hrange, hw.encard_image]
  refine hN.not_ge (hcard ▸ hCB K σ _ (hI K σ h_involution hfix sigma_moves_point) (galois_conj_preimage_property hτ hS₁)
    (bounded_collinear_count_under_affine hτ hC hα h_j_bound_2))

end valuation_height_bounds_3.quadratic_field_height_bounds
