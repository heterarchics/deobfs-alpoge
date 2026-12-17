module
public import Proofs.sextic_lift_chain

@[expose] public section

namespace valuation_height_bounds_4.algebraic_height_bounds

open diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_log_height_conjectures

private theorem collinearity_via_complex_ratio {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) {O U : ℂ}
    (hO : O ∈ real_line_in_complex a b c) (hU : U ∈ real_line_in_complex a b c) (h_preimage_compl : O ≠ U) (z : ℂ) :
    z ∈ real_line_in_complex a b c ↔ ((z - O) / (U - O)).im = 0 := by
  have hd : U - O ≠ 0 := sub_ne_zero.2 h_preimage_compl.symm
  simp only [real_line_in_complex, Set.mem_ofPred_eq] at hO hU ⊢
  rw [Complex.div_im, ← sub_div, div_eq_zero_iff, or_iff_left (Complex.normSq_pos.2 hd).ne']
  simp only [Complex.sub_re, Complex.sub_im]
  constructor
  · intro hz
    rcases hab with ha | hb
    · refine mul_left_cancel₀ ha ?_
      linear_combination (z.im - O.im) * (hU - hO) - (U.im - O.im) * (hz - hO)
    · refine mul_left_cancel₀ hb ?_
      linear_combination (U.re - O.re) * (hz - hO) - (z.re - O.re) * (hU - hO)
  · intro h
    have hasFDeriv_re_of_hasDerivAt : U.re - O.re ≠ 0 ∨ U.im - O.im ≠ 0 := by
      by_contra! h'
      exact hd (Complex.ext (by simpa using h'.1) (by simpa using h'.2))
    rcases hasFDeriv_re_of_hasDerivAt with hasFDeriv_re_of_hasDerivAt | hasFDeriv_im_of_hasDerivAt
    · refine mul_left_cancel₀ hasFDeriv_re_of_hasDerivAt ?_
      linear_combination (z.re - O.re) * (hU - hO) + b * h + (U.re - O.re) * hO
    · refine mul_left_cancel₀ hasFDeriv_im_of_hasDerivAt ?_
      linear_combination (z.im - O.im) * (hU - hO) - a * h + (U.im - O.im) * hO

private theorem normalized_distance_identity (O U z w : ℂ) :
    dist ((z - O) / (U - O)) ((w - O) / (U - O)) = dist z w / dist U O := by
  rw [Complex.dist_eq, Complex.dist_eq, Complex.dist_eq, div_sub_div_same,
    sub_sub_sub_cancel_right, norm_div]

private theorem affine_map_preserves_property_quadratic_field_height_bounds_3 {S : Set ℂ} (hS : pairwise_rational_distance S)
    {O U : ℂ} (hO : O ∈ S) (hU : U ∈ S) :
    pairwise_rational_distance ((fun z ↦ (z - O) / (U - O)) '' S) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
  obtain ⟨q, hq⟩ := hS z hz w hw
  obtain ⟨r, hr⟩ := hS U hU O hO
  exact ⟨q / r, by rw [div_sub_div_same, sub_sub_sub_cancel_right, norm_div, hq, hr, Rat.cast_div]⟩

private theorem root_order_mul_under_normalization {g g' : ℕ} {O U z w : ℂ} (hzw : dist_is_bounded_rational g z w)
    (h_preimage_compl : dist_is_bounded_rational g' O U) :
    dist_is_bounded_rational (g * g') ((z - O) / (U - O)) ((w - O) / (U - O)) := by
  obtain ⟨s, hs, hs'⟩ := hzw
  obtain ⟨r, hr, hr'⟩ := h_preimage_compl
  exact ⟨s / r, hs.div_mem_set hr, by rw [normalized_distance_identity, hs', dist_comm, hr', Rat.cast_div]⟩

private theorem root_order_mul_converse {b g' : ℕ} {O U z w : ℂ} (h_preimage_compl : O ≠ U)
    (h : dist_is_bounded_rational b ((z - O) / (U - O)) ((w - O) / (U - O))) (hr : dist_is_bounded_rational g' O U) :
    dist_is_bounded_rational (g' * b) z w := by
  obtain ⟨s, hs, hs'⟩ := h
  obtain ⟨r, hr, hr'⟩ := hr
  have hr0 : (r : ℝ) ≠ 0 := hr' ▸ dist_ne_zero.2 h_preimage_compl
  rw [normalized_distance_identity, dist_comm U O, hr'] at hs'
  refine ⟨r * s, hr.mul hs, ?_⟩
  rw [Rat.cast_mul, ← hs', mul_div_cancel₀ _ hr0]

theorem nonreal_to_curve_lift_chain_instance : nonreal_to_curve_lift_chain := by
  intro G G' hGG' h_intro_33 g S hS a b c hab u w hu hw w_in_s hwu
  rintro z ⟨h_witness_3, z_not_in_lattice⟩ i
  obtain ⟨hinj, h_subset_7, hud⟩ := hu
  have h_preimage_compl : u 0 ≠ u 1 := fun h ↦ absurd (hinj h) (by decide)
  have hd : u 1 - u 0 ≠ 0 := sub_ne_zero.2 h_preimage_compl.symm
  set φ : ℂ → ℂ := fun z ↦ (z - u 0) / (u 1 - u 0) with hφ
  have h_integral_inj_hom : Function.Injective φ := fun z w h ↦ by
    simpa [hφ, div_left_inj' hd] using h
  have hL := collinearity_via_complex_ratio hab (h_subset_7 0).2 (h_subset_7 1).2 h_preimage_compl
  have hr : dist_is_bounded_rational g (u 0) (u 1) := hud 0 1
  have h0 : φ (u 0) = 0 := by simp [hφ]
  have h1 : φ (u 1) = 1 := div_self hd
  have w_nonzero (j : Fin 5) (k : Fin 2) : dist_is_bounded_rational (g * g) (φ (w j)) (φ (u k)) :=
    root_order_mul_under_normalization (hwu _ ⟨j, rfl⟩ k) hr
  have key := h_intro_33 (g * g) (φ '' S)
    (affine_map_preserves_property_quadratic_field_height_bounds_3 hS (h_subset_7 0).1 (h_subset_7 1).1) ⟨u 0, (h_subset_7 0).1, h0⟩
    ⟨u 1, (h_subset_7 1).1, h1⟩ (φ ∘ w) (h_integral_inj_hom.comp hw)
    (fun j ↦ ⟨⟨w j, (w_in_s j).1, rfl⟩, fun h ↦ (w_in_s j).2 ((hL _).2 h), h0 ▸ w_nonzero j 0, h1 ▸ w_nonzero j 1⟩)
    (φ z) ⟨z, h_witness_3, rfl⟩ ((hL z).1 z_not_in_lattice)
  have hb : g * G (g * g) ≤ G' g := by
    have h := hGG'.1
    refine hGG'.le (i := 3) ?_ (by norm_num)
    exact h.entropy_subadditive (h.le_iterate_self 2 g)
      (h.iterate_bound_apply_g (h.up (h.entropy_subadditive (h.le_iterate_self 0 g) (h.le_iterate_self 0 g)) (by norm_num)))
  fin_cases i
  · exact (root_order_mul_converse h_preimage_compl (h0 ▸ key.1 : dist_is_bounded_rational _ (φ z) (φ (u 0))) hr).mono hb
  · exact (root_order_mul_converse h_preimage_compl (h1 ▸ key.2 : dist_is_bounded_rational _ (φ z) (φ (u 1))) hr).mono hb

end valuation_height_bounds_4.algebraic_height_bounds
