module
public import Proofs.bivariate_poly_degree_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations
open Polynomial

namespace shift_by_point_2

theorem eval2_eval_eval_eq (G : ℚ[X][X]) (s t : ℚ) :
    G.eval₂ (eval₂RingHom (algebraMap ℚ ℚ) s) t = G.evalEval s t := by
  rw [show G.evalEval s t = evalRingHom s (G.eval₂ (RingHom.id _) (C t)) from rfl, hom_eval₂, coe_evalRingHom,
    eval_C]
  congr 1

theorem nonzero_from {G : ℚ[X][X]} (hG : bivariate_poly_irreducible_over_complex G) : G ≠ 0 := by
  rintro rfl
  exact hG.ne_zero (Polynomial.map_zero _)

def shift_by_point (a b : ℤ) (p : ℤ × ℤ) : Fin 2 → ℤ := ![p.1 - a, p.2 - b]

theorem shift_by_point_is_injective (a b : ℤ) : Function.Injective (shift_by_point a b) := by
  intro p q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [shift_by_point, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext (by omega) (by omega)

end shift_by_point_2

open shift_by_point_2 in
theorem main_implication_chain_result_bivariate_poly_degree_shift : shift_by_point_2 := by
  intro V bound shift_eval_identity_conclusion shift_preserves_degree_bound_bivariate_poly_degree_shift_2 h_shift_equiv shift_preserves_g_property_holds aeval_eval2_corollary total_degree_bound_holds ker_eval_power_saturation h_val_subring r g place_log_norm_eq
    hg G a b N hG total_coeff_degree ⟨e, he, gen_bound⟩ hN
  have hrhs : (0 : ℝ) ≤ V g * N ^ (1 / (g + 1) : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith) _)
  by_cases hfin : (shifted_box_integer_zeros_of_bivariate_poly G a b N).Finite
  swap
  · rw [Set.Infinite.ncard hfin]
    simpa using hrhs
  set G₁ := shift G (a : ℚ) (b : ℚ) with hG₁
  have h_irreducible : bivariate_poly_irreducible_over_complex G₁ := h_shift_equiv G a b hG
  have transcendental_growth : bivariate_poly_has_degree_g_point_on_field G₁ e := shift_preserves_g_property_holds G a b e gen_bound
  have h_shift_degree_bound : bivariate_poly_degree_bound_bivariate_poly_degree_shift G₁ r := shift_preserves_degree_bound_bivariate_poly_degree_shift_2 G a b r total_coeff_degree
  have h_gauge_action_image := hfin.image (shift_by_point a b)
  have hcard : (shifted_box_integer_zeros_of_bivariate_poly G a b N).ncard = h_gauge_action_image.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ h_gauge_action_image, Set.ncard_image_of_injective _ (shift_by_point_is_injective a b)]
  rw [hcard]
  refine bound g 2 hg N hN {half_module_hom G₁} h_gauge_action_image.toFinset ?_ ?_ ?_
  · intro F hF
    rw [Set.mem_singleton_iff.mp hF]
    exact (total_degree_bound_holds G₁ r h_shift_degree_bound).trans place_log_norm_eq
  · exact ker_eval_power_saturation G₁ (nonzero_from h_irreducible)
  · intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    obtain ⟨p, ⟨hpa, h_product_nonneg, hpb, h_bound_2, hp0⟩, rfl⟩ := hx
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · show |((p.1 - a : ℤ) : ℝ)| ≤ N
        have : (0 : ℝ) ≤ ((p.1 - a : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hpa
        rw [abs_of_nonneg this]
        exact h_product_nonneg
      · show |((p.2 - b : ℤ) : ℝ)| ≤ N
        have : (0 : ℝ) ≤ ((p.2 - b : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hpb
        rw [abs_of_nonneg this]
        exact h_bound_2
    · intro F hF
      rw [Set.mem_singleton_iff.mp hF]
      have existence_special_eigenvector : (fun i => ((shift_by_point a b p i : ℤ) : ℚ)) = ![((p.1 - a : ℤ) : ℚ), ((p.2 - b : ℤ) : ℚ)] := by
        funext i
        fin_cases i <;> rfl
      rw [existence_special_eigenvector, aeval_eval2_corollary ℚ G₁, eval2_eval_eval_eq, hG₁, shift_eval_identity_conclusion]
      push_cast
      simpa using hp0
    · rintro ⟨q, ⟨i, hi⟩, -, hq⟩
      have zero_character_bounded_denominator : MvPolynomial.aeval q (half_module_hom G₁) = 0 := hq _ (Set.mem_singleton _)
      have hqv : q = ![q 0, q 1] := by
        funext j
        fin_cases j <;> rfl
      rw [hqv, aeval_eval2_corollary ℚ[X] G₁] at zero_character_bounded_denominator
      obtain ⟨h0, h1⟩ := h_val_subring G₁ e (q 0) (q 1) h_irreducible transcendental_growth he zero_character_bounded_denominator
      fin_cases i
      · exact absurd h0 (Nat.pos_iff_ne_zero.mp hi)
      · exact absurd h1 (Nat.pos_iff_ne_zero.mp hi)

end bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations
