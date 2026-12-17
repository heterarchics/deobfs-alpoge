import Proofs.diophantine_height_resolution

noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial NumberField Module bounded_height_framework.height_bound_monomial_system bounded_height_framework.F

namespace shift_height_log_bounds

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem squarefree_preserved_under_shift (hA : shear_polynomial_properties) (hS : substitution_preserves_squarefree) (j : 𝓞 F)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (hG : Squarefree (map (algebraMap (𝓞 F) F) G)) :
    Squarefree (map (algebraMap (𝓞 F) F) (eval_succ_poly j G)) := by
  rw [(hA (𝓞 F) j G).2.2.2.1 F (algebraMap (𝓞 F) F)]
  exact hS F _ _ hG

theorem height_invariance_under_farewell_transformation (hSc : evaluation_height_invariance) (h_intro_85 : evaluation_height_substitution_invariance) (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (hG : G.IsHomogeneous q) (a b num den : 𝓞 F) (j : ℕ) (hb : b ≠ 0)
    (hden : den ≠ 0) (existence_special_eigenvector : (num - j * den) * b = den * a) :
    height_sum_def q (eval_succ_poly (j : 𝓞 F) G) num den = height_sum_def q G a b := by
  have h := h_intro_85 F q G j (num - j * den) den
  rw [sub_add_cancel] at h
  rw [h]
  exact hSc F q G a b (num - j * den) den hG hb hden existence_special_eigenvector

theorem log_bound_nonnegativity (d q : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    0 ≤ B + q * Real.log (2 * (d + q + 1)) + Real.log (q + 1) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h₁ : 0 ≤ Real.log (2 * ((d : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
  have h₂ : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  positivity

end shift_height_log_bounds

open shift_height_log_bounds in
theorem main_hypotheses_bundle_three_holds : shift_height_log_bounds := by
  intro h_bound_41 h_extra_63 hA hS hSc h_intro_85 h_param_bound_4 h_bound_47 h_intro_var h_intro_var_21 F _ _ q r G B a b hq hr hG hsq hB hcoeff hb complex_sign_to_zmod2
  have h_min_spec : G ≠ 0 := by
    rintro rfl
    exact complex_sign_to_zmod2 (by simp [eval_two_var_poly])
  obtain ⟨num, den, j, existence_special_eigenvector, hden, hy, hlead, h_log_height_coeff, pos_log_bound, hnum, h_eigvec_bound, hgcd⟩ :=
    h_bound_41 F q G B a b h_min_spec hG hB hcoeff hb complex_sign_to_zmod2
  have hG' : (eval_succ_poly (j : 𝓞 F) G).IsHomogeneous q := (hA (𝓞 F) (j : 𝓞 F) G).1 q hG
  have hsq_sum := squarefree_preserved_under_shift hA hS (j : 𝓞 F) G hsq
  obtain ⟨h_delta_3, du, downward_map, hΔ, hdisc, bezout_size⟩ :=
    h_extra_63 F q (eval_succ_poly (j : 𝓞 F) G) _ (by omega) hG' hsq_sum hlead (log_bound_nonnegativity _ q B hB) h_log_height_coeff
  obtain ⟨ζ, α, s, hs, root_existence, h_zeta_4, construction_bound, hα⟩ := h_param_bound_4 F r (by omega) _ hy
  obtain ⟨u, n, y₂, hn, h_decomp_property, hsplit, valuation_bound_estimate_discriminant_solution_decomposition, cl_plus_aj_bound⟩ := h_intro_var F r hr _ hy
  obtain ⟨property_B_monotone_in_R, tb, M₀, hM, h_bezout, h_extra_bound_5, h_monotone_bound⟩ := h_intro_var_21 F num den hden
  have delta_bound_hypothesis := h_bound_47 F q (eval_succ_poly (j : 𝓞 F) G) num den hden hy
  rw [height_invariance_under_farewell_transformation hSc h_intro_85 q G hG a b num den j hb hden existence_special_eigenvector] at delta_bound_hypothesis
  refine ⟨⟨num, den, j, ζ, α, s, u, n, y₂, property_B_monotone_in_R, tb, M₀, h_delta_3, du, downward_map⟩, ?_⟩
  exact
    { spec_map_stalk_compatibility := existence_special_eigenvector
      of_target := root_existence
      split := hsplit
      bezout_identity_for_norm_derivative := h_bezout
      abbrev_polynomial_in_X := hdisc
      positive_det_nonzero_entry := hden
      nonzero_iff_nonvanishing := hy
      nonzero_bounds := ⟨hs, hn, hM, hΔ⟩
      aeval_lead_nonzero_alt := hlead
      double_variable_polynomial_map := hG'
      coeff := h_log_height_coeff
      coeff_log_bound := bezout_size
      h_place_bound_3 := pos_log_bound
      log_house_bound_10 := hnum
      h_log_house_bound_8 := h_eigvec_bound
      log_norm_bound_2 := hgcd
      valuation_map_algebra_map := h_zeta_4
      h_log_house_bound_6 := construction_bound
      log_house_bound_18 := hα
      complexity_log_bound := h_decomp_property
      bound_on_coefficients := valuation_bound_estimate_discriminant_solution_decomposition
      height_ineq := cl_plus_aj_bound
      radical := delta_bound_hypothesis
      h_log_bound_9 := h_extra_bound_5
      log_house_bound_17 := h_monotone_bound }

end bounded_height_framework.height_bound_framework
