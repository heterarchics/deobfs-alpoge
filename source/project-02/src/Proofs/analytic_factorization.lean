import Proofs.analytic_curve_factorization

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

theorem local_variable_finite_range (cl : conjecture_bundle_reduced_basis_valuation) (scaled_reduction : resultant_factorization_over_complex) (fa : derivation_interpolation_data) {g k : ℕ} (d : ℕ) {C : ℂ → step_function_structure_matrix_step_filtration_foundations ℂ g} {r : ℝ}
    (hr : (0 : ℂ) ∈ ball 0 r) (hd : ∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r))
    (frame_derivative_formula : ∀ s ∈ ball (0 : ℂ) r, (C s).cardinality_delta_norm_bounds = (C 0).cardinality_delta_norm_bounds ∧ (C s).good_hypotheses) (hk₀ : 0 < k) (hk : 2 * g ≤ k) (a : Fin k → ℂ)
    (h : Fin k → (C 0).ring) : ∃ (χ E : ℂ × ℂ → ℂ) (P : Fin k → Fin k → ℂ × ℂ → ℂ) (H : ℂ → Fin k → ℂ⸨X⸩),
      (∀ z : ℂ × ℂ, z.1 ∈ ball (0 : ℂ) r → AnalyticAt ℂ χ z ∧ AnalyticAt ℂ E z ∧ ∀ i j, AnalyticAt ℂ (P i j) z) ∧
      (∀ i, H 0 i = (h i).1) ∧ ∀ s ∈ ball (0 : ℂ) r, (∀ i, H s i ∈ (C s).ring) ∧
        ∀ (φ f : (C s).ring) (h' : Fin k → (C s).ring) (u : integral_data k d), φ.1 = shift (C s) k a →
          f.1 = (C s).f (k + 1) → (∀ i, (h' i).1 = H s i) → quadratic_extension_data φ f u → ∀ T, (u.F T).Separable →
            vandermonde_moment_matrix φ h' T = (pad_with_N u.2).eval T * χ (s, T) ^ 2 ∧ E (s, T) ≠ 0 ∧
              ∀ x ∈ adjoin_element_of_sequence φ T, ∀ i, E (s, T) * x (h' i) = ∑ j, P i j (s, T) * x f ^ (j : ℕ) := by
  classical
  obtain ⟨C₀, φ₀, f₀, h₀, hC₀, hφ, hf, h_lin_indep_smul, hmf, hh, is_unit_preserved_under_ring_map, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := local_ring_lift cl fa hr hd frame_derivative_formula hk a h
  obtain ⟨c, -, hc⟩ := scaled_reduction g k d hk₀
  obtain ⟨I, E, P, hI⟩ := hc _ C₀ φ₀ f₀ h₀ hC₀ hφ hf h_lin_indep_smul hmf hh
  obtain ⟨good_p_adic_elements, h_g_in_i, h_good_p_adic⟩ := analytic_polynomial_extension I
  obtain ⟨forcing_extension_basic, hGE, h_analytic_ext⟩ := analytic_polynomial_extension E
  choose GP all_evals_vanish h_cover_9 using fun i j => analytic_polynomial_extension (P i j)
  refine ⟨fun z => c * good_p_adic_elements z, forcing_extension_basic, GP,
    fun s i => if hs : s ∈ ball (0 : ℂ) r then (h₀ i).map (eval_poly_at_point_lift_preservation_main_theorems ⟨s, hs⟩) else 0,
    fun z hz => ⟨analyticAt_const.mul (h_g_in_i z hz), hGE z hz, fun i j => all_evals_vanish i j z hz⟩,
    fun i => (dite_eq_left hr).trans (house_zero_eq_zero_house_function_and_theta_polynomials i), fun s hs => ?_⟩
  obtain ⟨hC, phi_comp_i_eq_s, bilinear_form_sub_left⟩ := is_unit_preserved_under_ring_map ⟨s, hs⟩
  have hIs := hI (eval_poly_at_point_lift_preservation_main_theorems ⟨s, hs⟩)
  have hmem := ((cl g _ C₀ hC₀).2.2.2.2 ℂ (eval_poly_at_point_lift_preservation_main_theorems ⟨s, hs⟩)).2
  rw [hC] at hIs hmem
  simp only [dite_eq_left hs]
  refine ⟨fun i => hmem _ (hh i), fun φ f h' u e₁ e₂ e₃ hu T hT => ?_⟩
  simp only [h_good_p_adic ⟨s, hs⟩, h_analytic_ext ⟨s, hs⟩, fun i j => h_cover_9 i j ⟨s, hs⟩]
  exact hIs φ f h' u (e₁.trans phi_comp_i_eq_s.symm) (e₂.trans bilinear_form_sub_left.symm) e₃ hu T hT

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
