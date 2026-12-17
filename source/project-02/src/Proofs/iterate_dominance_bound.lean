module
public import Proofs.differential_transcendence_construction
public import Proofs.exponent_monotone_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem iterate_bound_under_domination {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') {c b b' : ℕ} (hc : c ≤ 99) (hb : b ≤ b') :
    G^[c] b ≤ G' b' := by
  obtain ⟨h_bounded_4, hj⟩ := left_kernel_of_one_minus_eps
  obtain ⟨-, -, -, hmono, -, -, -, -, growth_hierarchy_witness, -⟩ := bounded_height_framework.V.algebraic_independence_bounding.growth_hierarchy_axioms_holds G h_bounded_4
  calc G^[c] b ≤ G^[99 ^ 1] b' := hmono _ _ _ _ (by simpa using hc) hb
    _ ≤ iterated_99_composition G b' := growth_hierarchy_witness 1 (by norm_num) b'
    _ ≤ G' b' := by simpa using hj b'

theorem main_result_31 : derivation_interpolation_setup := by
  intro G G' left_kernel_of_one_minus_eps hT g r p γ K _ _ _ W U T D Λ o q J v ξ w f hcard hgen hind log_height_upper_bound_height_bounds_and_monotonicity h_matrix_identity_2 hq h_inr_eq_one eventually_near_zero_2 hf det_ratio_eq
  classical
  let X : derivation_interpolation_setup.derivation_interpolation_data r p γ K := ⟨W, U, T, D, Λ, o, q, J⟩
  have hX : X.valid_induction_hypothesis g := ⟨hcard, hgen, hind, log_height_upper_bound_height_bounds_and_monotonicity, h_matrix_identity_2, hq, h_inr_eq_one, eventually_near_zero_2, hf, det_ratio_eq⟩
  obtain ⟨h, hb, hW, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := X.height_bound_multivariate_perturbed_variable_systems left_kernel_of_one_minus_eps.1 hT hX
  refine ⟨h, (bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds _ ℤ _ _ h h).1 (iterate_bound_under_domination left_kernel_of_one_minus_eps (by norm_num) le_rfl) hb, hW, ?_⟩
  intro F _ _ c x hs hh V hV
  refine (homogeneous_poly_eval_bound_galois_valuation_analytic_structure F c x hs hh V hV).trans ?_
  have hV0 : 0 ≤ ∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) + ∑ j, logHeight₁ (c j) :=
    add_nonneg (Finset.sum_nonneg fun u _ => Real.log_natCast_nonneg _)
      (Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _)
  have hL : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have h1 : (G^[60] g : ℝ) ≤ G' g := by exact_mod_cast iterate_bound_under_domination left_kernel_of_one_minus_eps (by norm_num) le_rfl
  have h2 : (G^[60] (g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast iterate_bound_under_domination left_kernel_of_one_minus_eps (by norm_num) le_rfl
  exact add_le_add (mul_le_mul_of_nonneg_right h1 hV0) (mul_le_mul_of_nonneg_right h2 hL)

end valuation_height_bounds_3.derivation_height_main
