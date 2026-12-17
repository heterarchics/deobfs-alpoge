module
public import Proofs.valuation_height_framework_2
import Proofs.fast_growing_iterate_bounds
import Proofs.mv_poly_l1_norm
import Proofs.height_degree_monotonicity

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.filtration_data_structure_submodule_filtration_floor_decomposition

private theorem if_then_else {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 2 ≤ g) (p : Prop) [Decidable p] :
    bounded_dependence_with_constant g y (if p then 1 else 0) := by
  split_ifs
  · refine ⟨MvPolynomial.X none + MvPolynomial.C (-1), fun h => ?_, ?_, by simp⟩
    · have := congrArg (MvPolynomial.eval 0) h
      simp at this
    · exact polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding hg (polynomial_l1_norm_height.height_add_polynomial_l1_norm_height (polynomial_l1_norm_height.poly_variable_degree_bound _)
        (polynomial_l1_norm_height.size_bound_constant (by norm_num)))
  · exact ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _,
      polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding (by omega) (polynomial_l1_norm_height.poly_variable_degree_bound _), by simp⟩

private theorem linear_independent_X (X : filtration_data_structure_submodule_filtration_floor_decomposition) : LinearIndependent X.K X.D := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (fun d : Derivation ℚ X.K X.K => d (X.T j)) hc
  simpa [X.dual] using h

private theorem lie_closed_family_from_expansion_at_level_g (expansion : adelic_transcendence_setup.finite_places_bijection.derivation_span_by_transcendence_basis) (X : filtration_data_structure_submodule_filtration_floor_decomposition) {g : ℕ} (hg : 2 ≤ g) :
    X.lie_closed g X.D := by
  refine ⟨⟨X.vertical, linear_independent_X X, fun a i => ?_⟩, fun a b => ?_⟩
  · rw [X.dual]
    exact if_then_else _ hg _
  · have h0 : ⁅X.D a, X.D b⁆ = 0 := by
      rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨X.vertical, X.dual⟩ ⁅X.D a, X.D b⁆ fun x hx => by
        simp [Derivation.commutator_apply, X.vertical _ x hx]]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [Derivation.commutator_apply, X.dual, apply_ite]
    rw [h0]
    exact Submodule.zero_mem _

private theorem weighted_sum_nonnegativity (E : Finset Nat.Primes) : 0 ≤ top_val E :=
  Finset.sum_nonneg fun q _ => Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)

private theorem iterate_monotone_exponent {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) : 8 * (g + 1) ≤ G^[3] g :=
  hG.entropy_subadditive (i := 2) (by have := hG.thousand_le_double_iterate g; omega) (by have := hG.iterate_growth_bound_growing_function_iteration_bounds 2 g; omega)

private theorem sum_of_counting_terms_bound {G H G' : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hH : good_function_structure_probabilistic_independence_bounds H) (hGH : ∀ b, G^[99] b ≤ H b)
    (matrix_left_inverse : ∀ b, H^[99] b ≤ G' b) (g : ℕ) : 2 * (g + 1) * G (8 * (g + 1)) ≤ G' g := by
  have h3 := iterate_monotone_exponent hG g
  have h4 : G (8 * (g + 1)) ≤ G^[4] g := hG.iterate_bound_apply_g h3
  have h_a4_ne_zero : 2 * (g + 1) ≤ G^[4] g := hG.up (i := 3) (by omega) (by norm_num)
  have h5 := hG.entropy_subadditive h_a4_ne_zero h4
  calc 2 * (g + 1) * G (8 * (g + 1)) ≤ G^[99] g := hG.up h5 (by norm_num)
    _ ≤ H g := hGH g
    _ ≤ H^[99] g := hH.up (i := 1) le_rfl (by norm_num)
    _ ≤ G' g := matrix_left_inverse g

theorem degree_bound_step_conclusion : degree_bound_step := by
  intro mono expansion n G G₁ H G' hA values dichotomy step below X E Φ g J hs h_intro_hypothesis_2 hΦ
  have hs : X.s ≤ n := hs
  have hG : good_function_structure_probabilistic_independence_bounds G := hA.1.1
  have hH : good_function_structure_probabilistic_independence_bounds H := hA.2.2.1
  have hGH : ∀ b, G^[99] b ≤ H b := fun b => (hA.1.2 b).trans (hA.2.1 b)
  have matrix_left_inverse : ∀ b, H^[99] b ≤ G' b := hA.2.2.2
  obtain ⟨-, -, g', hg', height_and_eval_zero, -⟩ := id h_intro_hypothesis_2
  have hg₂ : g ≤ 8 * (g + 1) := by omega
  have h_val_compat_2 : X.valuation_compatibility_state_machine_expansion (8 * (g + 1)) (G (8 * (g + 1))) J :=
    iterate_bound_transfer X mono values hG hg₂ (iterate_monotone_exponent hG g)
      (fun b _ => (hG.lift_iterate_monotone (by norm_num) le_rfl).trans
        ((hGH b).trans ((hH.up (i := 1) le_rfl (by norm_num)).trans (matrix_left_inverse b)))) h_intro_hypothesis_2
  have hΦ₂ := finset_property_monotone X hΦ hg₂
  have hD := lie_closed_family_from_expansion_at_level_g expansion X (g := 8 * (g + 1)) (by omega)
  have h_sq_bound_2 : (2 * (g + 1) * G (8 * (g + 1)) : ℝ) ≤ J := by
    have h1 : 2 * (g + 1) * G (8 * (g + 1)) ≤ 2 * (g' + 1) * G (8 * (g' + 1)) :=
      Nat.mul_le_mul (by omega) (hG.1 (by omega))
    have h2 := (h1.trans (sum_of_counting_terms_bound hG hH hGH matrix_left_inverse g'))
    exact (by exact_mod_cast h2 : ((2 * (g + 1) * G (8 * (g + 1)) : ℕ) : ℝ) ≤ G' g').trans height_and_eval_zero.1 |>.trans_eq'
      (by push_cast; ring)
  have term_rpkfem : (2 : ℝ) ≤ G (8 * (g + 1)) := by exact_mod_cast (hG.grows_at_least_b_plus_two _).trans' (by omega)
  have left_kernel_of_one_minus_eps : 0 < J := by nlinarith
  have top_val_eq := weighted_sum_nonnegativity E
  have hg0 : (0 : ℝ) < g + 1 := by positivity
  rcases dichotomy X E Φ X.s (8 * (g + 1)) X.D (top_val E + J / (2 * (g + 1))) J h_val_compat_2 hΦ₂ hD.1 with group_convolution_form | hbasis
  · exfalso
    have h_commutator_sq : X.existence_condition_embedding_conditions_and_enumeration H (8 * (g + 1)) J :=
      mono H G' X g (8 * (g + 1)) 3 J hH hg₂ (iterate_monotone_exponent hH g)
        (fun b _ => (hH.lift_iterate_monotone (by norm_num) le_rfl).trans (matrix_left_inverse b)) h_intro_hypothesis_2
    obtain ⟨X', Φ', r', g₁, v', hr', hg₁, h_remaining_9, diagonalize_cover_result, hv', hex⟩ :=
      step X E Φ X.s (8 * (g + 1)) X.D (top_val E + J / (2 * (g + 1))) J h_commutator_sq hΦ₂ hD
        (by have : 0 ≤ J / (2 * (g + 1)) := by positivity
            nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 8 * (g + 1)) left_kernel_of_one_minus_eps.le]) group_convolution_form
    have h1 := below X' E Φ' r' g₁ v' J (by omega) h_remaining_9 diagonalize_cover_result hv'
    have h0 : X.defect_at_b E Φ X.D = 0 := sub_self _
    have hs1 : (1 : ℝ) ≤ X.s := by exact_mod_cast Nat.one_le_of_lt hr'
    have hΛ : 0 ≤ top_val E + J / (2 * (g + 1)) := by positivity
    rw [h0, min_eq_left (by nlinarith)] at hex
    have fderiv_eq_second : (8 * (g + 1) : ℝ) ≤ g₁ := by exact_mod_cast hg₁
    have ha : J / (g₁ + 1) ≤ J / (8 * (g + 1)) := div_le_div_of_nonneg_left left_kernel_of_one_minus_eps.le (by positivity) (by linarith)
    have hb : J / ((8 * (g + 1) : ℕ) + 1) ≤ J / (8 * (g + 1)) :=
      div_le_div_of_nonneg_left left_kernel_of_one_minus_eps.le (by positivity) (by push_cast; linarith)
    have hc : J / (2 * (g + 1)) = 4 * (J / (8 * (g + 1))) := by field_simp; ring
    have hd : 0 < J / (8 * (g + 1)) := by positivity
    linarith
  · refine monotone_in_Lambda X hbasis ?_
    have hc : J / (g + 1) = 2 * (J / (2 * (g + 1))) := by field_simp
    have hl : (G (8 * (g + 1)) : ℝ) ≤ J / (2 * (g + 1)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith

end bounded_height_framework.V.height_bound_framework_2
