import Mathlib
import Proofs.analytic_growth_lattice

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

private lemma complex_abs_bound {u : ℂ} (hasFDeriv_re_of_hasDerivAt : |u.re| ≤ 1) (hasFDeriv_im_of_hasDerivAt : 1 ≤ u.im) :
    0 ≤ entropy_bound_function u ∧ entropy_bound_function u ≤ 5 * u.im := by
  have hpos : 0 < u.im := by linarith
  have hn : ‖u + I‖ ^ 2 = u.re ^ 2 + (u.im + 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.I_re, Complex.add_im, Complex.I_im, add_zero]
    ring
  have has_deriv_re : u.re ^ 2 ≤ 1 := by
    have := abs_le.mp hasFDeriv_re_of_hasDerivAt
    nlinarith
  refine ⟨div_nonneg (sq_nonneg _) hpos.le, ?_⟩
  rw [entropy_bound_function, div_le_iff₀ hpos, hn]
  nlinarith [mul_nonneg (sub_nonneg.2 hasFDeriv_im_of_hasDerivAt) (by linarith : (0 : ℝ) ≤ 4 * u.im + 2)]

private lemma inverse_action_left_symmetric_matrix_foundation (prove_group_action_analyticity : group_action_analytic_cocycle) {g : ℕ} {γ : multiplicative_submultiplicative g} {v : upper_triangle_function g}
    (hden : (den γ.1 (sym v)).det ≠ 0) : extend_action γ⁻¹ (extend_action γ v) = v := by
  have h := (((prove_group_action_analyticity g v).2 γ hden).2.2.2 γ⁻¹).2
  rw [inv_mul_cancel, (prove_group_action_analyticity g v).1] at h
  exact h.symm

private lemma inverse_action_right_symmetric_matrix_foundation (prove_group_action_analyticity : group_action_analytic_cocycle) {g : ℕ} {γ : multiplicative_submultiplicative g} {v : upper_triangle_function g}
    (hden : (den (γ⁻¹).1 (sym v)).det ≠ 0) : extend_action γ (extend_action γ⁻¹ v) = v := by
  have h := inverse_action_left_symmetric_matrix_foundation prove_group_action_analyticity (γ := γ⁻¹) hden
  rwa [inv_inv] at h

theorem main_result_36 : analytic_section_implies_log_bound := by
  intro prove_group_action_analyticity analytic_section_extension_lemma unit_shift_lemma g d e _ _ h S Γ hS g' X φ hφ hinv f hf hfh
  obtain ⟨bound_from_continuous, h_sum_elim_reindex, h_continuous_bound_2⟩ := hφ.grow_function
  have hI : I ∈ bounded_coefficient_condition_bounded_growth_radical := by simp [bounded_coefficient_condition_bounded_growth_radical]
  obtain ⟨r, hr, 𝓑, h_cover_2, h_cover_7, hcov⟩ := hS.loc (f I) (hfh I hI)
  choose! var_index_type boolean_weight using unit_shift_lemma g'
  set A : ℝ := 125 * (2 + ∑ σ ∈ h_cover_2.toFinset, |var_index_type (X.pr (σ (f I)).1)|) with hA
  have hsum : 0 ≤ ∑ σ ∈ h_cover_2.toFinset, |var_index_type (X.pr (σ (f I)).1)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA2 : 2 ≤ A := by rw [hA]; linarith
  have height_log_bound_2 : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
  refine ⟨bound_from_continuous * Real.log A + 3 * bound_from_continuous, fun u hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt q hq => ?_⟩
  have hu : u ∈ bounded_coefficient_condition_bounded_growth_radical := show 0 < u.im by linarith
  obtain ⟨β, h_beta_exists_2, h_lattice_mem_2, analytic_section_result⟩ := analytic_section_extension_lemma g d e h S Γ hS f hf hfh u hu q hq
  subst h_lattice_mem_2
  have center_eq_comap : f I ∈ ball (f I) r := mem_ball_self hr
  obtain ⟨γ, hγ, σ, hσ, h_cov_result⟩ := hcov _ (analytic_section_result I hI) center_eq_comap
  have h_beta_eq_weighted_sum : β I = fiber_action_on_point γ (σ (f I)) := h_cov_result
  have h_lt_self : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  have hS' : ∀ v ∈ bounded_coefficient_condition_bounded_growth_radical, (f v, fiber_action_on_point γ⁻¹ (β v)) ∈ S := fun v boolean_component_weight => hS.u_range_countable _ h_lt_self _ (analytic_section_result v boolean_component_weight)
  have h_sigma_in_s : (f I, σ (f I)) ∈ S := (h_cover_7 σ hσ).2 _ center_eq_comap
  have hbase : extend_action γ⁻¹ (β I).1 = (σ (f I)).1 := by
    rw [h_beta_eq_weighted_sum]
    exact inverse_action_left_symmetric_matrix_foundation prove_group_action_analyticity ((hS.mem _ h_sigma_in_s).2 γ hγ)
  let α : ℂ → upper_triangle_function g' := fun v => X.pr (extend_action γ⁻¹ (β v).1)
  have analytic_on_nhd : AnalyticOnNhd ℂ α bounded_coefficient_condition_bounded_growth_radical := by
    intro v boolean_component_weight
    have hden := (hS.mem _ (analytic_section_result v boolean_component_weight)).2 _ h_lt_self
    have hb : AnalyticAt ℂ (fun y => (β y).1) v := analyticAt_fst.comp (f := β) (h_beta_exists_2 v boolean_component_weight)
    have ha : AnalyticAt ℂ (extend_action γ⁻¹) (β v).1 := ((prove_group_action_analyticity g _).2 _ hden).1
    have hc : AnalyticAt ℂ (fun y => extend_action γ⁻¹ (β y).1) v := ha.comp (f := fun y => (β y).1) hb
    have hp : AnalyticAt ℂ X.pr (extend_action γ⁻¹ (β v).1) := (X.analytic _ (hS' v boolean_component_weight)).1
    exact hp.comp (f := fun y => extend_action γ⁻¹ (β y).1) hc
  have h_maps_to_bounded : Set.MapsTo α bounded_coefficient_condition_bounded_growth_radical (transcendence_flatness_framework g') := fun v boolean_component_weight => (X.analytic _ (hS' v boolean_component_weight)).2
  have cons_le_sum_pairs : X.pr (σ (f I)).1 ∈ transcendence_flatness_framework g' := (X.analytic _ h_sigma_in_s).2
  have h_alpha_eq_pr : α I = X.pr (σ (f I)).1 := congrArg X.pr hbase
  have left_kernel_of_one_minus_eps := boolean_weight _ cons_le_sum_pairs α analytic_on_nhd h_maps_to_bounded h_alpha_eq_pr u hu
  have h_valuation_ctrl : φ (X.pr (β u).1) = φ (α u) := by
    have integral_valued_implies_bounded_denominator : extend_action γ (extend_action γ⁻¹ (β u).1) = (β u).1 :=
      inverse_action_right_symmetric_matrix_foundation prove_group_action_analyticity ((hS.mem _ hq).2 _ h_lt_self)
    have he := X.r_equivariance_under_sl2z ⟨γ, hγ⟩ (f u, fiber_action_on_point γ⁻¹ (β u)) (hS' u hu)
    dsimp only [fiber_action_on_point] at he
    rw [integral_valued_implies_bounded_denominator] at he
    rw [he]
    exact hinv ⟨γ, hγ⟩ (α u) (h_maps_to_bounded hu)
  obtain ⟨transition_matrix_existence, hgk_component⟩ := complex_abs_bound hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
  have hy : 0 < u.im := hu
  have h_sigma_commute : |var_index_type (X.pr (σ (f I)).1)| ≤ ∑ τ ∈ h_cover_2.toFinset, |var_index_type (X.pr (τ (f I)).1)| :=
    Finset.single_le_sum (f := fun τ => |var_index_type (X.pr (τ (f I)).1)|) (fun _ _ => abs_nonneg _)
      (h_cover_2.mem_toFinset.2 hσ)
  have h_recursion_snd : 1 ≤ u.im ^ 3 := one_le_pow₀ hasFDeriv_im_of_hasDerivAt
  have hbound : ∀ i j, |upper_to_real_block (α u) i j| ≤ A * u.im ^ 3 := by
    intro i j
    have k_at_least_three : entropy_bound_function u ^ 3 ≤ (5 * u.im) ^ 3 := pow_le_pow_left₀ transition_matrix_existence hgk_component 3
    have h1 : var_index_type (X.pr (σ (f I)).1) * entropy_bound_function u ^ 3 ≤ |var_index_type (X.pr (σ (f I)).1)| * entropy_bound_function u ^ 3 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg transition_matrix_existence 3)
    have h2 : |var_index_type (X.pr (σ (f I)).1)| * entropy_bound_function u ^ 3 ≤ |var_index_type (X.pr (σ (f I)).1)| * (5 * u.im) ^ 3 :=
      mul_le_mul_of_nonneg_left k_at_least_three (abs_nonneg _)
    have h3 : |var_index_type (X.pr (σ (f I)).1)| * u.im ^ 3 ≤
        (2 + ∑ τ ∈ h_cover_2.toFinset, |var_index_type (X.pr (τ (f I)).1)|) * u.im ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hy.le 3)
    calc |upper_to_real_block (α u) i j| ≤ var_index_type (X.pr (σ (f I)).1) * entropy_bound_function u ^ 3 := left_kernel_of_one_minus_eps i j
      _ ≤ |var_index_type (X.pr (σ (f I)).1)| * (5 * u.im) ^ 3 := h1.trans h2
      _ ≤ A * u.im ^ 3 := by rw [hA]; nlinarith
  have hX2 : 2 ≤ A * u.im ^ 3 := by nlinarith
  have h_alpha_exists := h_continuous_bound_2 (α u) (h_maps_to_bounded hu) _ hX2 hbound
  have nonvanishing_log_representation : Real.log (A * u.im ^ 3) = Real.log A + 3 * Real.log u.im := by
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
    push_cast
    ring
  have log_height_eq : 0 ≤ Real.log u.im := Real.log_nonneg hasFDeriv_im_of_hasDerivAt
  rw [h_valuation_ctrl]
  rw [nonvanishing_log_representation] at h_alpha_exists
  nlinarith [mul_nonneg (mul_nonneg h_sum_elim_reindex height_log_bound_2) log_height_eq]

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
