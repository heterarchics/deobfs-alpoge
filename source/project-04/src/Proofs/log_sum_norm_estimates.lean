import Proofs.vanishing_order_bump_functions
import Proofs.growth_boundary_estimate
import Proofs.wcl_dimension_pullback
import Proofs.core_weight_function_bounds

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.Core
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X]

private def core_log_sum {N r : ℕ} (U : structure_with_polynomial_data X N) (ξ : Fin r → complex_vector_main_multivariable_approximation N) (e : Fin r → X → ℂ) (x : X) : ℝ :=
  ∑ j, (Real.log (squared_norm_sum_main_multivariable_approximation (U.p x - ξ j) + ‖1 - e j x‖ ^ 2) - Real.log (1 + squared_norm_sum_main_multivariable_approximation (U.p x) + ‖1 - e j x‖ ^ 2))

private lemma norm_sq_nonneg_norm_sq_properties_and_scaling {N : ℕ} (v : complex_vector_main_multivariable_approximation N) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma norm_sq_sub_le {N : ℕ} (v ξ : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (v - ξ) ≤ 2 * squared_norm_sum_main_multivariable_approximation v + 2 * squared_norm_sum_main_multivariable_approximation ξ := by
  unfold squared_norm_sum_main_multivariable_approximation
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 := norm_sub_le (v k) (ξ k)
  have h2 := norm_nonneg (v k - ξ k)
  simp only [Pi.sub_apply]
  have h3 : ‖v k - ξ k‖ ^ 2 ≤ (‖v k‖ + ‖ξ k‖) ^ 2 := pow_le_pow_left₀ h2 h1 2
  nlinarith [sq_nonneg (‖v k‖ - ‖ξ k‖)]

private lemma ratio_nonneg {N : ℕ} (v ξ : complex_vector_main_multivariable_approximation N) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (squared_norm_sum_main_multivariable_approximation (v - ξ) + t) / (1 + squared_norm_sum_main_multivariable_approximation v + t) := by
  have := norm_sq_nonneg_norm_sq_properties_and_scaling (v - ξ); have := norm_sq_nonneg_norm_sq_properties_and_scaling v
  positivity

private lemma ratio_le_numerator {N : ℕ} (v ξ : complex_vector_main_multivariable_approximation N) {t : ℝ} (ht : 0 ≤ t) :
    (squared_norm_sum_main_multivariable_approximation (v - ξ) + t) / (1 + squared_norm_sum_main_multivariable_approximation v + t) ≤ squared_norm_sum_main_multivariable_approximation (v - ξ) + t := by
  have := norm_sq_nonneg_norm_sq_properties_and_scaling (v - ξ); have := norm_sq_nonneg_norm_sq_properties_and_scaling v
  exact div_le_self (by positivity) (by linarith)

private lemma ratio_bounded_by_two {N : ℕ} (v ξ : complex_vector_main_multivariable_approximation N) {t : ℝ} (ht : 0 ≤ t) :
    (squared_norm_sum_main_multivariable_approximation (v - ξ) + t) / (1 + squared_norm_sum_main_multivariable_approximation v + t) ≤ 2 + 2 * squared_norm_sum_main_multivariable_approximation ξ := by
  have h0 := norm_sq_nonneg_norm_sq_properties_and_scaling v; have h1 := norm_sq_nonneg_norm_sq_properties_and_scaling ξ; have h2 := norm_sq_sub_le v ξ
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg h1 h0, mul_nonneg h1 ht]

omit [TopologicalSpace X] in
private lemma exp_core_log_sum_as_product {N r : ℕ} (U : structure_with_polynomial_data X N) (ξ : Fin r → complex_vector_main_multivariable_approximation N) (e : Fin r → X → ℂ)
    (μ : ℕ) {w : X} (hpos : ∀ j, 0 < squared_norm_sum_main_multivariable_approximation (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) :
    Real.exp (μ * core_log_sum U ξ e w) =
      ∏ j, ((squared_norm_sum_main_multivariable_approximation (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + squared_norm_sum_main_multivariable_approximation (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ := by
  unfold core_log_sum
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  have ha := hpos j
  have hb : 0 < 1 + squared_norm_sum_main_multivariable_approximation (U.p w) + ‖1 - e j w‖ ^ 2 := by have := norm_sq_nonneg_norm_sq_properties_and_scaling (U.p w); positivity
  rw [← Real.log_div ha.ne' hb.ne', Real.exp_nat_mul, Real.exp_log (div_pos ha hb)]

private lemma exists_localizer_at_point (hl : entropy_admissibility) (hc : full_structural_bundle_height_bound_conjectures_3) {N : ℕ} {U : structure_with_polynomial_data X N} (hU : U.valid_branch_chart) {x₀ : X}
    (hx : x₀ ∈ U.Ω) : ∃ e : X → ℂ, U.polynomial_growth_holomorphic e ∧ e x₀ = 1 ∧ ∀ x ∈ U.fiber_of_p (U.p x₀), x ≠ x₀ → e x = 0 := by
  obtain ⟨c, hc'⟩ := hc.separation N X U hU
  obtain ⟨f, hf, hf1, rational_in_zmultiples_implies_zero⟩ := hc' x₀ hx
  obtain ⟨-, -, -, -, -, -, hα, -, -⟩ := hl.weakly_differentiable_of_norm_bounded N X U hU
  have h_cong_lift : U.HasGoodLimit ((c : ℝ) • U.α) := Submodule.smul_mem _ _ (Submodule.subset_span hα)
  obtain ⟨-, -, infimum_related_value, -⟩ := (hl.chart_growth_finiteness N X U hU).2 _ h_cong_lift
  exact ⟨f, infimum_related_value f (Or.inr hf), hf1, rational_in_zmultiples_implies_zero⟩

private lemma algebra_complement_one_minus_f (hl : entropy_admissibility) {N : ℕ} {U : structure_with_polynomial_data X N} (hU : U.valid_branch_chart) {f : X → ℂ}
    (hf : U.polynomial_growth_holomorphic f) : U.polynomial_growth_holomorphic fun x => 1 - f x := by
  obtain ⟨coefficients_realizable_as_mvpolynomials, mv_poly_bounded, -⟩ := hl.weakly_differentiable_of_norm_bounded N X U hU
  have h := (mv_poly_bounded _ _ (coefficients_realizable_as_mvpolynomials (MvPolynomial.C 1)) ((mv_poly_bounded _ _ (coefficients_realizable_as_mvpolynomials (MvPolynomial.C (-1))) hf).2)).1
  convert h using 1
  funext x
  simp; ring

private lemma algebra_contains_projection_minus_const (hl : entropy_admissibility) {N : ℕ} {U : structure_with_polynomial_data X N} (hU : U.valid_branch_chart) (k : Fin N) (c : ℂ) :
    U.polynomial_growth_holomorphic fun x => U.p x k - c := by
  obtain ⟨coefficients_realizable_as_mvpolynomials, -⟩ := hl.weakly_differentiable_of_norm_bounded N X U hU
  convert coefficients_realizable_as_mvpolynomials (MvPolynomial.X k - MvPolynomial.C c) using 1
  funext x; simp

private lemma algebra_contains_constant_one (hl : entropy_admissibility) {N : ℕ} {U : structure_with_polynomial_data X N} (hU : U.valid_branch_chart) :
    U.polynomial_growth_holomorphic fun _ => (1 : ℂ) := by
  obtain ⟨coefficients_realizable_as_mvpolynomials, -⟩ := hl.weakly_differentiable_of_norm_bounded N X U hU
  simpa using coefficients_realizable_as_mvpolynomials (MvPolynomial.C 1)

omit [TopologicalSpace X] in
private lemma norm_cons_one_minus_e_and_projections {N : ℕ} (U : structure_with_polynomial_data X N) (ξ : complex_vector_main_multivariable_approximation N) (e : X → ℂ) (x : X) :
    le_sq_bound (Fin.cons (fun x => 1 - e x) (fun k x => U.p x k - ξ k) : Fin (N + 1) → X → ℂ) x =
      squared_norm_sum_main_multivariable_approximation (U.p x - ξ) + ‖1 - e x‖ ^ 2 := by
  unfold le_sq_bound squared_norm_sum_main_multivariable_approximation
  rw [Fin.sum_univ_succ]
  simp [add_comm]

omit [TopologicalSpace X] in
private lemma norm_cons_one_one_minus_e_and_projections {N : ℕ} (U : structure_with_polynomial_data X N) (e : X → ℂ) (x : X) :
    le_sq_bound (Fin.cons (fun _ => 1) (Fin.cons (fun x => 1 - e x) (fun k x => U.p x k)) : Fin (N + 2) → X → ℂ) x =
      1 + squared_norm_sum_main_multivariable_approximation (U.p x) + ‖1 - e x‖ ^ 2 := by
  unfold le_sq_bound squared_norm_sum_main_multivariable_approximation
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp; ring

private lemma witness_positivity_preserves_chart_property (hl : entropy_admissibility) {N r : ℕ} {U V : structure_with_polynomial_data X N} {J : X → ℂ} (hU : U.connected_branch_chart)
    (hUV : U.graded_automorphism V J) (ξ : Fin r → complex_vector_main_multivariable_approximation N) (e : Fin r → X → ℂ) (he : ∀ j, U.polynomial_growth_holomorphic (e j))
    (hpos : ∀ j, ∀ x ∈ V.Ω, 0 < squared_norm_sum_main_multivariable_approximation (U.p x - ξ j) + ‖1 - e j x‖ ^ 2) : V.is_difference_of_basis_elements (core_log_sum U ξ e) := by
  have hV : V.valid_branch_chart := hUV.1
  have infimum_related_value : ∀ f, U.polynomial_growth_holomorphic f → V.polynomial_growth_holomorphic f := hUV.2.2.2.1
  obtain ⟨-, -, -, -, -, h0, -, bound_add_diophantine_approximation_bounds_7, -⟩ := hl.weakly_differentiable_of_norm_bounded N X V hV
  have hsum : ∀ B : Fin r → X → ℝ, (∀ j, V.vertical_independent (B j)) → V.vertical_independent fun x => ∑ j, B j x := by
    intro B hB
    have : (fun x => ∑ j, B j x) = ∑ j, B j := by funext x; simp [Finset.sum_apply]
    rw [this]
    exact Finset.sum_induction _ V.vertical_independent (fun a b ha hb => bound_add_diophantine_approximation_bounds_7 a b ha hb) h0 fun j _ => hB j
  refine ⟨fun x => ∑ j, Real.log (squared_norm_sum_main_multivariable_approximation (U.p x - ξ j) + ‖1 - e j x‖ ^ 2),
    fun x => ∑ j, Real.log (1 + squared_norm_sum_main_multivariable_approximation (U.p x) + ‖1 - e j x‖ ^ 2), hsum _ fun j => ?_, hsum _ fun j => ?_, ?_⟩
  · refine ⟨N + 1, Fin.cons (fun x => 1 - e j x) (fun k x => U.p x k - ξ j k), fun i => ?_, fun x hx => ?_⟩
    · refine Fin.cases ?_ (fun k => ?_) i
      · simpa using infimum_related_value _ (algebra_complement_one_minus_f hl hU.1 (he j))
      · simpa using infimum_related_value _ (algebra_contains_projection_minus_const hl hU.1 k (ξ j k))
    · rw [norm_cons_one_minus_e_and_projections]; exact ⟨hpos j x hx, rfl⟩
  · refine ⟨N + 2, Fin.cons (fun _ => 1) (Fin.cons (fun x => 1 - e j x) (fun k x => U.p x k)),
      fun i => ?_, fun x hx => ?_⟩
    · refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => ?_) i) i
      · simpa using infimum_related_value _ (algebra_contains_constant_one hl hU.1)
      · simpa using infimum_related_value _ (algebra_complement_one_minus_f hl hU.1 (he j))
      · simpa using infimum_related_value _ (algebra_contains_projection_minus_const hl hU.1 k 0)
    · rw [norm_cons_one_one_minus_e_and_projections]; exact ⟨by have := norm_sq_nonneg_norm_sq_properties_and_scaling (U.p x); positivity, rfl⟩
  · funext x
    simp [core_log_sum, Finset.sum_sub_distrib]

private lemma mvpolynomial_X_minus_C_ne_zero {n : ℕ} (k : Fin n) (c : ℂ) : (MvPolynomial.X k - MvPolynomial.C c : MvPolynomial (Fin n) ℂ) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun _ => c + 1) h
  simp at this

private lemma existence_of_separated_subcover (hl : entropy_admissibility) {n r : ℕ} {U : structure_with_polynomial_data X (n + 1)} (hU : U.connected_branch_chart) (x : Fin r → X) :
    ∃ V : structure_with_polynomial_data X (n + 1), U.graded_automorphism V 1 ∧ V.p = U.p ∧ ∀ i, x i ∉ V.Ω := by
  set P : MvPolynomial (Fin (n + 1)) ℂ := ∏ i, (MvPolynomial.X 0 - MvPolynomial.C (U.p (x i) 0)) with hP
  obtain ⟨coefficients_realizable_as_mvpolynomials, -⟩ := hl.weakly_differentiable_of_norm_bounded (n + 1) X U hU.1
  have h_ideal_neq : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => mvpolynomial_X_minus_C_ne_zero 0 _
  have h_delta_ne_zero_2 : U.Δ * P ≠ 0 := mul_ne_zero hU.1.1 h_ideal_neq
  obtain ⟨ξ, hξ⟩ : ∃ ξ, MvPolynomial.eval ξ (U.Δ * P) ≠ 0 := by
    by_contra h
    push Not at h
    exact h_delta_ne_zero_2 (MvPolynomial.funext fun ξ => by simpa using h ξ)
  rw [MvPolynomial.eval_mul, mul_ne_zero_iff] at hξ
  have hS := hl.lintegral_tsum_ite_eq_change_of_vars (n + 1) X U hU.1
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have total_coeff_degree : 0 < U.max_fiber_cardinality := by
    rw [← hS.2.1 _ (hU.1.2.1 x₀ hx₀)]
    exact Set.ncard_pos (hU.1.2.2.2 _) |>.mpr ⟨x₀, hx₀, rfl⟩
  obtain ⟨w, hw⟩ : (U.fiber_of_p ξ).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [hS.2.1 ξ hξ.1]; omega
  have hg : U.polynomial_growth_holomorphic fun y => MvPolynomial.eval (U.p y) P := coefficients_realizable_as_mvpolynomials P
  obtain ⟨⟨V, hUV, hp, hV⟩, -⟩ := hl.local_chart_refinement_2 (n + 1) X U _ hU hg ⟨w, hw.1, by rw [hw.2]; exact hξ.2⟩
  refine ⟨V, hUV, hp, fun i hi => hV _ hi ?_⟩
  rw [hP, MvPolynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)


private lemma cover_has_partition_of_unity {m : ℕ} (U : structure_with_polynomial_data X m) : U.degree_d_covering id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have h : IsEvenlyCovered (id : X → X) x Unit :=
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
      ((Homeomorph.Set.univ X).trans (Homeomorph.prodUnique X Unit).symm).trans
        ((Homeomorph.Set.univ X).symm.prodCongr (Homeomorph.refl Unit)), fun y => rfl⟩
  exact h.to_isEvenlyCovered_preimage

theorem main_result_22 : prop_interpolation_extension_bound_chain := by
  intro hl hc hT n r X _ U x hU hx hxU
  choose e he using fun i => exists_localizer_at_point hl hc hU.1 (hxU i)
  obtain ⟨V, hUV, hp, hxV⟩ := existence_of_separated_subcover hl hU x
  set ξ : Fin r → complex_vector_main_multivariable_approximation (n + 1) := fun i => U.p (x i) with hξ
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨_, _, ⟨h, _, sym_implies, _⟩, _⟩ := hUV
    rw [sym_implies]; exact fun w hw => hw.1
  have hpos : ∀ j, ∀ w ∈ V.Ω, 0 < squared_norm_sum_main_multivariable_approximation (U.p w - ξ j) + ‖1 - e j w‖ ^ 2 := by
    intro j w hw
    by_contra hle
    push Not at hle
    have h0 := norm_sq_nonneg_norm_sq_properties_and_scaling (U.p w - ξ j)
    have k_nonneg := sq_nonneg ‖1 - e j w‖
    have h1 : squared_norm_sum_main_multivariable_approximation (U.p w - ξ j) = 0 := by linarith
    have h2 : ‖1 - e j w‖ ^ 2 = 0 := by linarith
    have h_submodule_pow_le : U.p w = ξ j := by
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖(U.p w - ξ j) i‖)).1 h1
      funext i
      have h4 := h3 i (Finset.mem_univ i)
      rwa [sq_eq_zero_iff, norm_eq_zero, Pi.sub_apply, sub_eq_zero] at h4
    have h_e_s_in_j : e j w = 1 := by
      rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h2
      exact h2.symm
    by_cases hwx : w = x j
    · exact hxV j (hwx ▸ hw)
    · have h5 := (he j).2.2 w ⟨hVU hw, h_submodule_pow_le⟩ hwx
      rw [h_e_s_in_j] at h5
      exact one_ne_zero h5
  have hML := (hl.weakly_differentiable_of_norm_bounded _ _ U hU.1).2.2.2.2.2.2.2.2
  have h_module_ext := hl.change _ _ U V 1 hU hUV
  have hint := witness_positivity_preserves_chart_property hl hU hUV ξ e (fun j => (he j).1) hpos
  refine ⟨V, core_log_sum U ξ e, hUV, hp, hint, ?_, ?_⟩
  · intro Λ μ hΛ f hf
    obtain ⟨hfhol, hfz, C, hC⟩ := hf
    have h_mapped_matrix : ContinuousOn Λ U.Ω := (hML Λ hΛ).1
    have hq : ∀ w ∈ V.Ω, ‖f w‖ ^ 2 ≤ max C 0 * (Real.exp (Λ w) * ∏ j, ((squared_norm_sum_main_multivariable_approximation (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) /
        (1 + squared_norm_sum_main_multivariable_approximation (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ) := by
      intro w hw
      have h1 := hC w hw
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.exp_add,
        exp_core_log_sum_as_product U ξ e μ (fun j => hpos j w hw)] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
      exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ =>
        pow_nonneg (ratio_nonneg _ _ (sq_nonneg _)) _)
    have hK : ∀ w, ∏ j, ((squared_norm_sum_main_multivariable_approximation (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + squared_norm_sum_main_multivariable_approximation (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ ≤
        ∏ j, (2 + 2 * squared_norm_sum_main_multivariable_approximation (ξ j)) ^ μ := fun w =>
      Finset.prod_le_prod₀ (fun j _ => pow_nonneg (ratio_nonneg _ _ (sq_nonneg _)) _)
        (fun j _ => pow_le_pow_left₀ (ratio_nonneg _ _ (sq_nonneg _)) (ratio_bounded_by_two _ _ (sq_nonneg _)) _)
    have h_f_property : f ∈ (V.pull id).cauchy_bounded_distance (Λ ∘ id) := by
      refine ⟨hfhol, hfz, max C 0 * ∏ j, (2 + 2 * squared_norm_sum_main_multivariable_approximation (ξ j)) ^ μ, fun w hw => (hq w hw).trans ?_⟩
      rw [mul_comm (Real.exp _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK w) (le_max_right _ _)) (Real.exp_pos _).le
    obtain ⟨-, -, -, -, hcont⟩ := h_module_ext.2.2.2 X id 1 (cover_has_partition_of_unity U)
    obtain ⟨-, group_morphism_eq_of_hom_eq, -, -⟩ := hcont (Λ ∘ id) h_mapped_matrix
    obtain ⟨g, hg, hgf⟩ := group_morphism_eq_of_hom_eq f h_f_property
    refine ⟨g, hg, hgf, fun i => ?_⟩
    obtain ⟨-, h_cover_12, ⟨h, hh, sym_implies, -⟩, -⟩ := hUV
    have hD : U.Ω ⊆ closure V.Ω := by
      have hS := hl.lintegral_tsum_ite_eq_change_of_vars _ _ U hU.1
      obtain ⟨w, hw⟩ := h_cover_12
      have hw' := hw
      rw [sym_implies] at hw'
      rw [sym_implies]
      exact (hS.2.2.2.2.2.2.1 hU.2.isPreconnected h hh.1 ⟨w, hw'.1, hw'.2⟩).1
    set K : ℝ := ∏ j ∈ Finset.univ.erase i, (2 + 2 * squared_norm_sum_main_multivariable_approximation (ξ j)) ^ μ
    refine norm_sum_bounds_and_growth_estimates.growth_estimate_from_boundary_bound hl.lintegral_tsum_ite_eq_change_of_vars hU.1 hD hVU (hxU i) hg.1 (he i).1.1 (he i).2.1 h_mapped_matrix
      (C := max C 0 * K) μ fun w hw => ?_
    rw [hgf hw]
    refine (hq w hw).trans ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hnn : ∀ j, 0 ≤ ((squared_norm_sum_main_multivariable_approximation (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + squared_norm_sum_main_multivariable_approximation (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ :=
      fun j => pow_nonneg (ratio_nonneg _ _ (sq_nonneg _)) _
    have h1 : ((squared_norm_sum_main_multivariable_approximation (U.p w - ξ i) + ‖1 - e i w‖ ^ 2) / (1 + squared_norm_sum_main_multivariable_approximation (U.p w) + ‖1 - e i w‖ ^ 2)) ^ μ ≤
        (squared_norm_sum_main_multivariable_approximation (U.p w - U.p (x i)) + ‖1 - e i w‖ ^ 2) ^ μ :=
      pow_le_pow_left₀ (ratio_nonneg _ _ (sq_nonneg _)) (ratio_le_numerator _ _ (sq_nonneg _)) _
    have h2 : ∏ j ∈ Finset.univ.erase i, ((squared_norm_sum_main_multivariable_approximation (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) /
        (1 + squared_norm_sum_main_multivariable_approximation (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ ≤ K :=
      Finset.prod_le_prod₀ (fun j _ => hnn j)
        (fun j _ => pow_le_pow_left₀ (ratio_nonneg _ _ (sq_nonneg _)) (ratio_bounded_by_two _ _ (sq_nonneg _)) _)
    have hK0 : 0 ≤ K := Finset.prod_nonneg fun j _ => pow_nonneg (by linarith [norm_sq_nonneg_norm_sq_properties_and_scaling (ξ j)]) _
    calc max C 0 * (Real.exp (Λ w) * (((squared_norm_sum_main_multivariable_approximation (U.p w - ξ i) + ‖1 - e i w‖ ^ 2) /
          (1 + squared_norm_sum_main_multivariable_approximation (U.p w) + ‖1 - e i w‖ ^ 2)) ^ μ * ∏ j ∈ Finset.univ.erase i,
          ((squared_norm_sum_main_multivariable_approximation (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + squared_norm_sum_main_multivariable_approximation (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ))
        ≤ max C 0 * (Real.exp (Λ w) * ((squared_norm_sum_main_multivariable_approximation (U.p w - U.p (x i)) + ‖1 - e i w‖ ^ 2) ^ μ * K)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2
            (Finset.prod_nonneg fun j _ => hnn j) (pow_nonneg ?_ _)) (Real.exp_pos _).le) (le_max_right _ _)
          exact add_nonneg (norm_sq_nonneg_norm_sq_properties_and_scaling _) (sq_nonneg _)
      _ = max C 0 * K * Real.exp (Λ w) * (squared_norm_sum_main_multivariable_approximation (U.p w - U.p (x i)) + ‖1 - e i w‖ ^ 2) ^ μ := by ring
  · intro X' _ π d μ L hπ hL
    have h_valid_chart : V.valid_branch_chart := hUV.1
    have h_covering_9 : V.degree_d_covering π d := (h_module_ext.2.2.2 X' π d hπ).1
    have h_module := hl.cover _ _ _ V π d h_valid_chart h_covering_9
    have complement_exists := hl.cover _ _ _ U π d hU.1 hπ
    have h_cong_lift : V.HasGoodLimit (L + (μ : ℝ) • core_log_sum U ξ e) := by
      refine Submodule.add_mem _ (h_module_ext.2.2.1 L hL) (Submodule.smul_mem _ _ ?_)
      obtain ⟨B, B', hB, hB', h_lin_form_bound⟩ := hint
      rw [h_lin_form_bound]
      exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')
    refine weakly_cohesively_bounded_pullback.dimension_bound_pullback hl hT hU hUV x hxU π d μ hπ hL (h_module.2.2.2.2.2.1 _ h_cong_lift) ?_
    intro f hf h_homogeneous_in_set
    obtain ⟨-, -, C₀, hC₀⟩ := hf
    have h_weak_diff_2 := (hl.weakly_differentiable_of_norm_bounded _ _ (U.pull π) complement_exists.1).2.2.2.2.2.2.2.2
    have hsep : ∀ j w, π w ∈ U.fiber_of_p (ξ j) → e j (π w) = 1 → π w = x j := by
      intro j w hw h1
      by_contra kernel_nonzero
      rw [(he j).2.2 (π w) hw kernel_nonzero] at h1
      exact zero_ne_one h1
    obtain ⟨C, range_bdd_above⟩ := core_weight_function.global_bound_with_weight_product hl.lintegral_tsum_ite_eq_change_of_vars complement_exists.1 ξ (fun j => e j ∘ π)
      (fun j => hU.1.2.1 _ (hxU j)) (fun j => complement_exists.2.2.1 _ (he j).1.1)
      (fun j w hw => by
        by_cases h : π w = x j
        · right; simp only [Function.comp_apply, h]; exact (he j).2.1
        · left; exact (he j).2.2 (π w) ⟨hw.1, hw.2⟩ h)
      (fun j k w w_nonzero hj hwk hk => hx ((hsep j w ⟨w_nonzero.1, w_nonzero.2⟩ hj).symm.trans (hsep k w ⟨hwk.1, hwk.2⟩ hk)))
      (h_weak_diff_2 _ (complement_exists.2.2.2.2.2.1 L hL)).1 hC₀ μ
      (fun j w hw h1 => h_homogeneous_in_set j w (hsep j w ⟨hw.1, hw.2⟩ h1))
    refine ⟨C, fun w hw => (range_bdd_above w (hVU hw)).trans_eq ?_⟩
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.exp_add]
    rw [exp_core_log_sum_as_product U ξ e μ (fun j => hpos j (π w) hw)]
    rfl

end bounded_height_framework.height_bound_conjectures_2.Core
