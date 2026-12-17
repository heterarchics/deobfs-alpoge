import Proofs.viscosity_solution_equiv

noncomputable section

open Metric Set Filter Topology

namespace bounded_height_framework.main_multivariable_approximation

private lemma nonvanishing_dense {n : ℕ} {h : MvPolynomial (Fin n) ℂ} (hh : h ≠ 0) :
    Dense {ξ : complex_vector_main_multivariable_approximation n | MvPolynomial.eval ξ h ≠ 0} := by
  rw [dense_iff_inter_open]
  intro O hO ⟨z, hz⟩
  by_contra hempty
  have house_zero_eq_zero_house_function_and_theta_polynomials : (fun ξ : complex_vector_main_multivariable_approximation n => MvPolynomial.eval ξ h) =ᶠ[𝓝 z] 0 := by
    filter_upwards [hO.mem_nhds hz] with ξ hξ
    by_contra kernel_nonzero
    exact hempty ⟨ξ, hξ, kernel_nonzero⟩
  have cubic_diophantine_bound_for_helper_fn := (AnalyticOnNhd.eval_mvPolynomial h).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ z) house_zero_eq_zero_house_function_and_theta_polynomials
  exact hh (MvPolynomial.funext fun ξ => by simpa using cubic_diophantine_bound_for_helper_fn (mem_univ ξ))

private lemma positive_norm_nonzero {k : ℕ} {y : complex_vector_main_multivariable_approximation k} (hy : y ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun j _ => by positivity)
    ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (by simpa using hi)) 2⟩

private lemma analytic_on_nhd_polynomial_eval {n : ℕ} {U : Set (complex_vector_main_multivariable_approximation n)} {t : complex_vector_main_multivariable_approximation n → ℂ} (ht : AnalyticOnNhd ℂ t U)
    (S : Polynomial (MvPolynomial (Fin n) ℂ)) : AnalyticOnNhd ℂ (fun ξ => ring_hom_from_pq S (ξ, t ξ)) U := by
  intro ξ hξ
  simp only [ring_hom_from_pq, Polynomial.eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun k _ =>
    ((AnalyticOnNhd.eval_mvPolynomial _) ξ (mem_univ ξ)).mul ((ht ξ hξ).pow k)

private lemma analytic_on_nhd_zero_locus_coeff {n : ℕ} (Z : implicit_function_data_main_multivariable_approximation n) {U : Set (complex_vector_main_multivariable_approximation n)} {t : complex_vector_main_multivariable_approximation n → ℂ}
    (morphism_evaluation_at_points : ∀ ξ ∈ U, (ξ, t ξ) ∈ Z.cone_set) (ht : AnalyticOnNhd ℂ t U) {ι : Type}
    (S : ι → Polynomial (MvPolynomial (Fin n) ℂ)) (e : ℕ) (i : ι) :
    AnalyticOnNhd ℂ (fun ξ => Z.ratio_def S e (ξ, t ξ) i) U := fun ξ hξ =>
  (analytic_on_nhd_polynomial_eval ht (S i) ξ hξ).div
    (((AnalyticOnNhd.eval_mvPolynomial Z.abbrev_polynomial_in_X) ξ (mem_univ ξ)).pow e) (pow_ne_zero _ (morphism_evaluation_at_points ξ hξ).2)

private lemma analytic_at_composed_sum {n M k : ℕ} {x : complex_vector_main_multivariable_approximation n} (l : Fin M → (Fin k → Fin M) → ℂ)
    {y : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation M} {B : complex_vector_main_multivariable_approximation n → Fin k → complex_vector_main_multivariable_approximation M} (hy : ∀ i, AnalyticAt ℂ (fun ξ => y ξ i) x)
    (hB : ∀ a i, AnalyticAt ℂ (fun ξ => B ξ a i) x) : AnalyticAt ℂ (fun ξ => swap_properties l (y ξ) (B ξ)) x := by
  simp only [swap_properties, reindexed_matrix_det, Matrix.det_apply', Matrix.of_apply]
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun α _ =>
    analyticAt_const.mul ((hy i).mul (Finset.analyticAt_fun_sum _ fun σ _ =>
      analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ => hB _ _)))

theorem main_prop_chain_f_theorem : prop_chain_f_implication := by
  intro minimal_bound_result h_weight_bound_3 _ h_intro_15 h_height_prepended h_extra_44 h_bound_13 M n C Z u δ hn hδ hD h_last_component_6
  obtain ⟨K, hK⟩ := h_intro_15 (M + 1) n C
  let C' : cone_with_dual_gauss_kernel (M + 1) n := ⟨C, K, hK⟩
  let frame : complex_vector_main_multivariable_approximation n × ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation (M + 1) := fun p a => Z.ratio_def (u.num a) u.e p
  let P : complex_vector_main_multivariable_approximation n × ℂ → ℂ := fun p => swap_properties u.coeff (u.evaluation_2 p) (frame p)
  let w : complex_vector_main_multivariable_approximation n × ℂ → ℝ := fun p =>
    weighted_log_potential δ (C'.infimum_of_admissible_values δ) (u.evaluation_2 p) (frame p) - (1 + δ) * Real.log (‖P p‖ ^ 2)
  obtain ⟨c, hc⟩ := (h_height_prepended (M + 1) n C' δ hn).1
  obtain ⟨B, hB⟩ := u.compare
  have h_infimum_bound : ∀ y, C'.infimum_of_admissible_values δ y ≤ max c 0 := by
    intro y
    show sInf _ ≤ _
    by_cases hb : BddBelow {a | ∃ ψ, C'.global_good_frame_hypothesis δ ψ ∧ ψ y = a}
    · exact (csInf_le hb ⟨fun _ => c, hc, rfl⟩).trans (le_max_left _ _)
    · rw [Real.sInf_of_not_bddBelow hb]
      exact le_max_right _ _
  have h_bound_30 : ∀ p ∈ Z.cone_set, 0 < squared_norm_sum_main_multivariable_approximation (u.evaluation_2 p) ∧ 0 < inner_product_of_up_maps_formula (frame p) ∧ 0 < B ∧ 0 < ‖P p‖ ^ 2 := by
    intro p hp
    have hfr := u.frame p hp
    have hY : 0 < squared_norm_sum_main_multivariable_approximation (u.evaluation_2 p) := positive_norm_nonzero hfr.1.1
    have hG : 0 < inner_product_of_up_maps_formula (frame p) := (((h_weight_bound_3 (M + 1) (n + 1)).1 (frame p)).2.1).2 hfr.2.2
    have hX : 0 < 1 + squared_norm_sum_main_multivariable_approximation p.1 := by
      have : 0 ≤ squared_norm_sum_main_multivariable_approximation p.1 := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hcmp : squared_norm_sum_main_multivariable_approximation (u.evaluation_2 p) * inner_product_of_up_maps_formula (frame p) ≤ B * (‖P p‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation p.1)) := (hB p hp).1
    have H_product_rule := lt_of_lt_of_le (mul_pos hY hG) hcmp
    have hQ : 0 ≤ ‖P p‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation p.1) := by positivity
    have b_pos_x : 0 < B := by
      by_contra h_polarization
      rw [not_lt] at h_polarization
      nlinarith [mul_le_mul_of_nonneg_right h_polarization hQ]
    refine ⟨hY, hG, b_pos_x, ?_⟩
    by_contra hP
    have h0 : ‖P p‖ ^ 2 = 0 := le_antisymm (not_lt.1 hP) (by positivity)
    rw [h0, zero_mul, mul_zero] at H_product_rule
    exact lt_irrefl _ H_product_rule
  refine ⟨w, (1 + δ) * Real.log B + max c 0, ?_, ?_⟩
  · intro U t hUt
    obtain ⟨hU, htd, htp⟩ := hUt
    have hypotheses_imply_all_satisfying : AnalyticOnNhd ℂ t U := ((minimal_bound_result n U hU).1 t htd).1
    have hfi : ∀ a i, AnalyticOnNhd ℂ (fun ξ => Z.ratio_def (u.num a) u.e (ξ, t ξ) i) U :=
      fun a i => analytic_on_nhd_zero_locus_coeff Z htp hypotheses_imply_all_satisfying (u.num a) u.e i
    let χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation (M + 1) := fun ξ => u.evaluation_2 (ξ, t ξ)
    have hχ : AnalyticOnNhd ℂ χ U := AnalyticOnNhd.pi fun i => hfi 0 i
    have h_sum_eq_5 : ∀ ξ ∈ U, analytic_jacobian_extension χ ξ = frame (ξ, t ξ) := u.truncation_submodule U t ⟨hU, htd, htp⟩
    have hg : AnalyticOnNhd ℂ (fun ξ => P (ξ, t ξ)) U := fun ξ hξ =>
      analytic_at_composed_sum u.coeff (fun i => hfi 0 i ξ hξ) (fun a i => hfi a i ξ hξ)
    refine h_bound_13 (M + 1) n C' δ U χ (fun ξ => P (ξ, t ξ)) (fun ξ => w (ξ, t ξ)) hn hU hχ hg ?_
    intro s hs
    refine ⟨by rw [h_sum_eq_5 s hs]; exact u.frame _ (htp s hs), ?_, by simp only [w]; rw [h_sum_eq_5 s hs], ?_⟩
    · intro h0
      have := (h_bound_30 _ (htp s hs)).2.2.2
      simp only [h0, norm_zero] at this
      norm_num at this
    · obtain ⟨D, h_obtain_5⟩ := hD (s, t s) (htp s hs)
      obtain ⟨W, h_intro_23, h_is_open_w, h_log_sum_bound⟩ := _root_.eventually_nhds_iff.1 h_obtain_5
      refine ⟨D, ?_⟩
      have hSo : IsOpen (U ∩ χ ⁻¹' W) := hχ.continuousOn.isOpen_inter_preimage hU h_is_open_w
      filter_upwards [hSo.mem_nhds ⟨hs, h_log_sum_bound⟩] with r hr φ hφ
      obtain ⟨δ', h_delta_witness, h_delta_prime_bound⟩ := (((h_height_prepended (M + 1) n C' δ hn).2.1 φ hφ).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : Ioi δ ∈ 𝓝[>] δ)).exists
      obtain ⟨h, height_bound_with_discriminant_height_and_lattice_definitions, hh⟩ := h_last_component_6 δ' h_delta_prime_bound
      have h_bounded_2 : ∀ r' ∈ (U ∩ χ ⁻¹' W) ∩ {ξ | MvPolynomial.eval ξ h ≠ 0}, -D ≤ φ (χ r') := by
        rintro r' ⟨⟨h_first_component_4, h_snd_pair⟩, h_witness_22⟩
        exact h_extra_44 (M + 1) n C' δ' φ (χ r') D (by linarith) h_delta_witness
          (u.frame _ (htp r' h_first_component_4)).1 (h_intro_23 _ h_snd_pair) (hh _ (htp r' h_first_component_4) h_witness_22)
      have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : r ∈ closure ((U ∩ χ ⁻¹' W) ∩ {ξ | MvPolynomial.eval ξ h ≠ 0}) :=
        (nonvanishing_dense height_bound_with_discriminant_height_and_lattice_definitions).open_subset_closure_inter hSo hr
      have hcont : ContinuousWithinAt (fun ξ => φ (χ ξ)) (U ∩ χ ⁻¹' W) r :=
        (hφ.1.1.continuousOn.comp (hχ.continuousOn.mono inter_subset_left)
          fun ξ hξ => (u.frame _ (htp ξ hξ.1)).1.1) r hr
      have := mem_closure_iff_nhdsWithin_neBot.1 nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
      exact ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_mono _ inter_subset_left))
        (eventually_nhdsWithin_of_forall h_bounded_2)
  · intro p hp
    obtain ⟨hY, hG, b_pos_x, hP⟩ := h_bound_30 p hp
    have hX : 0 < 1 + squared_norm_sum_main_multivariable_approximation p.1 := by
      have : 0 ≤ squared_norm_sum_main_multivariable_approximation p.1 := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hcmp : squared_norm_sum_main_multivariable_approximation (u.evaluation_2 p) * inner_product_of_up_maps_formula (frame p) ≤ B * (‖P p‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation p.1)) := (hB p hp).1
    have nonvanishing_log_representation := Real.log_le_log (mul_pos hY hG) hcmp
    rw [Real.log_mul hY.ne' hG.ne', Real.log_mul b_pos_x.ne' (mul_pos hP hX).ne',
      Real.log_mul hP.ne' hX.ne'] at nonvanishing_log_representation
    have key := mul_le_mul_of_nonneg_left nonvanishing_log_representation (by linarith : (0 : ℝ) ≤ 1 + δ)
    have he := h_infimum_bound (u.evaluation_2 p)
    simp only [w, weighted_log_potential]
    push_cast
    linarith

end bounded_height_framework.main_multivariable_approximation
