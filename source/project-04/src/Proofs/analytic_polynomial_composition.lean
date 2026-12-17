import Proofs.cone_bound_implication_chain

noncomputable section

open Metric Set Filter Topology

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain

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
    (((AnalyticOnNhd.eval_mvPolynomial Z.discriminant_bound_polynomial_coefficient_height_bounds) ξ (mem_univ ξ)).pow e) (pow_ne_zero _ (morphism_evaluation_at_points ξ hξ).2)

private lemma eval_mvpolynomial_analytic {m N : ℕ} {x : complex_vector_main_multivariable_approximation m} {χ : complex_vector_main_multivariable_approximation m → complex_vector_main_multivariable_approximation N} (hχ : AnalyticAt ℂ χ x)
    (q : MvPolynomial (Fin N) ℂ) : AnalyticAt ℂ (fun ξ => MvPolynomial.eval (χ ξ) q) x :=
  (AnalyticOnNhd.eval_mvPolynomial q (χ x) (mem_univ _)).comp hχ

private lemma analytic_at_pair_apply {N n m : ℕ} (C : Pair N n) {x : complex_vector_main_multivariable_approximation m} {χ : complex_vector_main_multivariable_approximation m → complex_vector_main_multivariable_approximation N}
    {b : complex_vector_main_multivariable_approximation m → Fin n → complex_vector_main_multivariable_approximation C.R} (hχ : AnalyticAt ℂ χ x) (hb : ∀ j r, AnalyticAt ℂ (fun ξ => b ξ j r) x)
    (a : Fin (n + 1)) (i : Fin C.P) : AnalyticAt ℂ (fun ξ => C.weierstrass_triple (χ ξ) (b ξ) a i) x := by
  cases a using Fin.cases with
  | zero => simpa only [Pair.weierstrass_triple, Fin.cons_zero] using eval_mvpolynomial_analytic hχ (C.euler i)
  | succ j =>
    simp only [Pair.weierstrass_triple, Fin.cons_succ, eval_polynomial_family]
    exact Finset.analyticAt_fun_sum _ fun r _ => (hb j r).mul (eval_mvpolynomial_analytic hχ _)

private lemma analytic_at_composed_sum {n M k P : ℕ} {x : complex_vector_main_multivariable_approximation n} (l : Fin M → (Fin k → Fin P) → ℂ)
    {y : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation M} {B : complex_vector_main_multivariable_approximation n → Fin k → complex_vector_main_multivariable_approximation P} (hy : ∀ i, AnalyticAt ℂ (fun ξ => y ξ i) x)
    (hB : ∀ a i, AnalyticAt ℂ (fun ξ => B ξ a i) x) : AnalyticAt ℂ (fun ξ => swap_properties l (y ξ) (B ξ)) x := by
  simp only [swap_properties, reindexed_matrix_det, Matrix.det_apply', Matrix.of_apply]
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun α _ =>
    analyticAt_const.mul ((hy i).mul (Finset.analyticAt_fun_sum _ fun σ _ =>
      analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ => hB _ _)))

theorem prop_chain_f_main_result : prop_chain_f_implication := by
  intro minimal_bound_result h_weight_bound_6 _ h_intro_30 h_intro_22 h_height_prepended h_extra_63 h_bound_16 M n C Z u δ hn hδ hD h_last_component_11
  obtain ⟨K, hK⟩ := h_intro_22 (M + 1) n C
  let C' : kahler_pair (M + 1) n := ⟨C, K, hK⟩
  let y : complex_vector_main_multivariable_approximation n × ℂ → complex_vector_main_multivariable_approximation (M + 1) := Z.ratio_def u.num 1
  let c : complex_vector_main_multivariable_approximation n × ℂ → Fin n → complex_vector_main_multivariable_approximation C.R := fun p j => Z.ratio_def (u.lift j) 1 p
  let P : complex_vector_main_multivariable_approximation n × ℂ → ℂ := fun p => swap_properties u.coeff (y p) (C.weierstrass_triple (y p) (c p))
  let w : complex_vector_main_multivariable_approximation n × ℂ → ℝ := fun p =>
    C.weighted_log_potential δ (C'.infimum_of_admissible_values δ) (y p) (c p) - (1 + δ) * Real.log (‖P p‖ ^ 2)
  obtain ⟨a, ha⟩ := (h_height_prepended (M + 1) n C' δ hn).1
  obtain ⟨B, hB⟩ := u.compare
  have h_infimum_bound : ∀ x, C'.infimum_of_admissible_values δ x ≤ max a 0 := by
    intro x
    show sInf _ ≤ _
    by_cases hb : BddBelow {a | ∃ ψ, C'.global_good_frame_hypothesis δ ψ ∧ ψ x = a}
    · exact (csInf_le hb ⟨fun _ => a, ha, rfl⟩).trans (le_max_left _ _)
    · rw [Real.sInf_of_not_bddBelow hb]
      exact le_max_right _ _
  have h_bound_42 : ∀ p ∈ Z.cone_set, 0 < squared_norm_sum_main_multivariable_approximation (y p) ∧ 0 < gram_matrix_of_function (C.weierstrass_triple (y p) (c p)) ∧ 0 < B ∧ 0 < ‖P p‖ ^ 2 := by
    intro p hp
    have hb := u.basis p hp
    have hY : 0 < squared_norm_sum_main_multivariable_approximation (y p) := positive_norm_nonzero hb.1.1.1
    have hG : 0 < gram_matrix_of_function (C.weierstrass_triple (y p) (c p)) := (((h_weight_bound_6 C.P (n + 1)).1 _).2.1).2 hb.2.2
    have hX : 0 < 1 + squared_norm_sum_main_multivariable_approximation p.1 := by
      have : 0 ≤ squared_norm_sum_main_multivariable_approximation p.1 := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hcmp : squared_norm_sum_main_multivariable_approximation (y p) * gram_matrix_of_function (C.weierstrass_triple (y p) (c p)) ≤ B * (‖P p‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation p.1)) := (hB p hp _ rfl).1
    have H_product_rule := lt_of_lt_of_le (mul_pos hY hG) hcmp
    have hQ : 0 ≤ ‖P p‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation p.1) := by positivity
    have b_pos_2 : 0 < B := by
      by_contra h_polarization
      rw [not_lt] at h_polarization
      nlinarith [mul_le_mul_of_nonneg_right h_polarization hQ]
    refine ⟨hY, hG, b_pos_2, ?_⟩
    by_contra hP
    have h0 : ‖P p‖ ^ 2 = 0 := le_antisymm (not_lt.1 hP) (by positivity)
    rw [h0, zero_mul, mul_zero] at H_product_rule
    exact lt_irrefl _ H_product_rule
  refine ⟨w, (1 + δ) * Real.log B + max a 0, ?_, ?_⟩
  · intro U t hUt
    obtain ⟨hU, htd, htp⟩ := hUt
    have hypotheses_imply_all_satisfying : AnalyticOnNhd ℂ t U := ((minimal_bound_result n U hU).1 t htd).1
    let χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation (M + 1) := fun ξ => y (ξ, t ξ)
    let b : complex_vector_main_multivariable_approximation n → Fin n → complex_vector_main_multivariable_approximation C.R := fun ξ => c (ξ, t ξ)
    have hχ : AnalyticOnNhd ℂ χ U := AnalyticOnNhd.pi fun i => analytic_on_nhd_zero_locus_coeff Z htp hypotheses_imply_all_satisfying u.num 1 i
    have hbj : ∀ j r, AnalyticOnNhd ℂ (fun ξ => b ξ j r) U := fun j r =>
      analytic_on_nhd_zero_locus_coeff Z htp hypotheses_imply_all_satisfying (u.lift j) 1 r
    have hb : AnalyticOnNhd ℂ b U := AnalyticOnNhd.pi fun j => AnalyticOnNhd.pi fun r => hbj j r
    have h_sum_eq_8 : ∀ ξ ∈ U, ∀ j, fderiv ℂ χ ξ (pigeonhole_large_coordinate j) = eval_polynomial_family C.field (χ ξ) (b ξ j) :=
      u.taylor_series_at U t ⟨hU, htd, htp⟩
    have hg : AnalyticOnNhd ℂ (fun ξ => P (ξ, t ξ)) U := fun ξ hξ =>
      analytic_at_composed_sum u.coeff (fun i => analytic_on_nhd_zero_locus_coeff Z htp hypotheses_imply_all_satisfying u.num 1 i ξ hξ)
        (analytic_at_pair_apply C (hχ ξ hξ) fun j r => hbj j r ξ hξ)
    refine h_bound_16 (M + 1) n C' δ U χ b (fun ξ => P (ξ, t ξ)) (fun ξ => w (ξ, t ξ)) hn hU hχ hb hg ?_
    intro s hs
    have hbs := u.basis _ (htp s hs)
    have hframe : analytic_jacobian_extension χ s = Fin.cons (χ s) fun j => eval_polynomial_family C.field (χ s) (b s j) := by
      simp only [analytic_jacobian_extension, h_sum_eq_8 s hs]
    refine ⟨?_, hbs.2, fun j => (h_sum_eq_8 s hs j).symm, ?_, rfl, ?_⟩
    · rw [hframe]
      exact ((h_intro_30 (M + 1) n C (χ s) hbs.1.1).2.1 (b s) hbs.2).2.1 hbs.1
    · intro h0
      change P (s, t s) = 0 at h0
      have h2 := (h_bound_42 _ (htp s hs)).2.2.2
      rw [h0, norm_zero] at h2
      norm_num at h2
    · obtain ⟨D, h_obtain_5⟩ := hD (s, t s) (htp s hs)
      obtain ⟨v, fatou_component⟩ := ((h_intro_30 (M + 1) n C (χ s) hbs.1.1).2.2.1 hbs.1).2
      have hUs : U ∈ 𝓝 s := hU.mem_nhds hs
      have hχs : Tendsto χ (𝓝 s) (𝓝[C.cone_set] (χ s)) :=
        tendsto_nhdsWithin_iff.2 ⟨(hχ s hs).continuousAt.tendsto,
          Filter.mem_of_superset hUs fun r hr => (u.basis _ (htp r hr)).1.1⟩
      have aeval_height_bound_height_valuation_bounds : ∀ᶠ r in 𝓝 s, r ∈ U ∧ C.derivative_bound (χ r) D ∧ C.from_rows_cols_matrix_identities (χ r) v :=
        Filter.Eventually.and hUs (((hχ s hs).continuousAt.tendsto.eventually h_obtain_5).and (hχs.eventually fatou_component))
      obtain ⟨O, h_intro_var_25, hOo, h_remainder_7⟩ := _root_.eventually_nhds_iff.1 aeval_height_bound_height_valuation_bounds
      refine ⟨D + v, ?_⟩
      filter_upwards [hOo.mem_nhds h_remainder_7] with r hr φ hφ
      obtain ⟨δ', h_delta_witness, h_delta_prime_bound⟩ := (((h_height_prepended (M + 1) n C' δ hn).2.1 φ hφ).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : Ioi δ ∈ 𝓝[>] δ)).exists
      obtain ⟨h, height_bound_with_discriminant_height_and_lattice_definitions, hh⟩ := h_last_component_11 δ' h_delta_prime_bound
      have h_bounded_2 : ∀ r' ∈ O ∩ {ξ | MvPolynomial.eval ξ h ≠ 0}, -(D + v) ≤ φ (χ r') := by
        rintro r' ⟨h_lower_bound, h_witness_30⟩
        obtain ⟨h_first_component_6, norm_quotient_ge_one, coord_i_le_k_sq⟩ := h_intro_var_25 r' h_lower_bound
        have := h_extra_63 (M + 1) n C' δ' φ (χ r') D v (by linarith) h_delta_witness
          (u.basis _ (htp r' h_first_component_6)).1 norm_quotient_ge_one (hh _ (htp r' h_first_component_6) h_witness_30) coord_i_le_k_sq
        linarith
      have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : r ∈ closure (O ∩ {ξ | MvPolynomial.eval ξ h ≠ 0}) :=
        (nonvanishing_dense height_bound_with_discriminant_height_and_lattice_definitions).open_subset_closure_inter hOo hr
      have hcont : ContinuousWithinAt (fun ξ => φ (χ ξ)) O r :=
        (hφ.1.1.continuousOn.comp (hχ.continuousOn.mono fun ξ hξ => (h_intro_var_25 ξ hξ).1)
          fun ξ hξ => (u.basis _ (htp ξ (h_intro_var_25 ξ hξ).1)).1.1.1) r hr
      have := mem_closure_iff_nhdsWithin_neBot.1 nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
      exact ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_mono _ inter_subset_left))
        (eventually_nhdsWithin_of_forall h_bounded_2)
  · intro p hp
    obtain ⟨hY, hG, b_pos_2, hP⟩ := h_bound_42 p hp
    have hX : 0 < 1 + squared_norm_sum_main_multivariable_approximation p.1 := by
      have : 0 ≤ squared_norm_sum_main_multivariable_approximation p.1 := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hcmp : squared_norm_sum_main_multivariable_approximation (y p) * gram_matrix_of_function (C.weierstrass_triple (y p) (c p)) ≤ B * (‖P p‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation p.1)) := (hB p hp _ rfl).1
    have nonvanishing_log_representation := Real.log_le_log (mul_pos hY hG) hcmp
    rw [Real.log_mul hY.ne' hG.ne', Real.log_mul b_pos_2.ne' (mul_pos hP hX).ne',
      Real.log_mul hP.ne' hX.ne'] at nonvanishing_log_representation
    have key := mul_le_mul_of_nonneg_left nonvanishing_log_representation (by linarith : (0 : ℝ) ≤ 1 + δ)
    have he := h_infimum_bound (y p)
    simp only [w, Pair.weighted_log_potential]
    push_cast
    linarith

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain
