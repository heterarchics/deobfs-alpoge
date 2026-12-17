import Proofs.viscosity_solution_equiv

noncomputable section

open Metric Set Filter Topology

namespace bounded_height_framework.main_multivariable_approximation

private lemma mv_poly_eval_smooth {M : ℕ} (p : MvPolynomial (Fin M) ℂ) :
    ContDiff ℂ 1 fun v : complex_vector_main_multivariable_approximation M => MvPolynomial.eval v p := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using (contDiff_const : ContDiff ℂ 1 fun _ : complex_vector_main_multivariable_approximation M => c)
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℂ ℂ i)

private lemma homogeneous_poly_scaling_gaussian_integral_polynomial {M e : ℕ} {p : MvPolynomial (Fin M) ℂ} (hp : p.IsHomogeneous e)
    (c : ℂ) (v : complex_vector_main_multivariable_approximation M) : MvPolynomial.eval (c • v) p = c ^ e * MvPolynomial.eval v p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i ∈ d.support, d i = e := by
    have := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [total_coeff_degree]
  ring

private lemma entry_bounded_by_norm {N : ℕ} (v : complex_vector_main_multivariable_approximation N) : ‖v‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation v := by
  have h0 : 0 ≤ squared_norm_sum_main_multivariable_approximation v := Finset.sum_nonneg fun i _ => by positivity
  have hle : ‖v‖ ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.le_sqrt (norm_nonneg _) h0]
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation v) ^ 2 := by gcongr
    _ = squared_norm_sum_main_multivariable_approximation v := Real.sq_sqrt h0

private lemma le_dim_norm_sq {N : ℕ} (v : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation v ≤ N * ‖v‖ ^ 2 := by
  unfold squared_norm_sum_main_multivariable_approximation
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => by gcongr; exact norm_le_pi_norm v i
    _ = N * ‖v‖ ^ 2 := by simp

private lemma star_dot_self_eq_main_multivariable_approximation {N : ℕ} (v : complex_vector_main_multivariable_approximation N) : star v ⬝ᵥ v = (squared_norm_sum_main_multivariable_approximation v : ℂ) := by
  unfold squared_norm_sum_main_multivariable_approximation dotProduct
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.conj_mul']

private lemma positive_norm_nonzero {N : ℕ} {v : complex_vector_main_multivariable_approximation N} (boolean_component_weight : v ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp boolean_component_weight
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma inner_product_scalar_mul {N : ℕ} (y V : complex_vector_main_multivariable_approximation N) (c : ℂ) : normalized_schur_complement y (c • V) = ‖c‖ ^ 2 * normalized_schur_complement y V := by
  have h1 : squared_norm_sum_main_multivariable_approximation (c • V) = ‖c‖ ^ 2 * squared_norm_sum_main_multivariable_approximation V := by
    unfold squared_norm_sum_main_multivariable_approximation
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_pow]
  unfold normalized_schur_complement
  rw [h1, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma inner_deriv_invariant_under_scalar_factorization (hG : weight_bound_properties) {N : ℕ} {X F : ℂ → complex_vector_main_multivariable_approximation N} {q : ℂ → ℂ}
    (hX : X =ᶠ[𝓝 0] fun z => q z • F z) (hq : DifferentiableAt ℂ q 0) (zero_character_bounded_denominator : q 0 ≠ 0)
    (hF : DifferentiableAt ℂ F 0) (hF0 : F 0 ≠ 0) :
    normalized_schur_complement (X 0) (deriv X 0) = normalized_schur_complement (F 0) (deriv F 0) := by
  have h0 : X 0 = q 0 • F 0 := hX.eq_of_nhds
  have hd : deriv X 0 = q 0 • deriv F 0 + deriv q 0 • F 0 := by
    rw [hX.deriv_eq]
    exact (hq.hasDerivAt.smul hF.hasDerivAt).deriv
  rw [h0, hd]
  exact (((hG N 0).2 (F 0) hF0).2 (deriv F 0)).2.2.2 (q 0) (deriv q 0) zero_character_bounded_denominator

private lemma inner_deriv_multivariate_poly_bound (hG : weight_bound_properties) {M N e : ℕ} (b : Fin N → MvPolynomial (Fin M) ℂ)
    (hb : ∀ i, (b i).IsHomogeneous e) {G : ℂ → complex_vector_main_multivariable_approximation M} (h_log_height_bound_6 : DifferentiableAt ℂ G 0) (h_min_spec : G 0 ≠ 0)
    (hbG : (fun l => MvPolynomial.eval (G 0) (b l)) ≠ 0) :
    normalized_schur_complement (fun l => MvPolynomial.eval (G 0) (b l)) (deriv (fun z l => MvPolynomial.eval (G z) (b l)) 0) ≤
      N * ‖fderiv ℂ (fun v : complex_vector_main_multivariable_approximation M => fun l => MvPolynomial.eval v (b l)) (G 0)‖ ^ 2 * squared_norm_sum_main_multivariable_approximation (G 0) /
        squared_norm_sum_main_multivariable_approximation (fun l => MvPolynomial.eval (G 0) (b l)) * normalized_schur_complement (G 0) (deriv G 0) := by
  set homogeneous_approximation : complex_vector_main_multivariable_approximation M → complex_vector_main_multivariable_approximation N := fun v l => MvPolynomial.eval v (b l) with h_homogeneous_approx
  set v := G 0 with boolean_component_weight
  set L := fderiv ℂ homogeneous_approximation v with hL
  have b_le_approximation : ContDiff ℂ 1 homogeneous_approximation := contDiff_pi.2 fun l => mv_poly_eval_smooth (b l)
  have h_differentiable : Differentiable ℂ homogeneous_approximation := b_le_approximation.differentiable (by norm_num)
  set κ : ℂ := -(star v ⬝ᵥ deriv G 0) / (squared_norm_sum_main_multivariable_approximation v : ℂ) with hκ
  set c : ℂ → ℂ := fun z => 1 + κ * z with hc
  set W : complex_vector_main_multivariable_approximation M := deriv G 0 + κ • v with hW
  have hcd : HasDerivAt c κ 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).const_mul κ).const_add 1
    convert h using 1
    · rfl
    · simp
  have h_aeval_ne_zero : HasDerivAt (fun z => c z • G z) W 0 := by
    have h := hcd.smul h_log_height_bound_6.hasDerivAt
    have e : c 0 • deriv G 0 + κ • G 0 = W := by simp [hc, hW, boolean_component_weight]
    rw [e] at h
    exact h
  have chi_in_weighted_set : HasDerivAt (fun z => homogeneous_approximation (c z • G z)) (L W) 0 := by
    have h1 := (h_differentiable v).hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℂ)) h_aeval_ne_zero (by simp [hc, boolean_component_weight])
    exact h1
  have homog_approx_smul_eq : (fun z => homogeneous_approximation (c z • G z)) = fun z => c z ^ e • homogeneous_approximation (G z) := by
    funext z l
    simp [h_homogeneous_approx, homogeneous_poly_scaling_gaussian_integral_polynomial (hb l)]
  have h_exists_f : DifferentiableAt ℂ (fun z => homogeneous_approximation (G z)) 0 := (h_differentiable _).comp (0 : ℂ) h_log_height_bound_6
  have hF0 : homogeneous_approximation (G 0) ≠ 0 := hbG
  have h_convex_bound : normalized_schur_complement (homogeneous_approximation (G 0)) (deriv (fun z => homogeneous_approximation (G z)) 0) = normalized_schur_complement (homogeneous_approximation (G 0)) (L W) := by
    have := inner_deriv_invariant_under_scalar_factorization hG (X := fun z => homogeneous_approximation (c z • G z)) (F := fun z => homogeneous_approximation (G z))
      (q := fun z => c z ^ e) (Filter.EventuallyEq.of_eq homog_approx_smul_eq) (hcd.differentiableAt.pow e) (by simp [hc]) h_exists_f hF0
    rw [← this, chi_in_weighted_set.deriv]
    simp [hc]
  have cons_le_sum_pairs : 0 < squared_norm_sum_main_multivariable_approximation v := positive_norm_nonzero h_min_spec
  have norm_sum_positive : 0 < squared_norm_sum_main_multivariable_approximation (homogeneous_approximation (G 0)) := positive_norm_nonzero hF0
  have h_trace_zero : star v ⬝ᵥ W = 0 := by
    rw [hW, dotProduct_add, dotProduct_smul, star_dot_self_eq_main_multivariable_approximation, hκ, smul_eq_mul]
    have : (squared_norm_sum_main_multivariable_approximation v : ℂ) ≠ 0 := by exact_mod_cast cons_le_sum_pairs.ne'
    field_simp
    ring
  have h_orthogonal_2 : normalized_schur_complement v W = squared_norm_sum_main_multivariable_approximation W / squared_norm_sum_main_multivariable_approximation v := by
    unfold normalized_schur_complement
    rw [h_trace_zero, norm_zero]
    field_simp
    ring
  have hinv : normalized_schur_complement v W = normalized_schur_complement v (deriv G 0) := by
    have := (((hG M 0).2 v h_min_spec).2 (deriv G 0)).2.2.2 1 κ one_ne_zero
    simpa [hW] using this
  have hbound : normalized_schur_complement (homogeneous_approximation (G 0)) (L W) ≤ squared_norm_sum_main_multivariable_approximation (L W) / squared_norm_sum_main_multivariable_approximation (homogeneous_approximation (G 0)) :=
    (((hG N 0).2 (homogeneous_approximation (G 0)) hF0).2 (L W)).2.2.1
  have three_div_sqrt_t : squared_norm_sum_main_multivariable_approximation (L W) ≤ N * ‖L‖ ^ 2 * squared_norm_sum_main_multivariable_approximation W := by
    calc squared_norm_sum_main_multivariable_approximation (L W) ≤ N * ‖L W‖ ^ 2 := le_dim_norm_sq _
      _ ≤ N * (‖L‖ ^ 2 * ‖W‖ ^ 2) := by
          gcongr
          rw [← mul_pow]
          gcongr
          exact L.le_opNorm W
      _ ≤ N * (‖L‖ ^ 2 * squared_norm_sum_main_multivariable_approximation W) := by gcongr; exact entry_bounded_by_norm W
      _ = N * ‖L‖ ^ 2 * squared_norm_sum_main_multivariable_approximation W := by ring
  have h_det_norm_eq : squared_norm_sum_main_multivariable_approximation W = squared_norm_sum_main_multivariable_approximation v * normalized_schur_complement v (deriv G 0) := by
    rw [← hinv, h_orthogonal_2]; field_simp
  show normalized_schur_complement (homogeneous_approximation (G 0)) (deriv (fun z => homogeneous_approximation (G z)) 0) ≤ N * ‖L‖ ^ 2 * squared_norm_sum_main_multivariable_approximation v / squared_norm_sum_main_multivariable_approximation (homogeneous_approximation (G 0)) * normalized_schur_complement v (deriv G 0)
  rw [h_convex_bound]
  calc normalized_schur_complement (homogeneous_approximation (G 0)) (L W) ≤ squared_norm_sum_main_multivariable_approximation (L W) / squared_norm_sum_main_multivariable_approximation (homogeneous_approximation (G 0)) := hbound
    _ ≤ N * ‖L‖ ^ 2 * squared_norm_sum_main_multivariable_approximation W / squared_norm_sum_main_multivariable_approximation (homogeneous_approximation (G 0)) := by gcongr
    _ = N * ‖L‖ ^ 2 * squared_norm_sum_main_multivariable_approximation v / squared_norm_sum_main_multivariable_approximation (homogeneous_approximation (G 0)) * normalized_schur_complement v (deriv G 0) := by rw [h_det_norm_eq]; ring

private lemma factor_through_set_near_zero {M : ℕ} {S : Set (complex_vector_main_multivariable_approximation M)} (hS : star_closed_conic_set_def S) {Y : ℂ → complex_vector_main_multivariable_approximation M}
    (hY : DifferentiableOn ℂ Y (ball 0 1)) (norm_imag_bound : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ insert 0 S) (log_height_nonneg_2 : Y 0 ≠ 0) :
    ∃ (G : ℂ → complex_vector_main_multivariable_approximation M) (p : ℂ → ℂ), DifferentiableOn ℂ G (ball 0 (1 / 2)) ∧
      (∀ z ∈ ball (0 : ℂ) (1 / 2), G z ∈ S) ∧ G 0 = Y 0 ∧ DifferentiableAt ℂ p 0 ∧ p 0 = 1 ∧
        Y =ᶠ[𝓝 0] fun z => p z • G z := by
  set U : Set ℂ := closedBall 0 (1 / 2) with hU
  have h_dep_2 : U ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have h_decomp_7 : AnalyticOnNhd ℂ Y (ball 0 1) := hY.analyticOnNhd isOpen_ball
  have log_nonneg_bound : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h_continuous_at_zero : ContinuousAt Y 0 := (h_decomp_7 0 log_nonneg_bound).continuousAt
  have h_abs_m_bound : MeromorphicOn Y (ball 0 1) := h_decomp_7.meromorphicOn
  have order_ne_top : meromorphicOrderAt Y 0 ≠ ⊤ := by
    rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero (h_abs_m_bound 0 log_nonneg_bound)]
    exact nhdsWithin_le_nhds (h_continuous_at_zero.eventually_ne log_height_nonneg_2)
  have add_order_eq_n : ∀ u : U, meromorphicOrderAt Y u ≠ ⊤ := fun u =>
    h_abs_m_bound.meromorphicOrderAt_ne_top_of_isPreconnected (convex_ball (0 : ℂ) 1).isPreconnected log_nonneg_bound (h_dep_2 u.2) order_ne_top
  obtain ⟨g, hga, hgne, h_estimate_2⟩ := (h_abs_m_bound.mono_set h_dep_2).extract_zeros_poles add_order_eq_n
    ((MeromorphicOn.divisor Y U).finiteSupport (isCompact_closedBall 0 (1 / 2)))
  set P : ℂ → ℂ := ∏ᶠ u, (· - u) ^ MeromorphicOn.divisor Y U u
  have hnz : Y ⁻¹' {0}ᶜ ∈ codiscreteWithin U :=
    codiscreteWithin_mono h_dep_2 (h_decomp_7.preimage_zero_mem_codiscreteWithin log_height_nonneg_2 log_nonneg_bound
      ⟨⟨0, log_nonneg_bound⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩)
  set T : Set ℂ := {z | Y z = (P • g) z} ∩ Y ⁻¹' {0}ᶜ
  have hT : T ∈ codiscreteWithin U := Filter.inter_mem h_estimate_2 hnz
  have w_matrix_bound : ∀ z ∈ ball (0 : ℂ) (1 / 2), ∀ᶠ w in 𝓝[≠] z, w ∈ T ∧ w ∈ ball (0 : ℂ) 1 := by
    intro z hz
    have h_mem_u : z ∈ U := ball_subset_closedBall hz
    have h1 := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 hT) z h_mem_u
    have h2 : U ∈ 𝓝[≠] z := nhdsWithin_le_nhds (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
    have h3 : ball (0 : ℂ) 1 ∈ 𝓝[≠] z := nhdsWithin_le_nhds (isOpen_ball.mem_nhds (h_dep_2 h_mem_u))
    filter_upwards [h1, h2, h3] with w hw1 exists_lift_with_decomposition h_decomp_5
    refine ⟨?_, h_decomp_5⟩
    rcases hw1 with hw1 | hw1
    · exact hw1
    · exact absurd exists_lift_with_decomposition hw1
  have h_bound_instance : ∀ z ∈ ball (0 : ℂ) (1 / 2), g z ∈ S := by
    intro z hz
    have h_mem_u : z ∈ U := ball_subset_closedBall hz
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ w in 𝓝[≠] z, g w ∈ insert 0 S := by
      filter_upwards [w_matrix_bound z hz] with w ⟨⟨hw1, exists_lift_with_decomposition⟩, h_decomp_5⟩
      have h_chain_a_bound : Y w ≠ 0 := exists_lift_with_decomposition
      have w_j_eq_val : Y w = P w • g w := hw1
      have sup_tangent_det_pos : P w ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at w_j_eq_val
        exact h_chain_a_bound w_j_eq_val
      have norm_imag_bound : Y w ∈ S := ((norm_imag_bound w h_decomp_5).resolve_left h_chain_a_bound)
      have : g w = (P w)⁻¹ • Y w := by rw [w_j_eq_val, smul_smul, inv_mul_cancel₀ sup_tangent_det_pos, one_smul]
      rw [this]
      exact Or.inr (hS.2.2 _ norm_imag_bound _ (inv_ne_zero sup_tangent_det_pos))
    have hmem : g z ∈ insert 0 S :=
      hS.2.1.mem_of_tendsto ((hga z h_mem_u).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) homogeneous_form_eval_diophantine_approximation_main_2
    exact hmem.resolve_left (hgne ⟨z, h_mem_u⟩)
  have h_zero_in_u : (0 : ℂ) ∈ U := mem_closedBall_self (by norm_num)
  have h_spect : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 2) := mem_ball_self (by norm_num)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (hgne ⟨0, h_zero_in_u⟩)
  have h_cont_at : ContinuousAt g 0 := (hga 0 h_zero_in_u).continuousAt
  have h_diff_at_zero_5 : DifferentiableAt ℂ g 0 := (hga 0 h_zero_in_u).differentiableAt
  have h_diff_at_zero_4 : DifferentiableAt ℂ Y 0 := (h_decomp_7 0 log_nonneg_bound).differentiableAt
  set p₀ : ℂ → ℂ := fun z => Y z i / g z i
  have hgi : ∀ᶠ w in 𝓝 (0 : ℂ), g w i ≠ 0 :=
    ((continuous_apply i).continuousAt.comp h_cont_at).eventually_ne hi
  have h_distinct : DifferentiableAt ℂ p₀ 0 :=
    (differentiableAt_pi.1 h_diff_at_zero_4 i).div (differentiableAt_pi.1 h_diff_at_zero_5 i) hi
  have cone_hypothesis : Y =ᶠ[𝓝[≠] 0] fun z => p₀ z • g z := by
    filter_upwards [w_matrix_bound 0 h_spect, nhdsWithin_le_nhds hgi] with w ⟨⟨hw1, _⟩, _⟩ hwi
    have w_j_eq_val : Y w = P w • g w := hw1
    have hypothesis_name : Y w i = P w * g w i := by rw [w_j_eq_val]; rfl
    have : p₀ w = P w := by simp only [p₀]; rw [hypothesis_name, mul_div_cancel_right₀ _ hwi]
    rw [this, w_j_eq_val]
  have hN : Y =ᶠ[𝓝 0] fun z => p₀ z • g z :=
    (h_continuous_at_zero.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (h_distinct.continuousAt.smul h_cont_at)).1 cone_hypothesis
  have y_zero_eq : Y 0 = p₀ 0 • g 0 := hN.eq_of_nhds
  have hc : p₀ 0 ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at y_zero_eq
    exact log_height_nonneg_2 y_zero_eq
  refine ⟨fun z => p₀ 0 • g z, fun z => p₀ z / p₀ 0, ?_, ?_, y_zero_eq.symm, h_distinct.div_const _, div_self hc, ?_⟩
  · show DifferentiableOn ℂ (p₀ 0 • g) _
    exact ((hga.differentiableOn).mono ball_subset_closedBall).const_smul _
  · intro z hz
    exact hS.2.2 _ (h_bound_instance z hz) _ hc
  · filter_upwards [hN] with w hw
    rw [hw, smul_smul, div_mul_cancel₀ _ hc]

private lemma deriv_bound_doubling {M : ℕ} {S : Set (complex_vector_main_multivariable_approximation M)} {D : ℝ}
    (hD : ∀ X : ℂ → complex_vector_main_multivariable_approximation M, DifferentiableOn ℂ X (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) →
      normalized_schur_complement (X 0) (deriv X 0) ≤ D)
    {G : ℂ → complex_vector_main_multivariable_approximation M} (hG : DifferentiableOn ℂ G (ball 0 (1 / 2))) (h_log_height_3 : ∀ z ∈ ball (0 : ℂ) (1 / 2), G z ∈ S) :
    normalized_schur_complement (G 0) (deriv G 0) ≤ 4 * D := by
  have hmaps : ∀ w ∈ ball (0 : ℂ) 1, (1 / 2 : ℂ) * w ∈ ball (0 : ℂ) (1 / 2) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul]
    norm_num
    linarith
  have morphism_evaluation_at_points : DifferentiableOn ℂ (fun w => G ((1 / 2 : ℂ) * w)) (ball 0 1) :=
    hG.comp (differentiableOn_id.const_mul _) hmaps
  have h_min_spec : DifferentiableAt ℂ G 0 := hG.differentiableAt (ball_mem_nhds 0 (by norm_num))
  have h := hD _ morphism_evaluation_at_points fun w hw => h_log_height_3 _ (hmaps w hw)
  have hd : deriv (fun w => G ((1 / 2 : ℂ) * w)) 0 = (1 / 2 : ℂ) • deriv G 0 := by
    rw [deriv_comp_mul_left]
    simp
  simp only [mul_zero, hd, inner_product_scalar_mul] at h
  norm_num at h
  linarith

theorem main_theorem_prop_chain_d : prop_chain_a_main_multivariable_approximation := by
  intro hG hB N n M e C S a b h hS h_extra_20 he hb hab y hy hhy
  obtain ⟨nonvanishing_product_condition_index_type, h_last_hyp_3⟩ := hB M S hS h_extra_20
  set A : complex_vector_main_multivariable_approximation N → complex_vector_main_multivariable_approximation M := fun x i => MvPolynomial.eval x (a i)
  set homogeneous_approximation : complex_vector_main_multivariable_approximation M → complex_vector_main_multivariable_approximation N := fun v l => MvPolynomial.eval v (b l)
  have normalized_cross_term : ContDiff ℂ 1 A := contDiff_pi.2 fun i => mv_poly_eval_smooth (a i)
  have h_l1_norm_height : ContDiff ℂ 1 homogeneous_approximation := contDiff_pi.2 fun l => mv_poly_eval_smooth (b l)
  have h_div_case : ContDiff ℂ 1 fun x : complex_vector_main_multivariable_approximation N => MvPolynomial.eval x h := mv_poly_eval_smooth h
  have hBA : ∀ x ∈ C.cone_set, homogeneous_approximation (A x) = MvPolynomial.eval x h • x := fun x hx => funext fun l => by
    simpa [homogeneous_approximation, A] using (hab x hx).2 l
  have h_approx_nonneg : homogeneous_approximation 0 = 0 := funext fun l => by
    have := homogeneous_poly_scaling_gaussian_integral_polynomial (hb l) 0 0
    simpa [homogeneous_approximation, zero_pow he.ne'] using this
  have h_continuous_2 : ∀ {k : ℕ}, Continuous fun v : complex_vector_main_multivariable_approximation k => squared_norm_sum_main_multivariable_approximation v := fun {k} => by
    unfold squared_norm_sum_main_multivariable_approximation; fun_prop
  set K : complex_vector_main_multivariable_approximation M → ℝ := fun v => N * ‖fderiv ℂ homogeneous_approximation v‖ ^ 2 * squared_norm_sum_main_multivariable_approximation v / squared_norm_sum_main_multivariable_approximation (homogeneous_approximation v)
  have h_approx_nonzero : homogeneous_approximation (A y) ≠ 0 := by rw [hBA y hy]; exact smul_ne_zero hhy hy.1
  have hKc : ContinuousAt K (A y) := by
    have h1 : Continuous (fderiv ℂ homogeneous_approximation) := h_l1_norm_height.continuous_fderiv one_ne_zero
    refine ContinuousAt.div ?_ (h_continuous_2.comp h_l1_norm_height.continuous).continuousAt (positive_norm_nonzero h_approx_nonzero).ne'
    exact ((continuousAt_const.mul ((continuous_norm.comp h1).pow 2).continuousAt).mul h_continuous_2.continuousAt)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ x in 𝓝 y, K (A x) ≤ K (A y) + 1 ∧ MvPolynomial.eval x h ≠ 0 := by
    have h1 : ∀ᶠ v in 𝓝 (A y), K v < K (A y) + 1 := hKc.eventually (gt_mem_nhds (lt_add_one _))
    exact (normalized_cross_term.continuous.continuousAt.eventually h1 |>.mono fun x hx => hx.le).and
      (h_div_case.continuous.continuousAt.eventually_ne hhy)
  have h_sum_nonneg_3 : ∀ {k : ℕ} (v : complex_vector_main_multivariable_approximation k), 0 ≤ squared_norm_sum_main_multivariable_approximation v := fun v => Finset.sum_nonneg fun i _ => by positivity
  have hK0 : 0 ≤ K (A y) + 1 := by
    have : 0 ≤ K (A y) := div_nonneg (mul_nonneg (by positivity) (h_sum_nonneg_3 _)) (h_sum_nonneg_3 _)
    linarith
  refine ⟨(K (A y) + 1) * (4 * nonvanishing_product_condition_index_type), ?_⟩
  filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with x ⟨hxK, hxh⟩
  intro X hX h_log_height_nonneg_2
  have mem_weighted_set : x ∈ C.cone_set := h_log_height_nonneg_2 ▸ hX.2 0 (mem_ball_self one_pos)
  have h_diff_at_5 : DifferentiableOn ℂ (fun z => A (X z)) (ball 0 1) :=
    (normalized_cross_term.differentiable one_ne_zero).comp_differentiableOn hX.1
  have norm_imag_bound : ∀ z ∈ ball (0 : ℂ) 1, A (X z) ∈ insert 0 S := fun z hz => (hab (X z) (hX.2 z hz)).1
  have log_height_nonneg_2 : A (X 0) ≠ 0 := by
    intro h0
    have h1 : homogeneous_approximation (A x) = 0 := by rw [← h_log_height_nonneg_2, h0, h_approx_nonneg]
    rw [hBA x mem_weighted_set] at h1
    exact smul_ne_zero hxh mem_weighted_set.1 h1
  obtain ⟨G, p, h_log_height_bound_6, h_log_height_3, h_min_spec, hpd, hp0, y_le_p⟩ := factor_through_set_near_zero hS h_diff_at_5 norm_imag_bound log_height_nonneg_2
  have h_differentiable_at : DifferentiableAt ℂ G 0 := h_log_height_bound_6.differentiableAt (ball_mem_nhds 0 (by norm_num))
  have diff_at_zero : DifferentiableAt ℂ X 0 := hX.1.differentiableAt (ball_mem_nhds 0 one_pos)
  have h_ga_le_as : G 0 = A x := by rw [h_min_spec, h_log_height_nonneg_2]
  have g_zero_ne_zero : G 0 ≠ 0 := h_min_spec ▸ log_height_nonneg_2
  have hF0 : homogeneous_approximation (G 0) = MvPolynomial.eval x h • x := by rw [h_ga_le_as, hBA x mem_weighted_set]
  have h_approx_nonzero_2 : homogeneous_approximation (G 0) ≠ 0 := hF0 ▸ smul_ne_zero hxh mem_weighted_set.1
  have h_exists_f : DifferentiableAt ℂ (fun z => homogeneous_approximation (G z)) 0 := (h_l1_norm_height.differentiable one_ne_zero (G 0)).comp 0 h_differentiable_at
  have h_diff_at_4 : DifferentiableAt ℂ (fun z => MvPolynomial.eval (X z) h) 0 :=
    (h_div_case.differentiable one_ne_zero (X 0)).comp 0 diff_at_zero
  have eval_x_ne_zero : MvPolynomial.eval (X 0) h ≠ 0 := h_log_height_nonneg_2 ▸ hxh
  have h_fourth_component_2 : DifferentiableAt ℂ (fun z => p z ^ e / MvPolynomial.eval (X z) h) 0 := (hpd.pow e).div h_diff_at_4 eval_x_ne_zero
  have zero_character_bounded_denominator : p 0 ^ e / MvPolynomial.eval (X 0) h ≠ 0 := by simp [hp0, eval_x_ne_zero]
  have bounded_height_bound : X =ᶠ[𝓝 0] fun z => (p z ^ e / MvPolynomial.eval (X z) h) • homogeneous_approximation (G z) := by
    filter_upwards [y_le_p, h_diff_at_4.continuousAt.eventually_ne eval_x_ne_zero, ball_mem_nhds (0 : ℂ) one_pos] with z hz h_house_bound_2 hzb
    have h1 : homogeneous_approximation (A (X z)) = MvPolynomial.eval (X z) h • X z := hBA (X z) (hX.2 z hzb)
    have h2 : homogeneous_approximation (A (X z)) = p z ^ e • homogeneous_approximation (G z) := by
      rw [hz]; funext l; simp [homogeneous_approximation, homogeneous_poly_scaling_gaussian_integral_polynomial (hb l)]
    rw [h2] at h1
    rw [div_eq_mul_inv, mul_comm, mul_smul, h1, smul_smul, inv_mul_cancel₀ h_house_bound_2, one_smul]
  have mixed_sub := inner_deriv_invariant_under_scalar_factorization hG bounded_height_bound h_fourth_component_2 zero_character_bounded_denominator h_exists_f h_approx_nonzero_2
  have second_order_expansion_identity_derivation_extension := inner_deriv_multivariate_poly_bound hG b hb h_differentiable_at g_zero_ne_zero h_approx_nonzero_2
  have step3 := deriv_bound_doubling h_last_hyp_3 h_log_height_bound_6 h_log_height_3
  have f_nonneg : 0 ≤ normalized_schur_complement (G 0) (deriv G 0) := (((hG M 0).2 (G 0) g_zero_ne_zero).2 (deriv G 0)).2.1
  calc normalized_schur_complement x (deriv X 0) = normalized_schur_complement (homogeneous_approximation (G 0)) (deriv (fun z => homogeneous_approximation (G z)) 0) := h_log_height_nonneg_2 ▸ mixed_sub
    _ ≤ K (G 0) * normalized_schur_complement (G 0) (deriv G 0) := second_order_expansion_identity_derivation_extension
    _ ≤ (K (A y) + 1) * normalized_schur_complement (G 0) (deriv G 0) := mul_le_mul_of_nonneg_right (h_ga_le_as ▸ hxK) f_nonneg
    _ ≤ (K (A y) + 1) * (4 * nonvanishing_product_condition_index_type) := mul_le_mul_of_nonneg_left step3 hK0

end bounded_height_framework.main_multivariable_approximation
