import Proofs.order_weight_cocycle_props

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Order
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

section Local
variable {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]

private def finite_product_sqrt_metric (C : structure_with_polynomial_data X 1) (π : Z → X) (s : Z → ℂ) (t : ℂ) : ℝ :=
  ∏ᶠ x ∈ C.fiber_of_p (frame_point_map t), √(fiber_norm_sum π s x)

private lemma local_factorization_of_norm (h_skew_product : order_one_dim_cover_property) (h_bilinear_bound_2 : holomorphic_lifting_property_order_weight_and_properties_3) {C : structure_with_polynomial_data X 1} {π : Z → X} {s : Z → ℂ}
    {L : X → ℝ} (hC : C.valid_branch_chart) (hP : covering_group_action G π C.Ω) (hS : growth_bound_condition_order_weight_and_properties C π s L) (hLc : ContinuousOn L C.Ω)
    {t : ℂ} (ht : t ∉ discriminant_zero_set C) :
    ∃ O : Set ℂ, IsOpen O ∧ t ∈ O ∧ ∃ (y : Fin C.max_fiber_cardinality → ℂ → X) (Φ : Fin C.max_fiber_cardinality → ℂ → lp (fun _ : G => ℂ) 2),
      (∀ i, DifferentiableOn ℂ (Φ i) O) ∧ ∀ w ∈ O, BijOn (fun i => y i w) univ (C.fiber_of_p (frame_point_map w)) ∧
        (∀ i, ‖Φ i w‖ ^ 2 = fiber_norm_sum π s (y i w)) ∧ finite_product_sqrt_metric C π s w = ∏ i, ‖Φ i w‖ := by
  obtain ⟨-, hfin, hsplit, -, h_extra_44⟩ := h_skew_product X Z G C π hC hP
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl t ht
  obtain ⟨τ, hτ, hbij⟩ := hsplit _ Metric.isOpen_ball (convex_ball t ε) hball
  have weighted_monomial_function := fun i => (h_extra_44 _ (τ i) (hτ i)).2.2.2 s L hS hLc
  choose Φ hΦ h_isometric_emb using fun i => h_bilinear_bound_2 G _ _ (weighted_monomial_function i).1
  refine ⟨_, Metric.isOpen_ball, Metric.mem_ball_self hε, fun i w => π (τ i w), Φ, hΦ, fun w hw => ?_⟩
  have hnorm : ∀ i, ‖Φ i w‖ ^ 2 = fiber_norm_sum π s (π (τ i w)) := fun i => by
    rw [((h_isometric_emb i) w hw).2, ((weighted_monomial_function i).2 w hw)]
  refine ⟨hbij w hw, hnorm, ?_⟩
  rw [finite_product_sqrt_metric, ← finprod_mem_eq_of_bijOn (f := fun i => √(fiber_norm_sum π s (π (τ i w)))) _ (hbij w hw)
    (fun i _ => rfl), finprod_mem_univ, finprod_eq_prod_of_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hnorm i, Real.sqrt_sq (norm_nonneg _)]

end Local

private lemma exp_log_inequality_bound {q u l K : ℝ} {a D : ℕ} (hq : 0 < q) (hu : 0 < u)
    (h : l ≤ a * ((D + 1) * Real.log u - Real.log q) + K) :
    q ^ a * Real.exp l ≤ Real.exp K * u ^ (a * (D + 1)) := by
  rw [← Real.exp_log (pow_pos hq a), ← Real.exp_log (pow_pos hu (a * (D + 1))), ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.log_pow, Real.log_pow]
  push_cast
  nlinarith [h]

theorem main_order_prop_theorem : order_prop_8_order_weight_and_properties_3 := by
  intro intro_hypothesis_2 h_skew_product h_bilinear_bound_2 h_extra_38 X Z G _ _ _ _ C π s L hC hP hL hS h_intro_24
  obtain ⟨⟨Q, h_log_height_nonneg_2, hQ⟩, -⟩ := h_skew_product X Z G C π hC hP
  obtain ⟨-, -, -, -, -, -, -, -, h_main_6⟩ := intro_hypothesis_2.weakly_differentiable_of_norm_bounded 1 X C hC
  obtain ⟨hLc, a, K, hK⟩ := h_main_6 L hL
  obtain ⟨C₀, hC₀⟩ := hS.2
  have hroots : ∀ t, t ∉ discriminant_zero_set C ↔ Q.eval t ≠ 0 := fun t => by simp only [discriminant_zero_set, Set.mem_ofPred_eq, hQ]
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ x ∈ C.Ω, ∀ A : Finset (π ⁻¹' {x}), ∑ z ∈ A, ‖s z‖ ^ 2 ≤ C₀ * Real.exp (L x) := by
    intro x hx A
    have h := hC₀ x hx (A.map (Function.Embedding.subtype _)) (by
      intro z hz
      obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hz
      exact w.2)
    simpa [Finset.sum_map] using h
  have hsum : ∀ x ∈ C.Ω, Summable fun z : π ⁻¹' {x} => ‖s z‖ ^ 2 :=
    fun x hx => summable_of_sum_le (fun _ => sq_nonneg _) (valuation_bound_estimate_discriminant_solution_decomposition x hx)
  have h_card_sum_bound_3 : ∀ x ∈ C.Ω, fiber_norm_sum π s x ≤ C₀ * Real.exp (L x) :=
    fun x hx => Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) (valuation_bound_estimate_discriminant_solution_decomposition x hx)
  have card_sum_pos : ∀ x ∈ C.Ω, ∀ z, π z = x → s z ≠ 0 → 0 < fiber_norm_sum π s x := fun x hx z hz hs =>
    (hsum x hx).tsum_pos (fun _ => sq_nonneg _) ⟨z, hz⟩ (by positivity)
  have card_sum_vanishes : ∀ x, (∀ z, π z = x → s z = 0) → fiber_norm_sum π s x = 0 := by
    intro x h
    have h0 : (fun z : π ⁻¹' {x} => ‖s z‖ ^ 2) = 0 := funext fun z => by simp [h z z.2]
    simp only [fiber_norm_sum, h0]
    exact tsum_zero
  have hn : ∀ t : ℂ, squared_norm_sum_main_multivariable_approximation (frame_point_map t) = ‖t‖ ^ 2 := fun t => by simp [squared_norm_sum_main_multivariable_approximation, frame_point_map]
  have key := fun t (ht : Q.eval t ≠ 0) => local_factorization_of_norm h_skew_product h_bilinear_bound_2 hC hP hS hLc ((hroots t).2 ht)
  refine (h_extra_38 Q (finite_product_sqrt_metric C π s) (a * C.max_fiber_cardinality) (a * (C.Δ.totalDegree + 1) * C.max_fiber_cardinality)
    ((|C₀| * Real.exp K) ^ C.max_fiber_cardinality) h_log_height_nonneg_2 ?_ ?_ ?_).subset ?_
  · intro t ht
    obtain ⟨O, hO, t_in_o, y, Φ, hΦ, hw⟩ := key t ht
    have h_witness_3 : O ∈ 𝓝 t := hO.mem_nhds t_in_o
    have hcont : ContinuousAt (fun w => ∏ i, ‖Φ i w‖) t :=
      (continuousOn_finsetProd _ fun i _ => (hΦ i).continuousOn.norm).continuousAt h_witness_3
    exact (hcont.congr (eventually_of_mem h_witness_3 fun w hw' => ((hw w hw').2.2).symm)).continuousWithinAt
  · intro t ht
    obtain ⟨O, hO, t_in_o, y, Φ, hΦ, hw⟩ := key t ht
    obtain ⟨hbij, hnorm, hN⟩ := hw t t_in_o
    have h_witness_3 : O ∈ 𝓝 t := hO.mem_nhds t_in_o
    refine ⟨?_, ?_, ?_⟩
    · have h_matrix_eq_2 : 0 < ‖Q.eval t‖ := norm_pos_iff.2 ht
      have hu : 0 < 1 + ‖t‖ ^ 2 := by positivity
      have house_one_le_one_house_function_and_theta_polynomials : ∀ i, ‖Q.eval t‖ ^ a * ‖Φ i t‖ ^ 2 ≤
          |C₀| * Real.exp K * (1 + ‖t‖ ^ 2) ^ (a * (C.Δ.totalDegree + 1)) := by
        intro i
        obtain ⟨hx, hpx⟩ := hbij.mapsTo (mem_univ i)
        have h_state : C.p (y i t) = frame_point_map t := hpx
        have hKx : L (y i t) ≤ a * ((C.Δ.totalDegree + 1) * Real.log (1 + ‖t‖ ^ 2) - Real.log ‖Q.eval t‖) + K := by
          have := hK (y i t) hx
          simpa only [structure_with_polynomial_data.α, h_state, hn, ← hQ] using this
        have h2 := exp_log_inequality_bound h_matrix_eq_2 hu hKx
        rw [hnorm i]
        calc ‖Q.eval t‖ ^ a * fiber_norm_sum π s (y i t) ≤ ‖Q.eval t‖ ^ a * (|C₀| * Real.exp (L (y i t))) := by
              gcongr
              exact (h_card_sum_bound_3 _ hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
          _ = |C₀| * (‖Q.eval t‖ ^ a * Real.exp (L (y i t))) := by ring
          _ ≤ |C₀| * (Real.exp K * (1 + ‖t‖ ^ 2) ^ (a * (C.Δ.totalDegree + 1))) := by gcongr
          _ = _ := by ring
      calc ‖Q.eval t‖ ^ (a * C.max_fiber_cardinality) * finite_product_sqrt_metric C π s t ^ 2 = ∏ i, (‖Q.eval t‖ ^ a * ‖Φ i t‖ ^ 2) := by
            rw [hN, Finset.prod_mul_distrib, Fin.prod_const, ← pow_mul, Finset.prod_pow]
        _ ≤ ∏ _i : Fin C.max_fiber_cardinality, (|C₀| * Real.exp K * (1 + ‖t‖ ^ 2) ^ (a * (C.Δ.totalDegree + 1))) :=
            Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => house_one_le_one_house_function_and_theta_polynomials i
        _ = _ := by rw [Fin.prod_const, mul_pow, ← pow_mul]
    · choose ℓ hℓ h_tendsto_8 using fun i => exists_dual_vector'' ℂ (Φ i t)
      refine ⟨fun w => ∏ i, ℓ i (Φ i w), ?_, ?_, ?_⟩
      · have hd : DifferentiableOn ℂ (∏ i, fun w => ℓ i (Φ i w)) O :=
          DifferentiableOn.finsetProd fun i _ => (ℓ i).differentiable.comp_differentiableOn (hΦ i)
        have he : (∏ i, fun w => ℓ i (Φ i w)) = fun w => ∏ i, ℓ i (Φ i w) := by
          ext w
          simp [Finset.prod_apply]
        exact (he ▸ hd).analyticAt h_witness_3
      · simp only [norm_prod, h_tendsto_8, hN]
        exact Finset.prod_congr rfl fun i _ => by simp
      · filter_upwards [h_witness_3] with w hw'
        rw [(hw w hw').2.2, norm_prod]
        exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ =>
          ((ℓ i).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hℓ i))
    · intro h0
      rw [hN] at h0
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h0
      have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : Φ i t = 0 := norm_eq_zero.1 hi
      obtain ⟨c, hc⟩ := ((hΦ i).differentiableAt h_witness_3).hasFDerivAt.isBigO_sub.bound
      have box_extension_bound : ∀ᶠ w in 𝓝 t, ∀ j, ‖Φ j w‖ < ‖Φ j t‖ + 1 := eventually_all.2 fun j =>
        ((hΦ j).differentiableAt h_witness_3).continuousAt.norm.eventually_lt continuousAt_const (lt_add_one _)
      refine ⟨c * ∏ j ∈ Finset.univ.erase i, (‖Φ j t‖ + 1), ?_⟩
      filter_upwards [h_witness_3, hc, box_extension_bound] with w hw' h_aeval_eq_submodule norm_sq_bound_2
      rw [kernel_preservation_bounded_height_polynomials_and_eigenform_exi, sub_zero] at h_aeval_eq_submodule
      rw [(hw w hw').2.2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      calc ‖Φ i w‖ * ∏ j ∈ Finset.univ.erase i, ‖Φ j w‖
          ≤ (c * ‖w - t‖) * ∏ j ∈ Finset.univ.erase i, (‖Φ j t‖ + 1) :=
            mul_le_mul h_aeval_eq_submodule (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => (norm_sq_bound_2 j).le)
              (Finset.prod_nonneg fun j _ => norm_nonneg _) ((norm_nonneg _).trans h_aeval_eq_submodule)
        _ = _ := by ring
  · obtain ⟨t, ht, hypothesis_2⟩ := h_intro_24
    have h_matrix_eq_2 := (hroots t).1 ht
    obtain ⟨O, hO, t_in_o, y, Φ, hΦ, hw⟩ := key t h_matrix_eq_2
    obtain ⟨hbij, hnorm, hN⟩ := hw t t_in_o
    refine ⟨t, h_matrix_eq_2, ?_⟩
    rw [hN, Finset.prod_ne_zero_iff]
    intro i _
    obtain ⟨z, hz, log_height_upper_bound_height_bounds_and_monotonicity⟩ := hypothesis_2 _ (hbij.mapsTo (mem_univ i))
    have hpos := card_sum_pos _ (hbij.mapsTo (mem_univ i)).1 z hz log_height_upper_bound_height_bounds_and_monotonicity
    rw [← hnorm i] at hpos
    intro h
    rw [h] at hpos
    simp at hpos
  · intro t ht
    simp only [Set.mem_ofPred_eq, nonvanishing_on_chart] at ht
    push Not at ht
    obtain ⟨x, hx, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := ht
    have hpx : C.p x = frame_point_map t := hx.2
    have h_matrix_eq_2 : Q.eval t ≠ 0 := by rw [hQ, ← hpx]; exact hC.2.1 x hx.1
    obtain ⟨O, hO, t_in_o, y, Φ, hΦ, hw⟩ := key t h_matrix_eq_2
    obtain ⟨hbij, hnorm, hN⟩ := hw t t_in_o
    obtain ⟨i, -, hi⟩ := hbij.surjOn hx
    have hi' : y i t = x := hi
    refine ⟨h_matrix_eq_2, ?_⟩
    rw [hN]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have h0 : fiber_norm_sum π s x = 0 := card_sum_vanishes x house_zero_eq_zero_house_function_and_theta_polynomials
    rw [← hi', ← hnorm i] at h0
    exact pow_eq_zero_iff two_ne_zero |>.1 h0

end bounded_height_framework.height_bound_conjectures_2.Order
