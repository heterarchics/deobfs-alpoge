import Proofs.order_weight_cocycle_props

noncomputable section

open Metric Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Order
open main_multivariable_approximation (complex_vector_main_multivariable_approximation)

private lemma lipschitz_bound_from_derivative {n : ℕ} {F : complex_vector_main_multivariable_approximation n → ℂ} {y z w : complex_vector_main_multivariable_approximation n} {s b : ℝ}
    (hF : DifferentiableOn ℂ F (ball y s)) (hb : ∀ x ∈ ball y s, ‖F x‖ ≤ b)
    (hz : z ∈ ball y (s / 2)) (hw : dist w z < s / 2) :
    dist (F w) (F z) ≤ 4 * b / s * dist w z := by
  rcases eq_or_ne w z with rfl | hwz
  · simp
  have hd : 0 < dist w z := dist_pos.2 hwz
  have hs : 0 < s := by
    have := dist_nonneg.trans_lt (mem_ball.1 hz)
    linarith
  set d := dist w z
  set R : ℝ := s / 2 / d
  have hR : 0 < R := div_pos (half_pos hs) hd
  have hnorm : ‖w - z‖ = d := (dist_eq_norm w z).symm
  set φ : ℂ → ℂ := fun t => F (z + t • (w - z))
  have hmem : ∀ t ∈ ball (0 : ℂ) R, z + t • (w - z) ∈ ball y s := by
    intro t ht
    rw [mem_ball, dist_zero_right] at ht
    have h1 : ‖t • (w - z)‖ < s / 2 := by
      rw [norm_smul, hnorm]
      calc ‖t‖ * d < R * d := mul_lt_mul_of_pos_right ht hd
        _ = s / 2 := div_mul_cancel₀ _ hd.ne'
    rw [mem_ball] at hz ⊢
    calc dist (z + t • (w - z)) y ≤ dist (z + t • (w - z)) z + dist z y := dist_triangle _ _ _
      _ = ‖t • (w - z)‖ + dist z y := by rw [dist_eq_norm, add_sub_cancel_left]
      _ < s / 2 + s / 2 := add_lt_add h1 hz
      _ = s := add_halves s
  have h_phi_6 : DifferentiableOn ℂ φ (ball 0 R) :=
    hF.comp ((differentiable_const _).add (differentiable_id.smul_const _)).differentiableOn hmem
  have phi_bound : φ 0 = F z := by simp [φ]
  have hφ1 : φ 1 = F w := by simp [φ]
  have hmaps : MapsTo φ (ball 0 R) (closedBall (φ 0) (2 * b)) := by
    intro t ht
    rw [mem_closedBall, phi_bound, dist_eq_norm]
    have h1 := hb _ (hmem t ht)
    have h2 := hb z (ball_subset_ball (half_le_self hs.le) hz)
    calc ‖φ t - F z‖ ≤ ‖φ t‖ + ‖F z‖ := norm_sub_le _ _
      _ ≤ 2 * b := by linarith
  have h_one_le_u_div : (1 : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right, norm_one, lt_div_iff₀ hd, one_mul]
    exact hw
  have key := Complex.dist_le_div_mul_dist_of_mapsTo_ball h_phi_6 hmaps h_one_le_u_div
  rw [phi_bound, hφ1, dist_zero_right, norm_one, mul_one] at key
  calc dist (F w) (F z) ≤ 2 * b / R := key
    _ = 4 * b / s * d := by
      simp only [R]
      field_simp
      ring

private lemma uniform_convergence_on_ball {n : ℕ} {l : Filter ℕ} [l.NeBot] {f : ℕ → complex_vector_main_multivariable_approximation n → ℂ}
    {g : complex_vector_main_multivariable_approximation n → ℂ} {y : complex_vector_main_multivariable_approximation n} {s b : ℝ}
    (hf : ∀ᶠ j in l, DifferentiableOn ℂ (f j) (ball y s) ∧ ∀ z ∈ ball y s, ‖f j z‖ ≤ b)
    (hg : ∀ z ∈ ball y s, Tendsto (fun j => f j z) l (𝓝 (g z))) :
    ∀ ε > 0, ∀ᶠ j in l, ∀ z ∈ ball y (s / 4), dist (g z) (f j z) < ε := by
  intro ε hε
  obtain ⟨j₀, -, sieve_bound⟩ := hf.exists
  by_cases hs : s ≤ 0
  · exact Eventually.of_forall fun j z hz => by
      have := dist_nonneg.trans_lt (mem_ball.1 hz)
      linarith
  replace hs : 0 < s := lt_of_not_ge hs
  have hb : 0 ≤ b := (norm_nonneg _).trans (sieve_bound y (mem_ball_self hs))
  set C : ℝ := 4 * b / s
  have hC : 0 ≤ C := div_nonneg (by linarith) hs.le
  have h_lift_preserves_pair : ∀ z ∈ ball y (s / 4), ∀ p ∈ ball y (s / 4), z ∈ ball y (s / 2) ∧ dist p z < s / 2 := by
    intro z hz p hp
    rw [mem_ball] at hz hp
    refine ⟨mem_ball.2 (by linarith), ?_⟩
    calc dist p z ≤ dist p y + dist y z := dist_triangle _ _ _
      _ = dist p y + dist z y := by rw [dist_comm y z]
      _ < s / 2 := by linarith
  have h_eventually_ball : ∀ᶠ j in l, ∀ z ∈ ball y (s / 4), ∀ p ∈ ball y (s / 4),
      dist (f j p) (f j z) ≤ C * dist p z := hf.mono fun j hj z hz p hp =>
    lipschitz_bound_from_derivative hj.1 hj.2 (h_lift_preserves_pair z hz p hp).1 (h_lift_preserves_pair z hz p hp).2
  have h_lipschitz_2 : ∀ z ∈ ball y (s / 4), ∀ p ∈ ball y (s / 4), dist (g p) (g z) ≤ C * dist p z := by
    intro z hz p hp
    have hsub : ball y (s / 4) ⊆ ball y s := ball_subset_ball (by linarith)
    exact le_of_tendsto ((hg p (hsub hp)).dist (hg z (hsub hz)))
      (h_eventually_ball.mono fun j hj => hj z hz p hp)
  set δ : ℝ := ε / (3 * (C + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have h_delta_le_c : C * δ ≤ ε / 3 := by
    calc C * δ ≤ (C + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε / 3 := by
        simp only [δ]
        field_simp
  have product_valuation_bound_relation_valuation_construction : TotallyBounded (ball y (s / 4)) :=
    (isCompact_closedBall y (s / 4)).totallyBounded.subset ball_subset_closedBall
  obtain ⟨t, height_one_spectrum_of_maximal, htf, hcover⟩ := totallyBounded_iff_subset.1 product_valuation_bound_relation_valuation_construction _ (dist_mem_uniformity hδ)
  have h_flat_inequality : ∀ᶠ j in l, ∀ p ∈ t, dist (f j p) (g p) < ε / 3 :=
    (htf.eventually_all).2 fun p hp =>
      Metric.tendsto_nhds.1 (hg p (ball_subset_ball (by linarith) (height_one_spectrum_of_maximal hp))) _ (by positivity)
  filter_upwards [h_eventually_ball, h_flat_inequality] with j differentiability_of_specific_matrix_map hjn z hz
  obtain ⟨p, hp, h_z_pow_eq⟩ := mem_iUnion₂.1 (hcover hz)
  have h_dist_lt : dist z p < δ := h_z_pow_eq
  have e1 := h_lipschitz_2 p (height_one_spectrum_of_maximal hp) z hz
  have e2 := differentiability_of_specific_matrix_map p (height_one_spectrum_of_maximal hp) z hz
  have eval_rename_sum_inr_eq_aeval_map := hjn p hp
  have bounded_rational_projection_with_lifting_main_implication_chains : C * dist z p ≤ C * δ := mul_le_mul_of_nonneg_left h_dist_lt.le hC
  calc dist (g z) (f j z) ≤ dist (g z) (g p) + dist (g p) (f j p) + dist (f j p) (f j z) :=
        dist_triangle4 _ _ _ _
    _ < C * dist z p + ε / 3 + C * dist z p := by
        rw [dist_comm (g p) (f j p), dist_comm (f j p) (f j z)]
        linarith
    _ ≤ ε := by linarith

theorem order_prop_15_main : box_condition_implies_differentiable_limit_theorem := by
  intro f_is_additive n O l f g hl hO hd hb hg
  have key : ∀ y ∈ O, ∃ r > 0, ball y r ⊆ O ∧ ∃ b : ℝ, (∀ᶠ j in l, ∀ z ∈ ball y r, ‖f j z‖ ≤ b) ∧
      ∀ ε > 0, ∀ᶠ j in l, ∀ z ∈ ball y r, dist (g z) (f j z) < ε := by
    intro y hy
    obtain ⟨s, hs, b, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := hb y hy
    obtain ⟨s', hs', aeval_in_o⟩ := Metric.isOpen_iff.1 hO y hy
    have h₀ : 0 < min s s' := lt_min hs hs'
    have hsub : ball y (min s s') ⊆ O := (ball_subset_ball (min_le_right _ _)).trans aeval_in_o
    have h_support_subset_2 : ball y (min s s') ⊆ ball y s := ball_subset_ball (min_le_left _ _)
    have h_ball_subset_3 : ball y (min s s' / 4) ⊆ ball y (min s s') := ball_subset_ball (by linarith)
    refine ⟨min s s' / 4, by positivity, h_ball_subset_3.trans hsub, b,
      homogeneous_poly_eval_bound_galois_valuation_analytic_structure.mono fun j hj z hz => hj z (h_support_subset_2 (h_ball_subset_3 hz)), ?_⟩
    exact uniform_convergence_on_ball
      (homogeneous_poly_eval_bound_galois_valuation_analytic_structure.mono fun j hj => ⟨(hd j).mono hsub, fun z hz => hj z (h_support_subset_2 hz)⟩)
      (fun z hz => hg z (hsub hz))
  refine ⟨fun y hy => ?_, ?_⟩
  · obtain ⟨r, hr, h_inv_two_real_le_one, b, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, hu⟩ := key y hy
    have hex : ∀ k : ℕ, ∃ i, (∀ z ∈ ball y r, ‖f i z‖ ≤ b) ∧
        ∀ z ∈ ball y r, dist (g z) (f i z) < 1 / ((k : ℝ) + 1) :=
      fun k => (homogeneous_poly_eval_bound_galois_valuation_analytic_structure.and (hu _ Nat.one_div_pos_of_nat)).exists
    choose i hi₁ hi₂ using hex
    obtain ⟨g', σ, hσ, h_extract, h_witness_31⟩ := (f_is_additive.pole_instance.complex_analytic_subalgebra_discriminant_fiber_algebra n (ball y r) isOpen_ball).2
      (fun k => f (i k)) (fun z hz => by
        have hsub : ball z (r - dist z y) ⊆ ball y r := ball_subset_ball' (by linarith)
        exact ⟨r - dist z y, sub_pos.2 (mem_ball.1 hz), b, Eventually.of_forall fun k =>
          ⟨(hd (i k)).mono (hsub.trans h_inv_two_real_le_one), fun w hw => hi₁ k w (hsub hw)⟩⟩)
    have heq : ∀ z ∈ ball y r, g z = g' z := by
      intro z hz
      have hlim : Tendsto (fun k => f (i k) z) atTop (𝓝 (g z)) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_)
          tendsto_one_div_add_atTop_nhds_zero_nat
        rw [dist_comm]
        exact (hi₂ k z hz).le
      exact tendsto_nhds_unique (hlim.comp hσ.tendsto_atTop) (h_witness_31.tendsto_at hz)
    have aeval_height_bound_height_valuation_bounds : g =ᶠ[𝓝 y] g' := eventually_of_mem (ball_mem_nhds y hr) heq
    exact ((h_extract.differentiableAt (ball_mem_nhds y hr)).congr_of_eventuallyEq aeval_height_bound_height_valuation_bounds).differentiableWithinAt
  · rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε y hy
    obtain ⟨r, hr, -, -, -, hu⟩ := key y hy
    exact ⟨ball y r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y hr), hu ε hε⟩

end bounded_height_framework.height_bound_conjectures_2.Order
