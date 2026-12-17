import Proofs.cone_bound_implication_chain
import Proofs.circle_average_derivative
import Proofs.quadratic_form_continuity
import Proofs.pair_smooth_curve_bounds
import Proofs.circle_average_fubini
import Proofs.circle_average_integrable

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.circle_average_estimates
open bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.smooth_approximation_tools_2.circle_average_estimates

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain

variable {N n : ℕ}

private theorem norm_star_dot_product_bound {P : ℕ} (u v : complex_vector_main_multivariable_approximation P) : ‖u ⬝ᵥ v‖ ≤ P * (‖u‖ * ‖v‖) := by
  unfold dotProduct
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖u i * v i‖ ≤ ∑ _i : Fin P, ‖u‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i) (norm_nonneg _) (norm_nonneg _)
    _ = P * (‖u‖ * ‖v‖) := by simp

private theorem near_orthonormal_implies_linear_independent {m P : ℕ} (l w v : Fin m → complex_vector_main_multivariable_approximation P) (A ε : ℝ)
    (hl : ∀ a, ‖l a‖ ≤ A) (h_matrix_identity_2 : ∀ a b, l a ⬝ᵥ w b = if a = b then 1 else 0)
    (fatou_component : ∀ b, ‖w b - v b‖ ≤ ε) (hA : 0 ≤ A) (h_j_bound_5 : m * (P * (A * ε)) ≤ 1 / 2) :
    LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have v_le_bound_expr : ∀ a, g a = ∑ b, g b * (l a ⬝ᵥ (w b - v b)) := by
    intro a
    have h1 : l a ⬝ᵥ (∑ b, g b • v b) = 0 := by rw [hg, dotProduct_zero]
    rw [dotProduct_sum] at h1
    simp only [dotProduct_smul, smul_eq_mul] at h1
    simp only [dotProduct_sub, mul_sub, Finset.sum_sub_distrib, h1, sub_zero, h_matrix_identity_2]
    simp
  have hb : ∀ a, ‖g a‖ ≤ ‖g‖ / 2 := by
    intro a
    rw [v_le_bound_expr a]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ b, ‖g b * (l a ⬝ᵥ (w b - v b))‖ ≤ ∑ _b : Fin m, ‖g‖ * (P * (A * ε)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [norm_mul]
          refine mul_le_mul (norm_le_pi_norm g b) ?_ (norm_nonneg _) (norm_nonneg _)
          refine (norm_star_dot_product_bound _ _).trans ?_
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hl a) (fatou_component b) (norm_nonneg _) hA) (Nat.cast_nonneg _)
      _ = ‖g‖ * (m * (P * (A * ε))) := by simp; ring
      _ ≤ ‖g‖ * (1 / 2) := mul_le_mul_of_nonneg_left h_j_bound_5 (norm_nonneg _)
      _ = ‖g‖ / 2 := by ring
  have hg0 : ‖g‖ ≤ ‖g‖ / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 hb
  have h_cond : ‖g‖ = 0 := le_antisymm (by linarith [norm_nonneg g]) (norm_nonneg g)
  intro a
  have := norm_le_pi_norm g a
  rw [h_cond] at this
  exact norm_le_zero_iff.1 this

private theorem pair_continuous (C : Pair N n) :
    Continuous (fun p : complex_vector_main_multivariable_approximation N × (Fin n → complex_vector_main_multivariable_approximation C.R) => C.weierstrass_triple p.1 p.2) := by
  refine continuous_pi fun b => ?_
  refine Fin.cases ?_ (fun j => ?_) b
  · simp only [Pair.weierstrass_triple, Fin.cons_zero]
    exact continuous_pi fun a => (MvPolynomial.continuous_eval _).comp continuous_fst
  · simp only [Pair.weierstrass_triple, Fin.cons_succ]
    refine continuous_pi fun l => ?_
    simp only [eval_polynomial_family]
    refine continuous_finsetSum _ fun i _ => ?_
    have h1 : Continuous fun a : complex_vector_main_multivariable_approximation N × (Fin n → complex_vector_main_multivariable_approximation C.R) => a.2 j i := by fun_prop
    exact h1.mul ((MvPolynomial.continuous_eval (C.value i l)).comp continuous_fst)

private theorem local_analytic_solution_existence_cone_bound_implication_chain (C : Pair N n) (ρ T : ℝ) (hρ : 0 < ρ) :
    ∃ s₁ > 0, s₁ ≤ ρ ∧ ∀ (X : ℂ → complex_vector_main_multivariable_approximation N) c L (V : ℂ → complex_vector_main_multivariable_approximation N) Y, C.orthonormal_frame_condition T X c L → analytic_bounded_on_unit_ball T V →
      C.cone_fibration_structure ρ T X V Y → ∀ t ∈ ball (0 : ℂ) s₁, ∀ z ∈ closedBall (0 : ℂ) 1, C.polynomial_basis_property (Y t z) (c z) := by
  set T₁ : ℝ := max T 1 with hT₁
  have h_t1_ge_one : 1 ≤ T₁ := le_max_right _ _
  have h_t1_pos_2 : 0 < T₁ := by linarith
  have t_le_max : T ≤ T₁ := le_max_left _ _
  set ε : ℝ := 1 / (2 * (((n : ℝ) + 1) * (((C.P : ℝ) + 1) * T₁))) with hε
  have h_eps_pos_2 : 0 < ε := by positivity
  have h_j_bound_5 : ((n + 1 : ℕ) : ℝ) * ((C.P : ℝ) * (T₁ * ε)) ≤ 1 / 2 := by
    have h1 : ((n + 1 : ℕ) : ℝ) * ((C.P : ℝ) * (T₁ * ε)) ≤ ((n : ℝ) + 1) * (((C.P : ℝ) + 1) * T₁) * ε := by
      push_cast
      have : (C.P : ℝ) * (T₁ * ε) ≤ ((C.P : ℝ) + 1) * T₁ * ε := by nlinarith
      nlinarith
    have h2 : ((n : ℝ) + 1) * (((C.P : ℝ) + 1) * T₁) * ε = 1 / 2 := by
      rw [hε]; field_simp
    linarith
  set S := closedBall (0 : complex_vector_main_multivariable_approximation N × (Fin n → complex_vector_main_multivariable_approximation C.R)) (T₁ + 1) with hS
  obtain ⟨δ₁, hδ₁, hU⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous (pair_continuous C).continuousOn) ε h_eps_pos_2
  set s₁ : ℝ := min (min ρ 1) (min δ₁ 1 / (3 * T₁)) with hs₁
  have s_one_pos : 0 < s₁ := lt_min (lt_min hρ one_pos) (by positivity)
  refine ⟨s₁, s_one_pos, (min_le_left _ _).trans (min_le_left _ _), ?_⟩
  intro X c L V Y hX hV hY t ht z hz
  have ht' : ‖t‖ < s₁ := by simpa using ht
  have h_sub : ‖t‖ < ρ := ht'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have height_eq_one_when_in_ring : ‖t‖ < 1 := ht'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h_delta_le_t : 3 * T₁ * ‖t‖ < min δ₁ 1 := by
    have h := ht'.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h
    linarith
  have product_valuation_bound_relation_valuation_construction : t ∈ ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff]; exact h_sub
  obtain ⟨h_w_exists, W, R, hW, hR⟩ := hY
  obtain ⟨option_equiv_eq, h_stabilizes_eventually, -⟩ := hR t product_valuation_bound_relation_valuation_construction
  have h_xc_apply : ‖X z‖ ≤ T₁ := (hX.2.1.2.1 z hz).trans t_le_max
  have hcz : ‖c z‖ ≤ T₁ := (hX.2.2.1.2.1 z hz).trans t_le_max
  have h_norm_bound_3 : ‖V z‖ ≤ T₁ := (hV.2.1 z hz).trans t_le_max
  have h_final_5 : ‖W z‖ ≤ T₁ := (hW.2.1 z hz).trans t_le_max
  have h_witness_19 : ‖R t z‖ ≤ T₁ := (option_equiv_eq.2.1 z hz).trans t_le_max
  have hdiff : ‖Y t z - X z‖ ≤ 3 * T₁ * ‖t‖ := by
    rw [h_stabilizes_eventually z hz]
    have heq : X z + t • V z + t ^ 2 • W z + t ^ 3 • R t z - X z = t • V z + t ^ 2 • W z + t ^ 3 • R t z := by
      abel
    rw [heq]
    have h0 : 0 ≤ ‖t‖ := norm_nonneg _
    have h2 : ‖t‖ ^ 2 ≤ ‖t‖ := by nlinarith
    have h3 : ‖t‖ ^ 3 ≤ ‖t‖ := by nlinarith
    calc ‖t • V z + t ^ 2 • W z + t ^ 3 • R t z‖ ≤ ‖t‖ * T₁ + ‖t‖ ^ 2 * T₁ + ‖t‖ ^ 3 * T₁ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
          · rw [norm_smul]; exact mul_le_mul_of_nonneg_left h_norm_bound_3 h0
          · rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left h_final_5 (by positivity)
          · rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left h_witness_19 (by positivity)
      _ ≤ 3 * T₁ * ‖t‖ := by nlinarith
  have moller_column_decomposition : ‖Y t z - X z‖ < δ₁ := by linarith [min_le_left δ₁ 1]
  have modular_difference_expression_derivative : ‖Y t z - X z‖ < 1 := by linarith [min_le_right δ₁ 1]
  have h_pair_in_s_3 : (X z, c z) ∈ S := by
    rw [hS, mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le (by linarith) (by linarith)
  have h_pair_in_s : (Y t z, c z) ∈ S := by
    rw [hS, mem_closedBall, dist_zero_right, Prod.norm_def]
    refine max_le ?_ (by linarith)
    have := norm_le_insert' (Y t z) (X z)
    linarith
  have hdist : dist (X z, c z) (Y t z, c z) < δ₁ := by
    rw [Prod.dist_eq, dist_self, dist_eq_norm, norm_sub_rev]
    exact max_lt moller_column_decomposition hδ₁
  have h_approx_bound_7 := hU _ h_pair_in_s_3 _ h_pair_in_s hdist
  rw [dist_eq_norm] at h_approx_bound_7
  refine ⟨(h_w_exists t product_valuation_bound_relation_valuation_construction z hz).2, ?_⟩
  refine near_orthonormal_implies_linear_independent (L z) (C.weierstrass_triple (X z) (c z)) (C.weierstrass_triple (Y t z) (c z)) T₁ ε
    (fun a => (norm_le_pi_norm (L z) a).trans ((hX.2.2.2.2.1 z hz).trans t_le_max)) (hX.1 z hz).2
    (fun b => ?_) h_t1_pos_2.le h_j_bound_5
  have := norm_le_pi_norm (C.weierstrass_triple (X z) (c z) - C.weierstrass_triple (Y t z) (c z)) b
  rw [Pi.sub_apply] at this
  exact this.trans h_approx_bound_7.le

private theorem pair_quadratic_form_scaling (C : kahler_pair N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ) (y V : complex_vector_main_multivariable_approximation N) (r : ℝ) :
    C.submodule_x δ φ y (r • V) = r ^ 2 * C.submodule_x δ φ y V := by
  unfold kahler_pair.submodule_x
  rw [quadratic_form_homogeneity_continuity.quadratic_form_matrix_scalar_mult, quadratic_form_homogeneity_continuity.bilinear_form_scalar_homogeneity_quadratic_form_homogeneity_continuity, quadratic_form_homogeneity_continuity.general_quadratic_scaling]
  ring

theorem trivial_base_case_proposition : circle_average_estimates := by
  intro hG bound_result orbit_separation h_norm_bound_5 N n C δ φ ρ T hφ hρ η hη
  obtain ⟨ρ₁, h_psi_prop_4, scaled_transcendence, scaled_transcendence_basis⟩ := local_analytic_solution_existence_cone_bound_implication_chain C.toPair ρ T hρ
  obtain ⟨s₀, hs₀, group_convolution_form⟩ := pair_norm_continuity_bounds.pair_derivative_approx h_norm_bound_5 C δ φ ρ T hφ hρ η hη
  have h_final_bound_3 := (h_norm_bound_5 N n C δ φ hφ).2.2.2
  have h_inner_inequality := (h_norm_bound_5 N n C δ φ hφ).2.2.1
  filter_upwards [Ioo_mem_nhdsGT (lt_min h_psi_prop_4 hs₀)] with s hs
  intro X c L V Y hX hV hY
  have hs0 : 0 < s := hs.1
  have h_s_lt_rho : s < ρ₁ := hs.2.trans_le (min_le_left _ _)
  have h_s_le_s0 : s < s₀ := hs.2.trans_le (min_le_right _ _)
  have hb := scaled_transcendence_basis X c L V Y hX hV hY
  have ball_subset_4 : ball (0 : ℂ) ρ₁ ⊆ ball (0 : ℂ) ρ := ball_subset_ball scaled_transcendence
  obtain ⟨W, R, -, h_evals_vanish⟩ := hY.2
  have h_w_exists : ∀ t ∈ ball (0 : ℂ) ρ₁, ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) :=
    fun t ht z hz => (hY.1 t (ball_subset_4 ht) z hz).1
  have log_height_nonneg_5 : ∀ t ∈ ball (0 : ℂ) ρ₁, Y t 0 = X 0 := fun t ht => (h_evals_vanish t (ball_subset_4 ht)).2.2.1
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ₁ := mem_ball_self h_psi_prop_4
  have hYX : ∀ z ∈ closedBall (0 : ℂ) 1, Y 0 z = X z := fun z hz => by
    simpa using (h_evals_vanish 0 (ball_subset_4 h0)).2.1 z hz
  have hcan : AnalyticOnNhd ℂ c (closedBall 0 1) := hX.2.2.1.1
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ → ℝ, P = fun t z => C.weighted_log_potential δ φ (Y t z) (c z) := ⟨_, rfl⟩
  have hchar : ∀ t ∈ ball (0 : ℂ) ρ₁, C.weighted_log_integral δ φ (Y t) =
      Real.circleAverage (P t) 0 1 - C.weighted_log_potential δ φ (X 0) (c 0) := by
    intro t ht
    subst hP
    rw [h_final_bound_3 (Y t) c (fun z hz => (h_w_exists t ht z hz).comp (analyticAt_const.prod analyticAt_id)) hcan
      (fun z hz => hb t ht z hz), log_height_nonneg_5 t ht]
  have h_weighted_log_eq : C.weighted_log_integral δ φ X = Real.circleAverage (P 0) 0 1 - C.weighted_log_potential δ φ (X 0) (c 0) := by
    subst hP
    rw [h_final_bound_3 X c hX.2.1.1 hcan (fun z hz => by rw [← hYX z hz]; exact hb 0 h0 z hz)]
    congr 1
    apply Real.circleAverage_congr_sphere
    intro z hz
    rw [abs_one] at hz
    simp only [hYX z (sphere_subset_closedBall hz)]
  have h_ball_sphere_product : ∀ p ∈ closedBall (0 : ℂ) s ×ˢ sphere (0 : ℂ) 1, p.1 ∈ ball (0 : ℂ) ρ₁ ∧ p.2 ∈ closedBall (0 : ℂ) 1 :=
    fun p hp => ⟨closedBall_subset_ball h_s_lt_rho hp.1, sphere_subset_closedBall hp.2⟩
  have hPc : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (closedBall (0 : ℂ) s ×ˢ sphere (0 : ℂ) 1) := by
    subst hP
    exact pair_norm_continuity_bounds.pair_continuous_on bound_result C.toPair δ φ hφ _ Y c
      (fun p hp => (h_w_exists p.1 (h_ball_sphere_product p hp).1 p.2 (h_ball_sphere_product p hp).2).continuousAt.continuousWithinAt)
      (fun p hp => ((hcan p.2 (h_ball_sphere_product p hp).2).continuousAt.comp continuous_snd.continuousAt).continuousWithinAt)
      (fun p hp => hb p.1 (h_ball_sphere_product p hp).1 p.2 (h_ball_sphere_product p hp).2)
  have habs : |s| = s := abs_of_pos hs0
  have h_continuous_10 : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (sphere (0 : ℂ) |s| ×ˢ sphere (0 : ℂ) 1) :=
    hPc.mono (prod_mono (by rw [habs]; exact sphere_subset_closedBall) le_rfl)
  obtain ⟨hint, hswap⟩ := circle_average_fubini_2.circle_average_fubini P s h_continuous_10
  have circle_integrable := circle_average_integrability.circle_integrable_from_continuous_on P s h_continuous_10
  have continuous_on_sphere : ContinuousOn (P 0) (sphere (0 : ℂ) 1) :=
    hPc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => ⟨mem_closedBall_self hs0.le, hz⟩)
  have h_cone_continuous := pair_norm_continuity_bounds.pair_continuous_on_sphere h_norm_bound_5 C δ φ T hφ X c L V hX hV
  have hK : EqOn (fun t => C.weighted_log_integral δ φ (Y t))
      (fun t => Real.circleAverage (P t) 0 1 - C.weighted_log_potential δ φ (X 0) (c 0)) (sphere (0 : ℂ) |s|) := by
    intro t ht
    rw [habs] at ht
    exact hchar t (sphere_subset_ball h_s_lt_rho ht)
  have all_integral : CircleIntegrable (fun t => Real.circleAverage (P t) 0 1 - C.weighted_log_potential δ φ (X 0) (c 0)) 0 s :=
    hint.sub (circleIntegrable_const _ _ _)
  refine ⟨(circleIntegrable_congr hK).2 all_integral, ?_⟩
  have existence_special_eigenvector : ∀ z ∈ sphere (0 : ℂ) |1|, Real.circleAverage (fun t => P t z) 0 s ≤
      P 0 z + s ^ 2 * (C.submodule_x δ φ (X z) (V z) + η) := by
    intro z hz
    subst hP
    rw [abs_one] at hz
    have coeff_complex_height_bound : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have hmem : ∀ u ∈ closedBall (0 : ℂ) 1, (s : ℂ) * u ∈ ball (0 : ℂ) ρ₁ := by
      intro u hu
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, habs]
      rw [mem_closedBall_zero_iff] at hu
      nlinarith
    have hopen : IsOpen {u : ℂ | (s : ℂ) * u ∈ ball (0 : ℂ) ρ₁} :=
      isOpen_ball.preimage (continuous_const.mul continuous_id)
    have h_linear_map_3 : ∀ u : ℂ, AnalyticAt ℂ (fun u : ℂ => ((s : ℂ) * u, z)) u := fun u => by fun_prop
    have h_det_is_unit : ∀ u ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun u => Y ((s : ℂ) * u) z) u := fun u hu =>
      AnalyticAt.comp (g := fun p : ℂ × ℂ => Y p.1 p.2) (f := fun u : ℂ => ((s : ℂ) * u, z))
        (h_w_exists _ (hmem u hu) z coeff_complex_height_bound) (h_linear_map_3 u)
    have hbu : ∀ u ∈ closedBall (0 : ℂ) 1, ∀ᶠ v in 𝓝 u, C.polynomial_basis_property (Y ((s : ℂ) * v) z) ((fun _ : ℂ => c z) v) :=
      fun u hu => Filter.eventually_of_mem (hopen.mem_nhds (hmem u hu)) fun v fatou_component => hb _ fatou_component z coeff_complex_height_bound
    have left_kernel_of_one_minus_eps := circle_average_bound_2.circle_average_bound hG (fun u => C.weighted_log_potential δ φ (Y ((s : ℂ) * u) z) (c z))
      (s ^ 2 * (C.submodule_x δ φ (X z) (V z) + η))
      (fun u hu => (h_inner_inequality _ (fun _ => c z) u (h_det_is_unit u hu) analyticAt_const (hbu u hu)).1) (by
        intro u hu
        have hu' : u ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hu
        rw [(h_inner_inequality _ (fun _ => c z) u (h_det_is_unit u hu') analyticAt_const (hbu u hu')).2]
        have hd : deriv (fun u => Y ((s : ℂ) * u) z) u = (s : ℂ) • deriv (fun t => Y t z) ((s : ℂ) * u) :=
          deriv_comp_mul_left (f := fun t => Y t z) (c := (s : ℂ)) (x := u)
        rw [hd, Complex.coe_smul, pair_quadratic_form_scaling]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
        apply group_convolution_form X c L V Y hX hV hY _ _ z hz
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, habs]
        rw [mem_ball_zero_iff] at hu
        nlinarith)
    rw [Real.circleAverage_eq_circleAverage_zero_one]
    simp only [mul_zero, add_zero] at left_kernel_of_one_minus_eps ⊢
    linarith
  have circle_integrable_3 : CircleIntegrable (fun z => P 0 z + s ^ 2 * (C.submodule_x δ φ (X z) (V z) + η)) 0 1 :=
    (continuous_on_sphere.add (continuousOn_const.mul (h_cone_continuous.add continuousOn_const))).circleIntegrable zero_le_one
  have hmono := Real.circleAverage_mono circle_integrable circle_integrable_3 existence_special_eigenvector
  have hsplit : Real.circleAverage (fun z => P 0 z + s ^ 2 * (C.submodule_x δ φ (X z) (V z) + η)) 0 1 =
      Real.circleAverage (P 0) 0 1 + s ^ 2 * (Real.circleAverage (fun z => C.submodule_x δ φ (X z) (V z)) 0 1 + η) := by
    have hf1 : CircleIntegrable (P 0) 0 1 := continuous_on_sphere.circleIntegrable zero_le_one
    have hf2 : CircleIntegrable (fun z => C.submodule_x δ φ (X z) (V z)) 0 1 := h_cone_continuous.circleIntegrable zero_le_one
    rw [Real.circleAverage_fun_add (f₂ := fun z => s ^ 2 * (C.submodule_x δ φ (X z) (V z) + η)) hf1
      ((continuousOn_const.mul (h_cone_continuous.add continuousOn_const)).circleIntegrable zero_le_one)]
    congr 1
    have e : (fun z => s ^ 2 * (C.submodule_x δ φ (X z) (V z) + η)) = fun z => s ^ 2 • (C.submodule_x δ φ (X z) (V z) + η) := rfl
    rw [e, Real.circleAverage_fun_smul, Real.circleAverage_fun_add hf2 (circleIntegrable_const η 0 1),
      Real.circleAverage_const, smul_eq_mul]
  rw [Real.circleAverage_congr_sphere hK, Real.circleAverage_fun_sub hint (circleIntegrable_const _ _ _),
    Real.circleAverage_const, hswap, h_weighted_log_eq]
  linarith

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain
