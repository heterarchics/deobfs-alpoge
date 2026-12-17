import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace bounded_height_framework_2.main_multivariable_approximation.smooth_approximation_tools_2.circle_average_estimates.dot_product_cone_analyticity

open bounded_height_framework_2.main_multivariable_approximation

variable {N n : ℕ}

private def dot_product_as_continuous_linear_map (l : complex_vector_main_multivariable_approximation N) : complex_vector_main_multivariable_approximation N →L[ℂ] ℂ := ∑ i, l i • ContinuousLinearMap.proj i

private lemma dot_product_clm_apply_dot_product_cone_analyticity (l w : complex_vector_main_multivariable_approximation N) : dot_product_as_continuous_linear_map l w = l ⬝ᵥ w := by
  simp [dot_product_as_continuous_linear_map, dotProduct]

private lemma mv_poly_has_fderiv (P : MvPolynomial (Fin N) ℂ) (y : complex_vector_main_multivariable_approximation N) :
    HasFDerivAt (fun x : complex_vector_main_multivariable_approximation N => MvPolynomial.eval x P) (dot_product_as_continuous_linear_map (braid_vector P y)) y := by
  induction P using MvPolynomial.induction_on generalizing y with
  | C a =>
    have : dot_product_as_continuous_linear_map (braid_vector (MvPolynomial.C a) y) = 0 := by
      ext w; simp [dot_product_clm_apply_dot_product_cone_analyticity, braid_vector, dotProduct]
    simpa [this] using hasFDerivAt_const a y
  | add p q hp hq =>
    convert (hp y).add (hq y) using 1
    · funext x; simp
    · ext w; simp [dot_product_clm_apply_dot_product_cone_analyticity, braid_vector, dotProduct, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h2 : HasFDerivAt (fun x : complex_vector_main_multivariable_approximation N => x i) (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i) y :=
      hasFDerivAt_apply i y
    convert (hp y).mul h2 using 1
    · funext x; simp
    · ext w
      simp [dot_product_clm_apply_dot_product_cone_analyticity, braid_vector, dotProduct, MvPolynomial.pderiv_X, Pi.single_apply, mul_comm]
      simp only [apply_ite (MvPolynomial.eval y), map_zero, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring

private lemma cone_tangent_direction {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] (C : Cone N n)
    {f : G → complex_vector_main_multivariable_approximation N} {f' : G →L[ℂ] complex_vector_main_multivariable_approximation N} {w : G} (hf : HasFDerivAt f f' w)
    (h_cone_admissibility : ∀ᶠ w' in 𝓝 w, f w' ∈ C.matrix_factorization_consequence) (e : G) : C.busemann_retraction_structure (f w) (f' e) := by
  intro j
  have h1 : HasFDerivAt (fun w' => MvPolynomial.eval (f w') (C.eqn j))
      ((dot_product_as_continuous_linear_map (braid_vector (C.eqn j) (f w))).comp f') w := (mv_poly_has_fderiv _ _).comp w hf
  have h0 : HasFDerivAt (fun w' => MvPolynomial.eval (f w') (C.eqn j)) (0 : G →L[ℂ] ℂ) w := by
    apply (hasFDerivAt_const (0 : ℂ) w).congr_of_eventuallyEq
    filter_upwards [h_cone_admissibility] with w' hw' using hw'.2 j
  have := congrArg (fun A : G →L[ℂ] ℂ => A e) (h1.unique h0)
  simpa [dot_product_clm_apply_dot_product_cone_analyticity] using this

private lemma linear_constraint_derivative {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : G → complex_vector_main_multivariable_approximation N} {f' : G →L[ℂ] complex_vector_main_multivariable_approximation N} {w : G} (hf : HasFDerivAt f f' w) (l : complex_vector_main_multivariable_approximation N)
    (μ : G →L[ℂ] ℂ) (k : ℂ) (h : ∀ᶠ w' in 𝓝 w, l ⬝ᵥ f w' = μ w' + k) (e : G) : l ⬝ᵥ f' e = μ e := by
  have h1 : HasFDerivAt (fun w' => l ⬝ᵥ f w') ((dot_product_as_continuous_linear_map l).comp f') w := by
    convert (dot_product_as_continuous_linear_map l).hasFDerivAt.comp w hf using 1
    funext w'; simp [dot_product_clm_apply_dot_product_cone_analyticity]
  have h2 : HasFDerivAt (fun w' => l ⬝ᵥ f w') μ w :=
    (μ.hasFDerivAt.add_const k).congr_of_eventuallyEq h
  have := congrArg (fun A : G →L[ℂ] ℂ => A e) (h1.unique h2)
  simpa [dot_product_clm_apply_dot_product_cone_analyticity] using this

private lemma cone_scaling (orbit_separation : homogeneous_fiber_properties) (C : Cone N n) {p : complex_vector_main_multivariable_approximation N} {D : Fin (n + 1) → complex_vector_main_multivariable_approximation N}
    (h : C.matrix_submodule_retraction p D) {c : ℂ} (hc : c ≠ 0) : C.matrix_submodule_retraction (c • p) (c • D) := by
  obtain ⟨hp, htan, hli⟩ := h
  have hs := ((orbit_separation N n C).2.2 p hp).1 c hc
  refine ⟨hs.1, fun a => ?_, ?_⟩
  · intro j
    have := hs.2 (D a) (htan a) j
    simp [dotProduct_smul, this]
  · rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg b
    have := hli (fun b => g b * c) (by simpa [mul_smul] using hg) b
    exact (mul_eq_zero.mp this).resolve_right hc

private lemma norm_star_dot_product_bound (l w : complex_vector_main_multivariable_approximation N) : ‖l ⬝ᵥ w‖ ≤ N * ‖l‖ * ‖w‖ := by
  calc ‖l ⬝ᵥ w‖ ≤ ∑ i, ‖l i * w i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, ‖l‖ * ‖w‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm l i) (norm_le_pi_norm w i) (norm_nonneg _) (norm_nonneg _)
    _ = N * ‖l‖ * ‖w‖ := by simp [mul_assoc]

private lemma dot_product_analytic {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] {f g : G → complex_vector_main_multivariable_approximation N}
    {x : G} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) : AnalyticAt ℂ (fun p => f p ⬝ᵥ g p) x := by
  have e : (fun p => f p ⬝ᵥ g p) = ∑ i : Fin N, fun p => f p i * g p i := by
    funext p; simp [dotProduct]
  rw [e]
  refine Finset.analyticAt_sum (𝕜 := ℂ) _ fun i _ => ?_
  have hp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt
  exact ((hp _).comp hf).mul ((hp _).comp hg)

private def embed_n_to_n_plus_one : complex_vector_main_multivariable_approximation n →L[ℂ] complex_vector_main_multivariable_approximation (n + 1) :=
  ContinuousLinearMap.pi fun a => Fin.cases (motive := fun _ => complex_vector_main_multivariable_approximation n →L[ℂ] ℂ) 0
    (fun j => ContinuousLinearMap.proj j) a

private lemma shift_zero_eq_zero_dot_product_cone_analyticity (w : complex_vector_main_multivariable_approximation n) : embed_n_to_n_plus_one w 0 = 0 := by simp [embed_n_to_n_plus_one]

private lemma shift_succ_eq_apply_dot_product_cone_analyticity (w : complex_vector_main_multivariable_approximation n) (j : Fin n) : embed_n_to_n_plus_one w j.succ = w j := by simp [embed_n_to_n_plus_one]

private lemma shift_norm_le (w : complex_vector_main_multivariable_approximation n) : ‖embed_n_to_n_plus_one w‖ ≤ ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun a => ?_
  cases a using Fin.cases with
  | zero => simp [shift_zero_eq_zero_dot_product_cone_analyticity]
  | succ j => rw [shift_succ_eq_apply_dot_product_cone_analyticity]; exact norm_le_pi_norm w j

private lemma hasFDeriv_comp_with {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {E : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) × complex_vector_main_multivariable_approximation (n + 1) → complex_vector_main_multivariable_approximation N} {y : complex_vector_main_multivariable_approximation N} {L : Fin (n + 1) → complex_vector_main_multivariable_approximation N}
    (ι : G →L[ℂ] complex_vector_main_multivariable_approximation (n + 1)) {w : G} (hE : DifferentiableAt ℂ E (y, L, ι w)) :
    HasFDerivAt (fun w' => E (y, L, ι w'))
      ((fderiv ℂ E (y, L, ι w)).comp ((0 : G →L[ℂ] complex_vector_main_multivariable_approximation N).prod ((0 : G →L[ℂ] (Fin (n + 1) → complex_vector_main_multivariable_approximation N)).prod ι)))
      w :=
  hE.hasFDerivAt.comp w (HasFDerivAt.prodMk (hasFDerivAt_const y w)
    (HasFDerivAt.prodMk (hasFDerivAt_const L w) ι.hasFDerivAt))

private lemma cone_membership_via_fderiv (C : Cone N n) {h_radius_2 : ℝ}
    {E : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) × complex_vector_main_multivariable_approximation (n + 1) → complex_vector_main_multivariable_approximation N} {y : complex_vector_main_multivariable_approximation N} {L : Fin (n + 1) → complex_vector_main_multivariable_approximation N}
    (hE : ∀ v ∈ closedBall (0 : complex_vector_main_multivariable_approximation (n + 1)) h_radius_2, AnalyticAt ℂ E (y, L, v) ∧ E (y, L, v) ∈ C.matrix_factorization_consequence ∧
      ∀ a, L a ⬝ᵥ (E (y, L, v) - y) = v a)
    {v : complex_vector_main_multivariable_approximation (n + 1)} (ratio_le_sum_cross : v ∈ ball (0 : complex_vector_main_multivariable_approximation (n + 1)) h_radius_2) :
    C.matrix_submodule_retraction (E (y, L, v)) (fun a => fderiv ℂ E (y, L, v) (0, 0, Pi.single a 1)) := by
  have hd := hasFDeriv_comp_with (G := complex_vector_main_multivariable_approximation (n + 1)) (ContinuousLinearMap.id ℂ _)
    (hE v (ball_subset_closedBall ratio_le_sum_cross)).1.differentiableAt
  have box_extension_bound : ∀ᶠ v' in 𝓝 v, v' ∈ closedBall (0 : complex_vector_main_multivariable_approximation (n + 1)) h_radius_2 :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds ratio_le_sum_cross) ball_subset_closedBall
  have h_matrix_identity_2 : ∀ a b, L a ⬝ᵥ fderiv ℂ E (y, L, v) (0, 0, Pi.single b 1) = if a = b then 1 else 0 := by
    intro a b
    have := linear_constraint_derivative hd (L a) (ContinuousLinearMap.proj a) (L a ⬝ᵥ y)
      (box_extension_bound.mono fun v' hv' => by
        have := (hE v' hv').2.2 a
        rw [dotProduct_sub] at this
        simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.proj_apply]
        linear_combination this) (Pi.single b 1)
    simpa [Pi.single_apply] using this
  refine ⟨(hE v (ball_subset_closedBall ratio_le_sum_cross)).2.1, fun a => ?_, ?_⟩
  · have := cone_tangent_direction C hd (box_extension_bound.mono fun v' hv' => (hE v' hv').2.1) (Pi.single a 1)
    simpa using this
  · rw [Fintype.linearIndependent_iff]
    intro g hg a
    have := congrArg (dot_product_as_continuous_linear_map (L a)) hg
    simpa [map_sum, dot_product_clm_apply_dot_product_cone_analyticity, h_matrix_identity_2] using this

theorem local_analytic_cone_factorization (orbit_separation : homogeneous_fiber_properties) (h_module_ext : refined_local_solution_data) (C : Cone N n) (ρ T : ℝ) (hρ : 0 < ρ) :
    ∃ ρ₁ > 0, ρ₁ ≤ ρ ∧ ∀ (X : ℂ → complex_vector_main_multivariable_approximation N) B L (V : ℂ → complex_vector_main_multivariable_approximation N) Y, C.bounded_orthonormal_frame T X B L → analytic_bounded_on_unit_ball T V →
      C.good_family_structure ρ T X V Y → ∃ F : ℂ → ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N, ∀ t ∈ ball (0 : ℂ) ρ₁,
        (∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun p : ℂ × ℂ => F p.1 p.2) (t, z) ∧
          C.matrix_submodule_retraction (Y t z) (F t z)) ∧ F t 0 = F 0 0 := by
  obtain ⟨h_radius_2, h_teichmuller_mem, E, hE⟩ := h_module_ext N n C (T + N * T + 1)
  set K : ℝ := (N + 1) * (|T| + 1) * ((|T| + 1) * (1 + ρ + ρ ^ 2)) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨min ρ (min (1 / (2 * K)) (h_radius_2 / (4 * K))), by positivity, min_le_left _ _, ?_⟩
  intro X B L V Y hX hV hY
  set ρ₁ := min ρ (min (1 / (2 * K)) (h_radius_2 / (4 * K))) with h_psi_prop_3
  have rho_pos_3 : 0 < ρ₁ := by positivity
  have hsub : ball (0 : ℂ) ρ₁ ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
  obtain ⟨hfr, h_witness_94, h_extra_bound_3, h_good_structure_bound⟩ := hX
  obtain ⟨h_w_exists, W, R, hW, hR⟩ := hY
  have hT : 0 ≤ T := le_trans (norm_nonneg _) (hV.2.1 0 (mem_closedBall_self zero_le_one))
  have h_meet_step : (0 : ℝ) ≤ N * T := mul_nonneg (Nat.cast_nonneg _) hT
  have h_matrix_identity_2 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ a, L z a ⬝ᵥ X z = if a = 0 then 1 else 0 := by
    intro z hz a
    simpa using (hfr z hz).2 a 0
  have h_analytic_on_ball_2 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ a, ‖L z a‖ ≤ T := fun z hz a =>
    le_trans (norm_le_pi_norm (L z) a) (h_good_structure_bound.2.1 z hz)
  have h_norm_lower_bound : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ N * T * ‖X z‖ := by
    intro z hz
    have h1 := norm_star_dot_product_bound (L z 0) (X z)
    rw [h_matrix_identity_2 z hz 0] at h1
    simp only [↓reduceIte, norm_one] at h1
    calc (1 : ℝ) ≤ N * ‖L z 0‖ * ‖X z‖ := h1
      _ ≤ N * T * ‖X z‖ := by gcongr; exact h_analytic_on_ball_2 z hz 0
  have eventually_near_zero : ∀ z ∈ closedBall (0 : ℂ) 1, E (X z, L z, 0) = X z ∧ ∀ v ∈ closedBall (0 : complex_vector_main_multivariable_approximation (n + 1)) h_radius_2,
      AnalyticAt ℂ E (X z, L z, v) ∧ E (X z, L z, v) ∈ C.matrix_factorization_consequence ∧ ∀ a, L z a ⬝ᵥ (E (X z, L z, v) - X z) = v a := by
    intro z hz
    have h_xc_apply : ‖X z‖ ≤ T := h_witness_94.2.1 z hz
    refine hE (X z) (Fin.cons (X z) (B z)) (L z) (hfr z hz).1 (by linarith)
      (by nlinarith [norm_nonneg (X z), h_norm_lower_bound z hz]) ?_ (by linarith [h_good_structure_bound.2.1 z hz]) (hfr z hz).2
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun a => ?_
    cases a using Fin.cases with
    | zero => simp only [Fin.cons_zero]; linarith
    | succ j =>
      simp only [Fin.cons_succ]
      linarith [norm_le_pi_norm (B z) j, h_extra_bound_3.2.1 z hz]
  have hYX : ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖Y t z - X z‖ ≤ ‖t‖ * (T * (1 + ρ + ρ ^ 2)) := by
    intro t ht z hz
    have ht' : ‖t‖ < ρ := by simpa using ht
    rw [(hR t ht).2.1 z hz]
    have e1 : ‖t • V z‖ ≤ ‖t‖ * T := by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hV.2.1 z hz) (norm_nonneg _)
    have e2 : ‖t ^ 2 • W z‖ ≤ ‖t‖ ^ 2 * T := by
      rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left (hW.2.1 z hz) (by positivity)
    have phi_preserves_sum_condition : ‖t ^ 3 • R t z‖ ≤ ‖t‖ ^ 3 * T := by
      rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left ((hR t ht).1.2.1 z hz) (by positivity)
    have e : X z + t • V z + t ^ 2 • W z + t ^ 3 • R t z - X z = t • V z + t ^ 2 • W z + t ^ 3 • R t z := by abel
    rw [e]
    have h0 := norm_nonneg t
    have h1 : ‖t‖ ^ 2 ≤ ‖t‖ * ρ := by nlinarith
    have hsq : ‖t‖ ^ 2 ≤ ρ ^ 2 := by nlinarith
    have h2 : ‖t‖ ^ 3 ≤ ‖t‖ * ρ ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hsq h0]
    calc _ ≤ ‖t • V z‖ + ‖t ^ 2 • W z‖ + ‖t ^ 3 • R t z‖ := norm_add₃_le
      _ ≤ ‖t‖ * T + ‖t‖ ^ 2 * T + ‖t‖ ^ 3 * T := by linarith
      _ ≤ ‖t‖ * (T * (1 + ρ + ρ ^ 2)) := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hT, mul_le_mul_of_nonneg_right h2 hT]
  obtain ⟨c, hc⟩ : ∃ c : ℂ → ℂ → ℂ, ∀ t z, c t z = L z 0 ⬝ᵥ Y t z := ⟨_, fun _ _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℂ → ℂ → complex_vector_main_multivariable_approximation n, ∀ t z j, u t z j = L z j.succ ⬝ᵥ Y t z / c t z :=
    ⟨fun t z j => L z j.succ ⬝ᵥ Y t z / c t z, fun _ _ _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N, ∀ t z,
      F t z = c t z • fun a => fderiv ℂ E (X z, L z, embed_n_to_n_plus_one (u t z)) (0, 0, Pi.single a 1) :=
    ⟨_, fun _ _ => rfl⟩
  have cone_satisfaction_2 : ∀ t ∈ ball (0 : ℂ) ρ₁, ∀ z ∈ closedBall (0 : ℂ) 1,
      c t z ≠ 0 ∧ embed_n_to_n_plus_one (u t z) ∈ ball (0 : complex_vector_main_multivariable_approximation (n + 1)) h_radius_2 := by
    intro t ht z hz
    have ht' : ‖t‖ < ρ₁ := by simpa using ht
    have h1 : ‖t‖ < 1 / (2 * K) := lt_of_lt_of_le ht' (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2 : ‖t‖ < h_radius_2 / (4 * K) := lt_of_lt_of_le ht' (le_trans (min_le_right _ _) (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at h1 h2
    have h_theta_6 : ∀ a, ‖L z a ⬝ᵥ (Y t z - X z)‖ ≤ K * ‖t‖ := by
      intro a
      have hq : 0 ≤ 1 + ρ + ρ ^ 2 := by positivity
      have key : (N : ℝ) * T * T ≤ (N + 1) * (T + 1) * (T + 1) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) hT, sq_nonneg T]
      calc _ ≤ N * ‖L z a‖ * ‖Y t z - X z‖ := norm_star_dot_product_bound _ _
        _ ≤ N * T * (‖t‖ * (T * (1 + ρ + ρ ^ 2))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (h_analytic_on_ball_2 z hz a) (Nat.cast_nonneg _)) (hYX t (hsub ht) z hz)
            (norm_nonneg _) h_meet_step
        _ = ‖t‖ * (1 + ρ + ρ ^ 2) * (N * T * T) := by ring
        _ ≤ ‖t‖ * (1 + ρ + ρ ^ 2) * ((N + 1) * (T + 1) * (T + 1)) := by gcongr
        _ = K * ‖t‖ := by rw [hK, abs_of_nonneg hT]; ring
    have homogeneous_component_mul_of_homogeneous : c t z - 1 = L z 0 ⬝ᵥ (Y t z - X z) := by
      rw [hc, dotProduct_sub, h_matrix_identity_2 z hz 0]; simp
    have derivation_valuation_transfer_from_hypotheses : (1 : ℝ) / 2 ≤ ‖c t z‖ := by
      have h3 := h_theta_6 0
      rw [← homogeneous_component_mul_of_homogeneous] at h3
      have h4 := norm_sub_norm_le (1 : ℂ) (c t z)
      rw [norm_sub_rev, norm_one] at h4
      linarith
    have h_tensor_nonzero : c t z ≠ 0 := by
      intro h; rw [h, norm_zero] at derivation_valuation_transfer_from_hypotheses; linarith
    refine ⟨h_tensor_nonzero, ?_⟩
    have select_local_pick_structure : ‖u t z‖ ≤ 2 * K * ‖t‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      have hj : L z j.succ ⬝ᵥ Y t z = L z j.succ ⬝ᵥ (Y t z - X z) := by
        rw [dotProduct_sub, h_matrix_identity_2 z hz j.succ]; simp [Fin.succ_ne_zero]
      rw [hu, norm_div, div_le_iff₀ (by linarith), hj]
      nlinarith [h_theta_6 j.succ, mul_le_mul_of_nonneg_left derivation_valuation_transfer_from_hypotheses (by positivity : (0 : ℝ) ≤ 2 * K * ‖t‖)]
    rw [mem_ball_zero_iff]
    linarith [shift_norm_le (u t z)]
  have left_kernel_of_one_minus_eps : ∀ t ∈ ball (0 : ℂ) ρ₁, ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => c p.1 p.2 • E (X p.2, L p.2, embed_n_to_n_plus_one (u p.1 p.2))) (t, z) ∧
      AnalyticAt ℂ (fun p : ℂ × ℂ => F p.1 p.2) (t, z) := by
    intro t ht z hz
    obtain ⟨h_tensor_nonzero, ratio_le_sum_cross⟩ := cone_satisfaction_2 t ht z hz
    have h_decomp_14 : AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) := (h_w_exists t (hsub ht) z hz).1
    have h_witness_71 : AnalyticAt ℂ (fun p : ℂ × ℂ => L p.2) (t, z) := (h_good_structure_bound.1 z hz).comp analyticAt_snd
    have h_analytic_2 : AnalyticAt ℂ (fun p : ℂ × ℂ => X p.2) (t, z) := (h_witness_94.1 z hz).comp analyticAt_snd
    have h_one_le_pow_10 : ∀ a, AnalyticAt ℂ (fun p : ℂ × ℂ => L p.2 a) (t, z) := fun a =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => complex_vector_main_multivariable_approximation N) a).analyticAt _).comp h_witness_71
    have hermitian_matrix_eq : AnalyticAt ℂ (fun p : ℂ × ℂ => c p.1 p.2) (t, z) := by
      simp only [hc]; exact dot_product_analytic (h_one_le_pow_10 0) h_decomp_14
    have h_u_leq_abs_a : AnalyticAt ℂ (fun p : ℂ × ℂ => u p.1 p.2) (t, z) := by
      have e : (fun p : ℂ × ℂ => u p.1 p.2) = fun p j => L p.2 j.succ ⬝ᵥ Y p.1 p.2 / c p.1 p.2 := by
        funext p j; exact hu _ _ _
      rw [e]
      exact AnalyticAt.pi fun j => (dot_product_analytic (h_one_le_pow_10 j.succ) h_decomp_14).div hermitian_matrix_eq h_tensor_nonzero
    have h_coeff_bounded : AnalyticAt ℂ (fun p : ℂ × ℂ => (X p.2, L p.2, embed_n_to_n_plus_one (u p.1 p.2))) (t, z) :=
      h_analytic_2.prod (h_witness_71.prod ((embed_n_to_n_plus_one.analyticAt _).comp h_u_leq_abs_a))
    have subalgebra_le_e : AnalyticAt ℂ E (X z, L z, embed_n_to_n_plus_one (u t z)) := ((eventually_near_zero z hz).2 _ (ball_subset_closedBall ratio_le_sum_cross)).1
    have q_exists : AnalyticAt ℂ (fun p : ℂ × ℂ => E (X p.2, L p.2, embed_n_to_n_plus_one (u p.1 p.2))) (t, z) :=
      AnalyticAt.comp_of_eq subalgebra_le_e h_coeff_bounded rfl
    have h_bound_27 : AnalyticAt ℂ (fun p : ℂ × ℂ => fderiv ℂ E (X p.2, L p.2, embed_n_to_n_plus_one (u p.1 p.2))) (t, z) :=
      AnalyticAt.comp_of_eq subalgebra_le_e.fderiv h_coeff_bounded rfl
    refine ⟨hermitian_matrix_eq.smul q_exists, ?_⟩
    have hD : ∀ a, AnalyticAt ℂ
        (fun p : ℂ × ℂ => fderiv ℂ E (X p.2, L p.2, embed_n_to_n_plus_one (u p.1 p.2)) (0, 0, Pi.single a 1)) (t, z) :=
      fun a => ((ContinuousLinearMap.apply ℂ (complex_vector_main_multivariable_approximation N)
        (((0 : complex_vector_main_multivariable_approximation N), (0 : Fin (n + 1) → complex_vector_main_multivariable_approximation N), (Pi.single a 1 : complex_vector_main_multivariable_approximation (n + 1))))).analyticAt _).comp
          h_bound_27
    have e : (fun p : ℂ × ℂ => F p.1 p.2) = fun p => c p.1 p.2 •
        fun a => fderiv ℂ E (X p.2, L p.2, embed_n_to_n_plus_one (u p.1 p.2)) (0, 0, Pi.single a 1) := by
      funext p; exact hF _ _
    rw [e]
    exact hermitian_matrix_eq.smul (AnalyticAt.pi hD)
  have fiber_product_construction : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ t ∈ ball (0 : ℂ) ρ₁,
      Y t z = c t z • E (X z, L z, embed_n_to_n_plus_one (u t z)) := by
    intro z hz
    have h_x_in_weighted_set : X z ∈ C.matrix_factorization_consequence := (hfr z hz).1.1
    have embed_preserves_closed_ball : ∀ w ∈ ball (0 : complex_vector_main_multivariable_approximation n) h_radius_2, embed_n_to_n_plus_one w ∈ closedBall (0 : complex_vector_main_multivariable_approximation (n + 1)) h_radius_2 := by
      intro w hw
      rw [mem_ball_zero_iff] at hw
      rw [mem_closedBall_zero_iff]
      exact (shift_norm_le w).trans hw.le
    set χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation N := fun w => E (X z, L z, embed_n_to_n_plus_one w) with hχ
    have h_ball_event : ∀ w ∈ ball (0 : complex_vector_main_multivariable_approximation n) h_radius_2, ∀ a,
        L z a ⬝ᵥ χ w = embed_n_to_n_plus_one w a + (if a = 0 then 1 else 0) := by
      intro w hw a
      have := ((eventually_near_zero z hz).2 _ (embed_preserves_closed_ball w hw)).2.2 a
      rw [dotProduct_sub, h_matrix_identity_2 z hz a] at this
      show L z a ⬝ᵥ E (X z, L z, embed_n_to_n_plus_one w) = _
      linear_combination this
    have chi_differentiable_at : ∀ w ∈ ball (0 : complex_vector_main_multivariable_approximation n) h_radius_2, HasFDerivAt χ ((fderiv ℂ E (X z, L z, embed_n_to_n_plus_one w)).comp
        ((0 : complex_vector_main_multivariable_approximation n →L[ℂ] complex_vector_main_multivariable_approximation N).prod ((0 : complex_vector_main_multivariable_approximation n →L[ℂ] (Fin (n + 1) → complex_vector_main_multivariable_approximation N)).prod embed_n_to_n_plus_one))) w :=
      fun w hw => hasFDeriv_comp_with embed_n_to_n_plus_one ((eventually_near_zero z hz).2 _ (embed_preserves_closed_ball w hw)).1.differentiableAt
    have h_chi_3 : AnalyticAt ℂ χ 0 := by
      have h0 := ((eventually_near_zero z hz).2 (embed_n_to_n_plus_one 0) (embed_preserves_closed_ball 0 (mem_ball_self h_teichmuller_mem))).1
      exact AnalyticAt.comp_of_eq h0 (analyticAt_const.prod (analyticAt_const.prod (embed_n_to_n_plus_one.analyticAt 0))) rfl
    have h_embed_exists : χ 0 = X z := by
      show E (X z, L z, embed_n_to_n_plus_one 0) = X z
      rw [map_zero]; exact (eventually_near_zero z hz).1
    have h_fiber_data_eventually : ∀ᶠ w in 𝓝 (0 : complex_vector_main_multivariable_approximation n), C.matrix_submodule_retraction (χ w) (analytic_jacobian_extension χ w) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self h_teichmuller_mem)] with w hw
      have h_cone_admissibility : ∀ᶠ w' in 𝓝 w, χ w' ∈ C.matrix_factorization_consequence := by
        filter_upwards [isOpen_ball.mem_nhds hw] with w' hw' using ((eventually_near_zero z hz).2 _ (embed_preserves_closed_ball w' hw')).2.1
      have h_charpoly_result : χ w ∈ C.matrix_factorization_consequence := h_cone_admissibility.self_of_nhds
      have hfd := chi_differentiable_at w hw
      have h_forall_k_j : ∀ e a, L z a ⬝ᵥ fderiv ℂ χ w e = embed_n_to_n_plus_one e a := by
        intro e a
        rw [hfd.fderiv]
        refine linear_constraint_derivative hfd (L z a) ((ContinuousLinearMap.proj a).comp embed_n_to_n_plus_one)
          (if a = 0 then 1 else 0) ?_ e
        filter_upwards [isOpen_ball.mem_nhds hw] with w' hw'
        rw [h_ball_event w' hw' a]; rfl
      refine ⟨h_charpoly_result, fun b => ?_, ?_⟩
      · cases b using Fin.cases with
        | zero =>
          obtain ⟨V', hV'⟩ := ((orbit_separation N n C).2.2 _ h_charpoly_result).2.1
          simpa [analytic_jacobian_extension] using hV'.2.1 0
        | succ j =>
          simp only [analytic_jacobian_extension, Fin.cons_succ]
          rw [hfd.fderiv]
          exact cone_tangent_direction C hfd h_cone_admissibility (pigeonhole_large_coordinate j)
      · rw [Fintype.linearIndependent_iff]
        intro g hg
        have key : ∀ a, g 0 * (embed_n_to_n_plus_one w a + if a = 0 then 1 else 0) +
            ∑ j : Fin n, g j.succ * embed_n_to_n_plus_one (pigeonhole_large_coordinate j) a = 0 := by
          intro a
          have := congrArg (dot_product_as_continuous_linear_map (L z a)) hg
          rw [map_sum, Fin.sum_univ_succ] at this
          simpa [dot_product_clm_apply_dot_product_cone_analyticity, analytic_jacobian_extension, h_ball_event w hw a, h_forall_k_j] using this
        have hg0 : g 0 = 0 := by simpa [shift_zero_eq_zero_dot_product_cone_analyticity] using key 0
        intro b
        cases b using Fin.cases with
        | zero => exact hg0
        | succ k =>
          have := key k.succ
          simpa [shift_succ_eq_apply_dot_product_cone_analyticity, hg0, pigeonhole_large_coordinate, Pi.single_apply, Fin.succ_ne_zero] using this
    have hcov := ((orbit_separation N n C).2.2 (X z) h_x_in_weighted_set).2.2.2.2 χ 0 h_chi_3 h_embed_exists h_fiber_data_eventually (ball (0 : complex_vector_main_multivariable_approximation n) h_radius_2)
      (isOpen_ball.mem_nhds (mem_ball_self h_teichmuller_mem))
    have analytic_at_ball : ∀ t ∈ ball (0 : ℂ) ρ, AnalyticAt ℂ (fun t => Y t z) t := fun t ht =>
      AnalyticAt.comp_of_eq (h_w_exists t ht z hz).1 (analyticAt_id.prod analyticAt_const) rfl
    have log_height_nonneg_5 : Y 0 z = X z := by simpa using (hR 0 (mem_ball_self hρ)).2.1 z hz
    have htend : Tendsto (fun t => Y t z) (𝓝 0) (𝓝[C.matrix_factorization_consequence] (X z)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (analytic_at_ball 0 (mem_ball_self hρ)).continuousAt
        rwa [ContinuousAt, log_height_nonneg_5] at this
      · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with t ht using (h_w_exists t ht z hz).2
    have aeval_homogeneous_scaling_independence_valuation : (fun t => Y t z) =ᶠ[𝓝 0] fun t => c t z • E (X z, L z, embed_n_to_n_plus_one (u t z)) := by
      filter_upwards [htend.eventually hcov, isOpen_ball.mem_nhds (mem_ball_self hρ)] with t hw ht
      obtain ⟨w, hw, c', h_chain_a_bound⟩ := hw
      have hc' : c t z = c' := by
        rw [hc, h_chain_a_bound, dotProduct_smul, h_ball_event w hw 0, shift_zero_eq_zero_dot_product_cone_analyticity]; simp
      have h_ratio_bound_5 : c' ≠ 0 := by
        rintro rfl
        have := (h_w_exists t ht z hz).2.1
        rw [h_chain_a_bound, zero_smul] at this
        exact this rfl
      have hu' : u t z = w := by
        funext j
        rw [hu, hc', h_chain_a_bound, dotProduct_smul, h_ball_event w hw j.succ, shift_succ_eq_apply_dot_product_cone_analyticity]
        simp only [Fin.succ_ne_zero, ↓reduceIte, add_zero, smul_eq_mul]
        field_simp
      show Y t z = c t z • E (X z, L z, embed_n_to_n_plus_one (u t z))
      rw [hu', hc', h_chain_a_bound]
    intro t ht
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun t ht => analytic_at_ball t (hsub ht))
      (fun t ht => AnalyticAt.comp_of_eq (left_kernel_of_one_minus_eps t ht z hz).1 (analyticAt_id.prod analyticAt_const) rfl)
      (convex_ball 0 ρ₁).isPreconnected (mem_ball_self rho_pos_3) aeval_homogeneous_scaling_independence_valuation ht
  have const_on_ball : ∀ t ∈ ball (0 : ℂ) ρ₁, Y t 0 = Y 0 0 := fun t ht =>
    ((hR t (hsub ht)).2.2.1).trans ((hR 0 (mem_ball_self hρ)).2.2.1).symm
  refine ⟨F, fun t ht => ⟨fun z hz => ⟨(left_kernel_of_one_minus_eps t ht z hz).2, ?_⟩, ?_⟩⟩
  · obtain ⟨h_tensor_nonzero, ratio_le_sum_cross⟩ := cone_satisfaction_2 t ht z hz
    rw [hF, fiber_product_construction z hz t ht]
    exact cone_scaling orbit_separation C (cone_membership_via_fderiv C (eventually_near_zero z hz).2 ratio_le_sum_cross) h_tensor_nonzero
  · have hc0 : c t 0 = c 0 0 := by rw [hc, hc, const_on_ball t ht]
    have hu0 : u t 0 = u 0 0 := by funext j; rw [hu, hu, const_on_ball t ht, hc0]
    rw [hF, hF, hc0, hu0]

end bounded_height_framework_2.main_multivariable_approximation.smooth_approximation_tools_2.circle_average_estimates.dot_product_cone_analyticity
