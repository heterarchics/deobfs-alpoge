import Proofs.box_twist_implication_chain

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)
open adelic_structure

variable {X : Type} {n : ℕ}

private lemma open_box_equals_pi_ball (h_q : complex_vector_main_multivariable_approximation n) (ρ : Fin n → ℝ) :
    product_ball h_q ρ = univ.pi fun i => ball (h_q i) (ρ i) := by
  ext ζ
  simp [product_ball, dist_eq_norm]

private lemma open_box_is_open (h_q : complex_vector_main_multivariable_approximation n) (ρ : Fin n → ℝ) : IsOpen (product_ball h_q ρ) := by
  rw [open_box_equals_pi_ball]
  exact isOpen_set_pi finite_univ fun i _ => isOpen_ball

private lemma open_box_is_convex (h_q : complex_vector_main_multivariable_approximation n) (ρ : Fin n → ℝ) : Convex ℝ (product_ball h_q ρ) := by
  rw [open_box_equals_pi_ball]
  exact convex_pi fun i _ => convex_ball _ _

private lemma open_box_subset_double_ball {h_q c : complex_vector_main_multivariable_approximation n} {ρ : Fin n → ℝ} {r : ℝ} (hr : 0 < r) (h₀ : h_q ∈ ball c r)
    (hρ : ∀ i, ρ i ≤ r) : product_ball h_q ρ ⊆ ball c (2 * r) := by
  intro ζ hζ
  rw [mem_ball, dist_pi_lt_iff (by linarith)]
  rw [mem_ball, dist_pi_lt_iff hr] at h₀
  intro i
  have h1 := hζ i
  have h2 := h₀ i
  rw [dist_eq_norm] at h2 ⊢
  calc ‖ζ i - c i‖ = ‖(ζ i - h_q i) + (h_q i - c i)‖ := by congr 1; ring
    _ ≤ ‖ζ i - h_q i‖ + ‖h_q i - c i‖ := norm_add_le _ _
    _ < ρ i + r := add_lt_add h1 h2
    _ ≤ 2 * r := by linarith [hρ i]

private lemma monomial_norm_product_formula (a : Fin n → ℕ) (ζ : complex_vector_main_multivariable_approximation n) :
    ‖grid_point a ζ‖ = ∏ i, if 0 < a i then ‖ζ i‖ else 1 := by
  rw [grid_point, norm_prod, Finset.prod_filter]

private lemma nonzero_monomial_implies_nonzero_coordinate {a : Fin n → ℕ} {ζ : complex_vector_main_multivariable_approximation n} (h : grid_point a ζ ≠ 0) {i : Fin n}
    (hi : 0 < a i) : ζ i ≠ 0 := fun h0 =>
  h (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) h0)

private lemma multivariate_polynomial_differentiable (P : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ζ : complex_vector_main_multivariable_approximation n => MvPolynomial.eval ζ P := fun ζ =>
  ((AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (complex_vector_main_multivariable_approximation n)) P) ζ
    (mem_univ _)).differentiableAt

private lemma tube_is_open (T : local_data_structure_discriminant_height_main X n) : IsOpen T.base_preimage :=
  isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)

private lemma local_section_exists_monodromy_covering_lifts [TopologicalSpace X] (h_monodromy_lift : monomial_order_formula) (monodromy_covering_lifts : lift_multidisk_convex)
    {U : structure_with_polynomial_data X n} {A : dynamical_system_data X} {T : local_data_structure_discriminant_height_main X n} {θ : X → ℝ} {a : Fin n → ℕ} (hU : U.connected_branch_chart) (hT : T.is_valid_path U)
    (hθ : T.filtration_isomorphic θ fun ζ => (∏ i, ζ i ^ a i)⁻¹) (det_bound_divisibility : A.trivial_order_condition U θ) {h_q : complex_vector_main_multivariable_approximation n} {ρ : Fin n → ℝ}
    (hsub : product_ball h_q ρ ⊆ ball T.c (2 * T.r)) (hO : ∀ ζ ∈ product_ball h_q ρ, ∀ i, 0 < a i → ζ i ≠ 0)
    (j : ℕ) (z : A.orbit_quotient_type j) (hz : A.proj j z = T.ι h_q) :
    ∃ τ, (T.V.pull (A.proj j)).local_section (product_ball h_q ρ ∩ T.base_preimage) τ ∧ τ h_q = z ∧
      ∀ ζ ∈ product_ball h_q ρ ∩ T.base_preimage, A.proj j (τ ζ) = T.ι ζ := by
  have threshold_bound_2 := hT.2.2
  have hmono : ∀ ζ ∈ product_ball h_q ρ, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), MvPolynomial.eval (ζ + s • v) T.V.Δ ≠ 0) →
      monodromy_group_property A.G A.π (fun s => T.ι (ζ + s • v)) (· = 1) := by
    intro ζ hζ v hΔ
    have has_deriv_at_smul_single : Continuous fun s : ℂ => ζ + s • v := continuous_const.add (continuous_id.smul continuous_const)
    have hball : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ + s • v ∈ ball T.c (2 * T.r) := by
      refine nhdsWithin_le_nhds (has_deriv_at_smul_single.continuousAt.preimage_mem_nhds ?_)
      simpa using isOpen_ball.mem_nhds (hsub hζ)
    have hdisc : admissible_analytic_path T fun s => ζ + s • v :=
      ⟨analyticAt_const.add (analyticAt_id.smul analyticAt_const), by simpa using hsub hζ,
        (hball.and hΔ).mono fun s hs => ⟨hs.1, hs.2⟩⟩
    obtain ⟨h_intro_b, add_order_eq_n⟩ := h_monodromy_lift n X U T θ a _ hU hT hθ hdisc
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∑ i, a i * analyticOrderNatAt (fun s : ℂ => (ζ + s • v) i) 0 = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases Nat.eq_zero_or_pos (a i) with hi | hi
      · rw [hi, zero_mul]
      · have h0 : analyticOrderNatAt (fun s : ℂ => (ζ + s • v) i) 0 = 0 := by
          by_contra h
          exact hO ζ hζ i hi (by simpa using apply_eq_zero_of_analyticOrderNatAt_ne_zero h)
        rw [h0, mul_zero]
    have h := det_bound_divisibility _ _ h_intro_b add_order_eq_n
    filter_upwards [h] with r hr γ hγ hπ g hg
    exact (hr γ hγ hπ g hg).2 (by rw [house_zero_eq_zero_house_function_and_theta_polynomials]; simp)
  obtain ⟨-, hlift⟩ := monodromy_covering_lifts n X A.Z A.G A.π T.ι (product_ball h_q ρ) (fun ζ => MvPolynomial.eval ζ T.V.Δ)
    A.principal (open_box_is_open h_q ρ) (open_box_is_convex h_q ρ) (multivariate_polynomial_differentiable T.V.Δ).differentiableOn
    (threshold_bound_2.2.1.mono fun ζ hζ => ⟨hsub hζ.1, hζ.2⟩) hmono
  obtain ⟨w, rfl⟩ := Quotient.exists_rep z
  obtain ⟨τ, h_scaling_factor, h_tau0_nonneg, h_condition_4⟩ := hlift h_q w hz
  refine ⟨fun ζ => (Quotient.mk'' (τ ζ) : A.orbit_quotient_type j), ⟨open_box_is_open h_q ρ |>.inter (tube_is_open T), ?_, ?_⟩,
    by simp [h_tau0_nonneg], fun ζ _ => h_condition_4 ζ⟩
  · exact continuous_quotient_mk'.comp_continuousOn (h_scaling_factor.mono fun ζ hζ => ⟨hζ.1, hζ.2.2⟩)
  · intro ζ hζ
    have hπ : A.proj j (Quotient.mk'' (τ ζ)) = T.ι ζ := h_condition_4 ζ
    exact ⟨show A.proj j _ ∈ T.V.Ω by rw [hπ]; exact (threshold_bound_2.2.2 ζ hζ.2).1,
      show T.V.p (A.proj j _) = ζ by rw [hπ]; exact (threshold_bound_2.2.2 ζ hζ.2).2⟩

private lemma pointwise_norm_bound [TopologicalSpace X] (h_monodromy_lift : monomial_order_formula) (monodromy_covering_lifts : lift_multidisk_convex)
    {U : structure_with_polynomial_data X n} {A : dynamical_system_data X} {T : local_data_structure_discriminant_height_main X n} {θ κ φ : X → ℝ} {a : Fin n → ℕ} (hU : U.connected_branch_chart)
    (hT : T.is_valid_path U) (hθ : T.filtration_isomorphic θ fun ζ => (∏ i, ζ i ^ a i)⁻¹) (det_bound_divisibility : A.trivial_order_condition U θ) {j : ℕ}
    {f : A.orbit_quotient_type j → ℂ} {M C m_bound : ℝ}
    (hcan : ∀ ζ ∈ T.base_preimage, T.J (T.ι ζ) / grid_point a ζ ≠ 0 ∧
      |κ (T.ι ζ) - Real.log (‖T.J (T.ι ζ) / grid_point a ζ‖ ^ 2)| ≤ m_bound) (hC : 0 ≤ C * M)
    (hbound : ∀ (h_q : complex_vector_main_multivariable_approximation n) (ρ : Fin n → ℝ) (τ : complex_vector_main_multivariable_approximation n → A.orbit_quotient_type j), (∀ i, 0 < ρ i) → h_q ∈ T.base_preimage →
      product_ball h_q ρ ⊆ ball T.c (2 * T.r) → (T.V.pull (A.proj j)).local_section (product_ball h_q ρ ∩ T.base_preimage) τ →
      (∀ ζ ∈ product_ball h_q ρ ∩ T.base_preimage, A.proj j (τ ζ) = T.ι ζ) →
        ‖f (τ h_q)‖ ^ 2 * ∏ i, ρ i ^ 2 ≤ C * M * Real.exp (φ (T.ι h_q)) * ‖T.J (T.ι h_q)‖ ^ 2)
    {z : A.orbit_quotient_type j} (hz : A.proj j z ∈ T.V.Ω) (hball : T.V.p (A.proj j z) ∈ ball T.c T.r)
    (hι : T.ι (T.V.p (A.proj j z)) = A.proj j z) :
    ‖f z‖ ^ 2 ≤ C * M * Real.exp m_bound * ((‖T.c‖ + T.r + 1) / T.r) ^ (2 * n) *
      Real.exp (κ (A.proj j z) + φ (A.proj j z)) := by
  have valid_branch_chart_2 := hT.1.1
  have hr := hT.2.1
  set x := A.proj j z with h_x_def
  set h_q := T.V.p x
  set R := ‖T.c‖ + T.r + 1
  have hc0 := norm_nonneg T.c
  have hR1 : 1 ≤ R := by linarith
  have h_size_bound_4 : T.r ≤ R := by linarith
  set s := T.r / R with h_sigma_over_sqrt_m
  have hs0 : 0 < s := div_pos hr (by linarith)
  have hs1 : s ≤ 1 := (div_le_one (by linarith)).2 h_size_bound_4
  have hsr : s ≤ T.r := div_le_self hr.le hR1
  have hdom : h_q ∈ T.base_preimage := ⟨ball_subset_ball (by linarith) hball, valid_branch_chart_2.2.1 _ hz⟩
  obtain ⟨hl, hκ⟩ := hcan h_q hdom
  have denominator_ne_zero_x : grid_point a h_q ≠ 0 := fun h => hl (by rw [h, div_zero])
  have hnorm : ∀ i, ‖h_q i‖ ≤ R := by
    intro i
    have h1 : ‖h_q i - T.c i‖ < T.r := by
      rw [mem_ball, dist_pi_lt_iff hr] at hball
      simpa [dist_eq_norm] using hball i
    have h2 : ‖T.c i‖ ≤ ‖T.c‖ := norm_le_pi_norm T.c i
    calc ‖h_q i‖ = ‖(h_q i - T.c i) + T.c i‖ := by congr 1; ring
      _ ≤ ‖h_q i - T.c i‖ + ‖T.c i‖ := norm_add_le      _ _
      _ ≤ R := by linarith
  set w : Fin n → ℝ := fun i => if 0 < a i then ‖h_q i‖ else 1 with hw
  set ρ : Fin n → ℝ := fun i => s * w i with hρ
  have rho_pos : ∀ i, 0 < ρ i := by
    intro i
    refine mul_pos hs0 ?_
    simp only [hw]
    split_ifs with h
    · exact norm_pos_iff.2 (nonzero_monomial_implies_nonzero_coordinate denominator_ne_zero_x h)
    · exact one_pos
  have h_theta_bound_2 : ∀ i, ρ i ≤ T.r := by
    intro i
    simp only [hρ, hw]
    split_ifs with h
    · calc s * ‖h_q i‖ ≤ s * R := mul_le_mul_of_nonneg_left (hnorm i) hs0.le
        _ = T.r := by rw [h_sigma_over_sqrt_m]; field_simp
    · linarith
  have h_rho_le_norm : ∀ i, 0 < a i → ρ i ≤ ‖h_q i‖ := by
    intro i hi
    simp only [hρ, hw, hi, ite_true]
    exact mul_le_of_le_one_left (norm_nonneg _) hs1
  have hsub : product_ball h_q ρ ⊆ ball T.c (2 * T.r) := open_box_subset_double_ball hr hball h_theta_bound_2
  have hO : ∀ ζ ∈ product_ball h_q ρ, ∀ i, 0 < a i → ζ i ≠ 0 := by
    intro ζ hζ i hi h0
    have h1 := hζ i
    rw [h0, zero_sub, norm_neg] at h1
    linarith [h_rho_le_norm i hi]
  obtain ⟨τ, hτ, h_tau0_nonneg, h_condition_4⟩ := local_section_exists_monodromy_covering_lifts h_monodromy_lift monodromy_covering_lifts hU hT hθ det_bound_divisibility hsub hO j z hι.symm
  have hB := hbound h_q ρ τ rho_pos hdom hsub hτ h_condition_4
  rw [h_tau0_nonneg, hι] at hB
  rw [hι] at hκ hl
  have H_product_rule : ∏ i, ρ i ^ 2 = s ^ (2 * n) * ‖grid_point a h_q‖ ^ 2 := by
    rw [monomial_norm_product_formula, ← Finset.prod_pow]
    simp only [hρ, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, hw]
  have j_eq_formula : ‖T.J x‖ ^ 2 ≤ Real.exp (κ x + m_bound) * ‖grid_point a h_q‖ ^ 2 := by
    have hpos : 0 < ‖T.J x / grid_point a h_q‖ ^ 2 := by positivity
    have nonvanishing_log_representation : Real.log (‖T.J x / grid_point a h_q‖ ^ 2) ≤ κ x + m_bound := by linarith [(abs_le.1 hκ).1]
    have h := (Real.log_le_iff_le_exp hpos).1 nonvanishing_log_representation
    rw [norm_div, div_pow, div_le_iff₀ (by positivity)] at h
    exact h
  have hW : 0 < ‖grid_point a h_q‖ ^ 2 := by positivity
  have v_le_bound_expr : ‖f z‖ ^ 2 * s ^ (2 * n) ≤ C * M * Real.exp m_bound * Real.exp (κ x + φ x) := by
    have h2 : ‖f z‖ ^ 2 * s ^ (2 * n) * ‖grid_point a h_q‖ ^ 2 ≤
        C * M * Real.exp m_bound * Real.exp (κ x + φ x) * ‖grid_point a h_q‖ ^ 2 := by
      calc ‖f z‖ ^ 2 * s ^ (2 * n) * ‖grid_point a h_q‖ ^ 2 = ‖f z‖ ^ 2 * ∏ i, ρ i ^ 2 := by rw [H_product_rule]; ring
        _ ≤ C * M * Real.exp (φ x) * ‖T.J x‖ ^ 2 := hB
        _ ≤ C * M * Real.exp (φ x) * (Real.exp (κ x + m_bound) * ‖grid_point a h_q‖ ^ 2) :=
          mul_le_mul_of_nonneg_left j_eq_formula (mul_nonneg hC (Real.exp_pos _).le)
        _ = C * M * Real.exp m_bound * Real.exp (κ x + φ x) * ‖grid_point a h_q‖ ^ 2 := by
          rw [show κ x + φ x = φ x + κ x by ring, Real.exp_add, Real.exp_add]; ring
    exact le_of_mul_le_mul_right h2 hW
  have h_rs_bound : (R / T.r) ^ (2 * n) = (s ^ (2 * n))⁻¹ := by rw [h_sigma_over_sqrt_m, ← inv_pow, inv_div]
  rw [h_rs_bound, mul_assoc (C * M * Real.exp m_bound), mul_comm ((s ^ (2 * n))⁻¹), ← mul_assoc, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  exact v_le_bound_expr

theorem main_result_8 : implication_box_twist_to_kappa_lambda_property := by
  intro f_is_additive common bound error_term_basic_properties monodromy_covering_lifts h_monodromy_lift n N X _ U A T θ κ Λ a hU hcov h_obtained_13 h_mapped_matrix hT det_bound_divisibility j f hf
  obtain ⟨hfhol, hfzero, hf_zero_cond⟩ := hf
  refine ⟨hfhol, hfzero, ?_⟩
  set π := A.proj j
  have hπ : U.degree_d_covering π (A.N j).index := (error_term_basic_properties X A j).2.1 n U
  set M : ℝ≥0 := ((U.pull π).top_val fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Λ (π z)))).toNNReal
    with matrix_def_proof
  have hM : ((U.pull π).top_val fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Λ (π z)))) ≤ M := by
    rw [matrix_def_proof]
    exact (ENNReal.coe_toNNReal hf_zero_cond.ne).ge
  have hSB := fun γ => bound n X U (T γ) Λ hU (hcov.1 γ) h_mapped_matrix (hT γ).2.1
  choose hsb h_sb witness_c using hSB
  choose m_bound h_canonical using fun γ => (hT γ).2.2
  set K : Fin N → ℝ := fun γ => hsb γ * M * Real.exp (m_bound γ) *
    ((‖(T γ).c‖ + (T γ).r + 1) / (T γ).r) ^ (2 * n) with h_k_def_2
  have hK0 : ∀ γ, 0 ≤ K γ := by
    intro γ
    have hr := (hcov.1 γ).2.1
    have := h_sb γ
    positivity
  have v_le_bound_expr : ∀ z, π z ∈ U.Ω → (∀ γ, π z ∈ (T γ).V.Ω) →
      ‖f z‖ ^ 2 ≤ (∑ γ, K γ) * Real.exp (κ (π z) + Λ (π z)) := by
    intro z hz cubic_diophantine_bound_for_helper_fn
    obtain ⟨γ, hb, hι⟩ := hcov.2 (π z) hz cubic_diophantine_bound_for_helper_fn
    have h := pointwise_norm_bound h_monodromy_lift monodromy_covering_lifts hU (hcov.1 γ) (hT γ).1 det_bound_divisibility (h_canonical γ)
      (mul_nonneg (h_sb γ) M.2)
      (fun h_q ρ τ h1 h2 h3 h4 h5 => witness_c γ _ π _ f M h_q ρ τ hπ hfhol hM h1 h2 h3 h4 h5) (cubic_diophantine_bound_for_helper_fn γ) hb hι
    exact h.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun γ _ => hK0 γ) (Finset.mem_univ γ))
      (Real.exp_pos _).le)
  have valid_branch_chart_2 := (f_is_additive.cover n X _ U π _ hU.1 hπ).1
  have hfc : ContinuousOn f (π ⁻¹' U.Ω) := (f_is_additive.lintegral_tsum_ite_eq_change_of_vars n _ (U.pull π) valid_branch_chart_2).2.2.2.2.2.1 f hfhol
  have h_quotient_eq_3 : ContinuousOn π (π ⁻¹' U.Ω) := hπ.1.continuousOn
  have alg_elem_in_bot_over_alg_closed : ContinuousOn (fun z => (∑ γ, K γ) * Real.exp (κ (π z) + Λ (π z))) (π ⁻¹' U.Ω) :=
    continuousOn_const.mul ((h_obtained_13.comp h_quotient_eq_3 fun _ hz => hz).add (h_mapped_matrix.comp h_quotient_eq_3 fun _ hz => hz)).rexp
  have h_second_component_14 := (common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hcov.1 γ).1).2.2 _ π _ hπ
  refine ⟨∑ γ, K γ, fun z hz => ?_⟩
  have hsub : π ⁻¹' {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} ⊆ π ⁻¹' U.Ω := fun _ h => h.1
  exact ContinuousWithinAt.closure_le (h_second_component_14 hz) (((hfc.norm.pow 2) z hz).mono hsub) ((alg_elem_in_bot_over_alg_closed z hz).mono hsub)
    fun z' hz' => v_le_bound_expr z' hz'.1 hz'.2

end bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
