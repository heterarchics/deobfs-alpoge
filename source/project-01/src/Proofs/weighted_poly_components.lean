module
public import Proofs.invariant_conjecture_locus

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

private def sum_injection_to_fin2 : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → Fin 2 :=
  Sum.elim (fun _ => 0) fun _ => 1

private def double_weighted_homogeneous_component (a c : ℕ)
    (P : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) :
    MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ :=
  weightedHomogeneousComponent (left_weight g M) a
    (weightedHomogeneousComponent (right_weight g M) c P)

private def aeval_to_fin2_algebra_map (y : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ) :
    MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  aeval fun i => C (y i) * X (sum_injection_to_fin2 i)

private lemma eval_scaled_polynomial_gaussian_theta_transformations (y : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ)
    (v : Fin 2 → ℂ) (P : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) :
    eval v (aeval_to_fin2_algebra_map y P) = eval (fun i => y i * v (sum_injection_to_fin2 i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aeval_to_fin2_algebra_map]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [aeval_to_fin2_algebra_map] at hp ⊢; exact Or.inl hp

private lemma matrix_action_commutes_with_injection (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (v : Fin 2 → ℂ) :
    sum_elim_linear_map_gaussian_theta_transformations_3 M τ z (v 0) (v 1) = fun i => theta_function_gaussian_theta_transformations_2 M τ z i * v (sum_injection_to_fin2 i) := by
  funext i
  cases i <;> simp [sum_elim_linear_map_gaussian_theta_transformations_3, theta_function_gaussian_theta_transformations_2, sum_injection_to_fin2, eval_tau_at_c, mul_comm]

private lemma algebra_map_on_monomial (y : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ)
    (n : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M →₀ ℕ) :
    aeval_to_fin2_algebra_map y (monomial n 1) =
      monomial (n.mapDomain sum_injection_to_fin2) (eval y (monomial n 1)) := by
  induction n using Finsupp.induction_linear with
  | zero => simp [aeval_to_fin2_algebra_map]
  | add n₁ n₂ h₁ h₂ =>
    have e : (monomial (n₁ + n₂) (1 : ℂ) : MvPolynomial _ ℂ) = monomial n₁ 1 * monomial n₂ 1 := by
      rw [monomial_mul_monomial, one_mul]
    rw [e, map_mul, h₁, h₂, monomial_mul_monomial, Finsupp.mapDomain_add, map_mul (eval y)]
  | single i k =>
    rw [← X_pow_eq_monomial, map_pow, map_pow, eval_X]
    simp only [aeval_to_fin2_algebra_map, aeval_X]
    rw [mul_pow, ← C_pow, X_pow_eq_monomial, C_mul_monomial, mul_one, Finsupp.mapDomain_single]

private lemma map_domain_preserves_weights (n : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M →₀ ℕ) :
    n.mapDomain sum_injection_to_fin2 0 = Finsupp.weight (left_weight g M) n ∧
      n.mapDomain sum_injection_to_fin2 1 = Finsupp.weight (right_weight g M) n := by
  simp only [Finsupp.mapDomain, Finsupp.weight_apply, Finsupp.sum_apply]
  constructor <;> refine Finsupp.sum_congr fun i _ => ?_ <;>
    cases i <;> simp [sum_injection_to_fin2, left_weight, right_weight]

private lemma weighted_component_on_monomial
    (w : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℕ) (k : ℕ) (n : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M →₀ ℕ) (r : ℂ) :
    weightedHomogeneousComponent w k (monomial n r) =
      if Finsupp.weight w n = k then monomial n r else 0 := by
  classical
  ext d
  rw [coeff_weightedHomogeneousComponent]
  by_cases hn : n = d
  · subst hn; split_ifs <;> simp
  · split_ifs <;> simp [coeff_monomial, hn]

private lemma coeff_of_algebra_map_via_weighted_component (y : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ)
    (P : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) (m : Fin 2 →₀ ℕ) :
    (aeval_to_fin2_algebra_map y P).coeff m = eval y (double_weighted_homogeneous_component (m 0) (m 1) P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial n r =>
    have e : (monomial n r : MvPolynomial _ ℂ) = C r * monomial n 1 := by
      rw [C_mul_monomial, mul_one]
    have hm : n.mapDomain sum_injection_to_fin2 = m ↔
        Finsupp.weight (left_weight g M) n = m 0 ∧
          Finsupp.weight (right_weight g M) n = m 1 := by
      obtain ⟨h0, h1⟩ := map_domain_preserves_weights (g := g) (M := M) n
      rw [← h0, ← h1]
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨a, b⟩
        ext j
        fin_cases j
        · exact a
        · exact b
    rw [double_weighted_homogeneous_component, weighted_component_on_monomial]
    conv_lhs => rw [e, map_mul, algebra_map_on_monomial, algHom_C, algebraMap_eq,
      coeff_C_mul, coeff_monomial]
    by_cases h2 : Finsupp.weight (right_weight g M) n = m 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), weighted_component_on_monomial]
      by_cases h1 : Finsupp.weight (left_weight g M) n = m 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
          ite_eq_left_of_eq_true _ _ (eq_true (hm.2 ⟨h1, h2⟩)), e, map_mul, eval_C]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_right_of_eq_false _ _ (eq_false fun h => h1 (hm.1 h).1)]
        simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2),
        ite_eq_right_of_eq_false _ _ (eq_false fun h => h2 (hm.1 h).2)]
      simp
  | add p q hp hq => simp [hp, hq, double_weighted_homogeneous_component]

private lemma transformed_poly_evaluates_nonzero (a c : ℕ)
    (P : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) :
    bidegree (double_weighted_homogeneous_component a c P) a c := by
  classical
  refine ⟨weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  intro n hn
  rw [double_weighted_homogeneous_component, coeff_weightedHomogeneousComponent] at hn
  split_ifs at hn with h
  · exact weightedHomogeneousComponent_isWeightedHomogeneous _ _ hn
  · exact absurd rfl hn

private lemma scaled_eval_identity_for_transformed_polys (y : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ)
    (Q A : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) (W κ : ℂ)
    (h : ∀ v : Fin 2 → ℂ, v 0 ≠ 0 → v 1 ≠ 0 →
      eval (fun i => y i * v (sum_injection_to_fin2 i)) Q * (v 0 ^ 2 * v 1 ^ (g + 1) * W) =
        κ * eval (fun i => y i * v (sum_injection_to_fin2 i)) A) (a c : ℕ) :
    eval y (double_weighted_homogeneous_component a c Q) * W =
      κ * eval y (double_weighted_homogeneous_component (a + 2) (c + (g + 1)) A) := by
  classical
  set e : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 (g + 1) with he
  set m : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 c with hm
  have hmono : (monomial e W : MvPolynomial (Fin 2) ℂ) = C W * X 0 ^ 2 * X 1 ^ (g + 1) := by
    simp [he, X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial]
  have coefficients_realizable_as_mvpolynomials : monomial e W * aeval_to_fin2_algebra_map y Q = C κ * aeval_to_fin2_algebra_map y A := by
    refine funext_set (fun _ => ({0}ᶜ : Set ℂ)) (fun _ => (Set.finite_singleton 0).infinite_compl)
      fun v ratio_le_sum_cross => ?_
    have h0 : v 0 ≠ 0 := ratio_le_sum_cross 0 (Set.mem_univ _)
    have h1 : v 1 ≠ 0 := ratio_le_sum_cross 1 (Set.mem_univ _)
    rw [hmono]
    simp only [map_mul, eval_scaled_polynomial_gaussian_theta_transformations, map_pow, eval_C, eval_X]
    rw [← h v h0 h1]
    ring
  have hc := congrArg (fun p : MvPolynomial (Fin 2) ℂ => p.coeff (e + m)) coefficients_realizable_as_mvpolynomials
  simp only [coeff_monomial_mul, coeff_C_mul, coeff_of_algebra_map_via_weighted_component] at hc
  have e0 : (e + m) 0 = a + 2 := by simp [he, hm]; omega
  have e1 : (e + m) 1 = c + (g + 1) := by simp [he, hm]; omega
  have m0 : m 0 = a := by simp [hm]
  have m1 : m 1 = c := by simp [hm]
  rw [e0, e1, m0, m1] at hc
  rw [mul_comm]
  exact hc

private lemma parametrized_point_in_zero_locus {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ)
    (z : Fin g → ℂ) (s t : ℂ) :
    sum_elim_linear_map_gaussian_theta_transformations_3 M τ z s t ∈ zeroLocus ℂ (vanishing_ideal_gaussian_theta_transformations_2 g M) := by
  intro p hp
  exact (mem_vanishingIdeal_iff.mp hp) _ ⟨τ, hτ, z, s, t, rfl⟩

private lemma aeval_coord_eval_commute {d : ℕ} (𝒢 : coordinate_change_data (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) d)
    (R : MvPolynomial (Fin d) ℂ) (x : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ) :
    eval x (aeval 𝒢.coord R) = eval (𝒢.coord_change_map x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X, coordinate_change_data.coord_change_map]

private lemma exists_nonvanishing_component_gaussian_theta_transformations (hAn : extended_ideal_properties) (nonvanishing_period : nonvanishing_of_sigma_function_gaussian_theta_transformations_3)
    (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ)
    (I : Option (Fin g) → derivation_rank_kernel_structure g M) {z : Fin g → ℂ} (hz : extended_jacobian_determinant M τ z I ≠ 0) :
    ∃ z₀, extended_jacobian_determinant M τ z₀ I ≠ 0 ∧ theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ (I none) ≠ 0 := by
  have hcont : Continuous fun w => extended_jacobian_determinant M τ w I := by
    unfold extended_jacobian_determinant
    refine Continuous.matrix_det (continuous_matrix fun s t => ?_)
    cases t with
    | none =>
      exact continuousOn_univ.mp (hAn g M τ hτ (I s)).continuousOn
    | some j =>
      exact (continuousOn_univ.mp (hAn g M τ hτ (I s)).fderiv.continuousOn).clm_apply
        continuous_const
  by_contra hcon
  simp only [not_exists, not_and, ne_eq, not_not] at hcon
  have aeval_homogeneous_scaling_independence_valuation : (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w (I none)) =ᶠ[nhds z] 0 := by
    filter_upwards [(isOpen_ne_fun hcont continuous_const).mem_nhds hz] with w hw
    exact hcon w hw
  have house_zero_eq_zero_house_function_and_theta_polynomials := (hAn g M τ hτ (I none)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ z) aeval_homogeneous_scaling_independence_valuation
  obtain ⟨w, hw⟩ := nonvanishing_period g M τ hM hτ (I none)
  exact hw (house_zero_eq_zero_house_function_and_theta_polynomials (Set.mem_univ w))

private lemma eval_comp_map_equals_aeval_ring_hom (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂ) :
    (eval (sum_elim_linear_map_gaussian_theta_transformations_3 M τ z s t)).comp
        (MvPolynomial.map (algebraMap ℚ ℂ) :
          MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℚ →+* _) =
      (aeval (Sum.elim (fun c => s * theta_series_zero_linear_term M τ c)
        (fun c => t * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c))).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp
  · intro i; cases i <;> simp [sum_elim_linear_map_gaussian_theta_transformations_3, eval_tau_at_c]

private lemma vanishing_of_X_times_q_under_hypothesis (I : Option (Fin g) → derivation_rank_kernel_structure g M)
    (q : Polynomial (MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℚ))
    (hq : ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂˣ), symmetric_positive_definite_complex_matrix τ →
      q.eval₂ (aeval (Sum.elim (fun c => (s : ℂ) * theta_series_zero_linear_term M τ c)
          (fun c => (t : ℂ) * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c))).toRingHom
        ((s : ℂ) ^ 2 * (t : ℂ) ^ (g + 1) * (extended_jacobian_determinant M τ z I / (2 * Real.pi * Complex.I) ^ g)) =
          0)
    (x : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ) :
    ((Polynomial.X * q.map (MvPolynomial.map (algebraMap ℚ ℂ))).map (eval x)).eval
      (weighted_invariant_function M I x) = 0 := by
  rw [Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.map_map, Polynomial.eval_map]
  unfold weighted_invariant_function
  split_ifs with h
  · obtain ⟨hτ, hx⟩ := h.choose_spec
    by_cases hs : h.choose.2.2.1 = 0
    · simp [hs]
    by_cases ht : h.choose.2.2.2 = 0
    · simp [ht]
    refine mul_eq_zero_of_right _ ?_
    have key := hq h.choose.1 h.choose.2.1 (Units.mk0 _ hs) (Units.mk0 _ ht) hτ
    have mv_poly_bounded := eval_comp_map_equals_aeval_ring_hom (M := M) h.choose.1 h.choose.2.1 h.choose.2.2.1 h.choose.2.2.2
    rw [← hx] at mv_poly_bounded
    rw [mv_poly_bounded]
    simpa using key
  · simp

private lemma equals_determinant_formula (I : Option (Fin g) → derivation_rank_kernel_structure g M)
    (hS : ∀ (I : Option (Fin g) → derivation_rank_kernel_structure g M) (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
      (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), symmetric_positive_definite_complex_matrix τ₁ → symmetric_positive_definite_complex_matrix τ₂ →
      sum_elim_linear_map_gaussian_theta_transformations_3 M τ₁ z₁ s₁ t₁ = sum_elim_linear_map_gaussian_theta_transformations_3 M τ₂ z₂ s₂ t₂ →
      s₁ ^ 2 * t₁ ^ (g + 1) * extended_jacobian_determinant M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * extended_jacobian_determinant M τ₂ z₂ I)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) (z : Fin g → ℂ) (s t : ℂ) :
    weighted_invariant_function M I (sum_elim_linear_map_gaussian_theta_transformations_3 M τ z s t) =
      s ^ 2 * t ^ (g + 1) * (extended_jacobian_determinant M τ z I / (2 * Real.pi * Complex.I) ^ g) := by
  have hex : ∃ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ,
      symmetric_positive_definite_complex_matrix p.1 ∧ sum_elim_linear_map_gaussian_theta_transformations_3 M τ z s t = sum_elim_linear_map_gaussian_theta_transformations_3 M p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    ⟨(τ, z, s, t), hτ, rfl⟩
  unfold weighted_invariant_function
  rw [dite_eq_left hex]
  have h := hS I _ _ _ _ _ _ _ _ hex.choose_spec.1 hτ hex.choose_spec.2.symm
  rw [← mul_div_assoc, ← mul_div_assoc, h]

theorem main_result_conditional_gaussian_theta_transformations : main_theorem_conditional_gaussian_theta_transformations := by
  intro h_fiber_count h_surj_9 h_intro_101 all_evals_vanish h_intro_var_53 h_d_mul_d_inv h_applied_lemma nonvanishing_period hAn h_extra h_decay_bound g
  obtain ⟨M₁, hM₁, hF⟩ := h_fiber_count g
  obtain ⟨M₂, hM₂, hS⟩ := h_surj_9 g
  obtain ⟨M₃, h_m3_exists, hC⟩ := h_intro_101 g
  obtain ⟨M₄, m4_exists, hG⟩ := all_evals_vanish g
  refine ⟨Nat.lcm (Nat.lcm (Nat.lcm M₁ M₂) (Nat.lcm M₃ M₄)) 4,
    Nat.lcm_pos (Nat.lcm_pos (Nat.lcm_pos hM₁ hM₂) (Nat.lcm_pos h_m3_exists m4_exists)) (by norm_num), ?_⟩
  intro M hM hdvd τ hτ I b hb ⟨z, hz⟩
  have hL : Nat.lcm (Nat.lcm M₁ M₂) (Nat.lcm M₃ M₄) ∣ M := (Nat.dvd_lcm_left _ _).trans hdvd
  have d1 : M₁ ∣ M := ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)).trans hL
  have d2 : M₂ ∣ M := ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)).trans hL
  have d3 : M₃ ∣ M := ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)).trans hL
  have two_le_W3_two_pow_2 : M₄ ∣ M := ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)).trans hL
  have complex_sum_le : 4 ∣ M := (Nat.dvd_lcm_right _ _).trans hdvd
  obtain ⟨z₀, h_nonvanishing_12, nonvanishing_component⟩ := exists_nonvanishing_component_gaussian_theta_transformations hAn nonvanishing_period hM hτ I hz
  obtain ⟨exponent_phase, 𝒢, h, hpres, cone_satisfaction_2, hdisc⟩ := hG M hM two_le_W3_two_pow_2 τ z₀ hτ ⟨I none, nonvanishing_component⟩
  obtain ⟨q, hqm, hq⟩ := hF M hM d1 I
  have hP := h_applied_lemma g M hM
  have h_monic_2 : (Polynomial.X * q.map (MvPolynomial.map (algebraMap ℚ ℂ))).Monic :=
    Polynomial.monic_X.mul (hqm.map _)
  have bounded_integral_power_and_root : ∀ x ∈ zeroLocus ℂ (vanishing_ideal_gaussian_theta_transformations_2 g M), eval (𝒢.coord_change_map x) 𝒢.field_sum_sq_bound ≠ 0 →
      ((Polynomial.X * q.map (MvPolynomial.map (algebraMap ℚ ℂ))).map (eval x)).eval
        (weighted_invariant_function M I x) = 0 :=
    fun x _ _ => vanishing_of_X_times_q_under_hypothesis I q hq x
  have h_s_upper_bound : {x | x ∈ zeroLocus ℂ (vanishing_ideal_gaussian_theta_transformations_2 g M) ∧ eval (𝒢.coord_change_map x) 𝒢.field_sum_sq_bound ≠ 0} ⊆
      restricted_zero_locus_set g M := fun x hx => cone_satisfaction_2 x hx.1 (hpres.2.2.2.2.2.2.1 x hx.1 hx.2).1
  have hwc : ContinuousOn (weighted_invariant_function M I) (restricted_zero_locus_set g M) := hC M hM d3 I
  obtain ⟨A, B, h_matrix_action, hAB⟩ :=
    h_intro_var_53 _ _ h exponent_phase 𝒢 hP hpres _ (weighted_invariant_function M I) h_monic_2 bounded_integral_power_and_root (hwc.mono h_s_upper_bound)
  obtain ⟨A', k, hA'⟩ :=
    h_d_mul_d_inv _ _ h exponent_phase 𝒢 hP hpres _ (weighted_invariant_function M I) A B h_monic_2 bounded_integral_power_and_root h_matrix_action hAB
  have group_morphism_eq_of_hom_eq : ∀ x ∈ restricted_zero_locus_set g M,
      eval (𝒢.coord_change_map x) 𝒢.field_sum_sq_bound ^ k * weighted_invariant_function M I x = eval x A' := by
    intro x hx
    have h_analytic_at_3 : Continuous fun y : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ =>
        eval (𝒢.coord_change_map y) 𝒢.field_sum_sq_bound :=
      (continuous_eval 𝒢.field_sum_sq_bound).comp (continuous_pi fun j => continuous_eval (𝒢.coord j))
    have hFc : ContinuousOn (fun y => eval (𝒢.coord_change_map y) 𝒢.field_sum_sq_bound ^ k * weighted_invariant_function M I y -
        eval y A') (restricted_zero_locus_set g M) :=
      ((h_analytic_at_3.pow k).continuousOn.mul hwc).sub (continuous_eval A').continuousOn
    have h_zero_locus_nonzero : {y | y ∈ zeroLocus ℂ (vanishing_ideal_gaussian_theta_transformations_2 g M) ∧ eval (𝒢.coord_change_map y) 𝒢.field_sum_sq_bound ≠ 0 ∧
        eval y B ≠ 0} ⊆ restricted_zero_locus_set g M := fun y hy => h_s_upper_bound ⟨hy.1, hy.2.1⟩
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := h_extra _ _ h exponent_phase 𝒢 B hP hpres h_matrix_action hx.1
    have hmem := ((hFc x hx).mono h_zero_locus_nonzero).mem_closure_image nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
    have hsub : (fun y => eval (𝒢.coord_change_map y) 𝒢.field_sum_sq_bound ^ k * weighted_invariant_function M I y - eval y A') ''
        {y | y ∈ zeroLocus ℂ (vanishing_ideal_gaussian_theta_transformations_2 g M) ∧ eval (𝒢.coord_change_map y) 𝒢.field_sum_sq_bound ≠ 0 ∧
          eval y B ≠ 0} ⊆ {0} := by
      rintro _ ⟨y, hy, rfl⟩
      exact sub_eq_zero.mpr (hA' y hy.1 hy.2.1 hy.2.2)
    have h0 := closure_mono hsub hmem
    rw [closure_singleton, Set.mem_singleton_iff, sub_eq_zero] at h0
    exact h0
  set Q : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ := aeval 𝒢.coord 𝒢.field_sum_sq_bound ^ k
    with hQ
  have minpoly_eval_zero : ∀ x, eval x Q = eval (𝒢.coord_change_map x) 𝒢.field_sum_sq_bound ^ k := fun x => by
    rw [hQ, map_pow, aeval_coord_eval_commute]
  have fiber_product_construction : ∀ τ' : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ' → ∀ z' : Fin g → ℂ,
      theta_series_with_shift_gaussian_theta_transformations_3 M τ' z' (I none) ≠ 0 → ∀ v : Fin 2 → ℂ, v 0 ≠ 0 → v 1 ≠ 0 →
      eval (fun i => theta_function_gaussian_theta_transformations_2 M τ' z' i * v (sum_injection_to_fin2 i)) Q *
          (v 0 ^ 2 * v 1 ^ (g + 1) * extended_jacobian_determinant M τ' z' I) =
        (2 * Real.pi * Complex.I) ^ g *
          eval (fun i => theta_function_gaussian_theta_transformations_2 M τ' z' i * v (sum_injection_to_fin2 i)) A' := by
    intro τ' hτ' z' hθ v h0 h1
    rw [← matrix_action_commutes_with_injection]
    obtain ⟨T, hT, hχ⟩ := h_decay_bound g M hM complex_sum_le τ' hτ'
    have hxg : sum_elim_linear_map_gaussian_theta_transformations_3 M τ' z' (v 0) (v 1) ∈ restricted_zero_locus_set g M := by
      refine ⟨parametrized_point_in_zero_locus hτ' z' _ _, ⟨T, hT, ?_⟩, ⟨I none, ?_⟩⟩
      · simp only [product_of_variables_gaussian_theta_transformations, map_prod, eval_X] at hχ ⊢
        rw [Finset.prod_ne_zero_iff] at hχ ⊢
        intro c hc
        simpa [sum_elim_linear_map_gaussian_theta_transformations_3, eval_tau_at_c, h0] using hχ c hc
      · simp [sum_elim_linear_map_gaussian_theta_transformations_3, h1, hθ]
    have he := group_morphism_eq_of_hom_eq _ hxg
    rw [equals_determinant_formula I (hS M hM d2) hτ'] at he
    rw [minpoly_eval_zero, ← he]
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ^ g ≠ 0 := by
      apply pow_ne_zero
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    field_simp
  have h_log_height_nonneg_2 : aeval_to_fin2_algebra_map (theta_function_gaussian_theta_transformations_2 M τ z₀) Q ≠ 0 := by
    intro h0
    have := congrArg (eval (fun _ => (1 : ℂ))) h0
    rw [eval_scaled_polynomial_gaussian_theta_transformations, map_zero] at this
    simp only [mul_one] at this
    rw [minpoly_eval_zero] at this
    exact pow_ne_zero k hdisc this
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h_log_height_nonneg_2
  rw [coeff_of_algebra_map_via_weighted_component] at hm
  set a := m 0
  set c := m 1
  have b_is_homogeneous := transformed_poly_evaluates_nonzero (g := g) (M := M) a c Q
  refine ⟨double_weighted_homogeneous_component (a + 2) (c + (g + 1)) A',
    double_weighted_homogeneous_component a c Q * X (Sum.inl b) ^ 2 * X (Sum.inr (I none)) ^ (g + 1), a + 2,
    c + (g + 1), transformed_poly_evaluates_nonzero _ _ _, ⟨?_, ?_⟩, ?_, z₀, ?_, h_nonvanishing_12⟩
  · convert (b_is_homogeneous.1.mul ((isWeightedHomogeneous_X ℂ _ (Sum.inl b)).pow 2)).mul
      ((isWeightedHomogeneous_X ℂ _ (Sum.inr (I none))).pow (g + 1)) using 1
    simp [left_weight]
  · convert (b_is_homogeneous.2.mul ((isWeightedHomogeneous_X ℂ _ (Sum.inl b)).pow 2)).mul
      ((isWeightedHomogeneous_X ℂ _ (Sum.inr (I none))).pow (g + 1)) using 1
    simp [right_weight]
  · intro τ' hτ' z'
    by_cases hθ : theta_series_with_shift_gaussian_theta_transformations_3 M τ' z' (I none) = 0
    · simp [theta_function_gaussian_theta_transformations_2, hθ]
    · have key := scaled_eval_identity_for_transformed_polys (theta_function_gaussian_theta_transformations_2 M τ' z') Q A' (extended_jacobian_determinant M τ' z' I)
        ((2 * Real.pi * Complex.I) ^ g) (fiber_product_construction τ' hτ' z' hθ) a c
      simp only [map_mul, map_pow, eval_X, theta_function_gaussian_theta_transformations_2, Sum.elim_inl, Sum.elim_inr]
      simp only [theta_function_gaussian_theta_transformations_2] at key
      linear_combination (theta_series_zero_linear_term M τ' b ^ 2 * theta_series_with_shift_gaussian_theta_transformations_3 M τ' z' (I none) ^ (g + 1)) * key
  · simp only [map_mul, map_pow, eval_X, theta_function_gaussian_theta_transformations_2, Sum.elim_inl, Sum.elim_inr]
    exact mul_ne_zero (mul_ne_zero hm (pow_ne_zero _ hb)) (pow_ne_zero _ nonvanishing_component)

end bounded_height_framework_2.gaussian_theta_transformations
