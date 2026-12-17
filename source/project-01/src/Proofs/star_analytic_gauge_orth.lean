import Proofs.spectral_sl2_triple
import Proofs.orthogonal_idempotent_algebra

set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics Metric Finset
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace etale_subring_valuation

theorem conjugation_preserves_property_star_analytic_gauge_orthogonality {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} {T U U' : A} (h : is_nodal_root n T) (a : U * U' = 1) (b : U' * U = 1) :
    is_nodal_root n (U * T * U') := by
  have c : SemiconjBy U T (U * T * U') := by rw [SemiconjBy, mul_assoc (U * T), b, mul_one]
  have d : ∀ q : Polynomial ℂ, Polynomial.aeval (U * T * U') q * U = U * Polynomial.aeval T q := fun q => by
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, sum_mul, mul_sum]
    exact sum_congr rfl fun i _ => by rw [smul_mul_assoc, mul_smul_comm, (c.pow_right i).eq]
  unfold is_nodal_root at h ⊢
  rw [← mul_one (Polynomial.aeval _ _), ← a, ← mul_assoc, d, h, mul_zero, zero_mul]

theorem commutator_identity_star_analytic_gauge_orthogonality (L : spectral_decomposition_axioms) {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} {T X : A} (h : is_nodal_root n T) (w : weight_data T X (-2)) (k : ℕ) :
    (1 - to_module_map n (k + 1) T) * X * to_module_map n (k + 1) T = X * probability_x n k T ∧ probability_x n k T * X * to_module_map n k T = probability_x n k T * X := by
  obtain ⟨o, -, -, -, -, -, m, -⟩ := (L A n T).2.2.1 h
  obtain ⟨m0, m1, -⟩ := m X w
  have r : Or (probability_x n k T) (to_module_map n k T) := greedy_orthogonal_outside o k
  have e : to_module_map n (k + 1) T = to_module_map n k T + probability_x n k T := sum_range_succ _ _
  have a : to_module_map n (k + 1) T * X = X * to_module_map n k T := by
    rw [to_module_map, to_module_map, sum_range_succ', add_mul, m0, add_zero, sum_mul, mul_sum]
    exact sum_congr rfl fun j _ => m1 j
  rw [e] at a ⊢
  constructor
  · linear_combination (norm := noncomm_ring) -a * (to_module_map n k T + probability_x n k T) - X * r.power_series_fraction_ring - X * r.embed_two_var_poly
  · linear_combination (norm := noncomm_ring) -probability_x n k T * a + r.predicate_pullback_along_sigma * X + r.pp * X

variable {B A : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CStarAlgebra A] {n : ℕ} {O : Set B} {N U U' : B → A}
  {θ : B → B →ₗ[ℂ] A} {s : B}

theorem star_anticommute {T X : A} (h : star T = T) (w : weight_data T X (-2)) : weight_data T (star X) 2 := by
  have := congrArg star w
  rw [star_sub, star_mul, star_mul, h, star_smul, star_neg, star_ofNat, neg_smul] at this
  unfold weight_data
  rw [← neg_inj, ← this, neg_sub]

theorem star_involution_preservation (L : spectral_decomposition_axioms) {T : A} (h : star T = T) : (∀ k, star (probability_x n k T) = probability_x n k T) ∧ star (sign_of_bool n T) = sign_of_bool n T :=
  (L A n T).2.1 (fun x x' => star x = x') T (star_one _) h
    (fun x x' y y' a b => ⟨by rw [star_add, a, b], by rw [star_mul, a, b]⟩)
    fun c x x' a => by rw [star_smul, a, Complex.star_def, Complex.conj_ofReal]

theorem shift_y (h : star_analytic_gauge_data coefficient_factorization_sieve_bilinear_intersection_axioms n O N θ U U') (hs : s ∈ O) :
    star_analytic_gauge_data coefficient_factorization_sieve_bilinear_intersection_axioms n O N θ (fun t => U' s * U t) fun t => U' t * U s := by
  refine ⟨h.isOpen, h.subring_of_pairs, h.wt, fun t ht => ⟨?_, ?_⟩, fun r hr t ht => ?_, fun r hr => ?_⟩
  · linear_combination (norm := noncomm_ring) U' s * (h.inv t ht).1 * U s + (h.inv s hs).2
  · linear_combination (norm := noncomm_ring) U' t * (h.inv s hs).1 * U t + (h.inv t ht).2
  · simp only [star_mul]
    linear_combination (norm := noncomm_ring) star (U s) * h.flat r hr t ht * U s
  · refine (((ContinuousLinearMap.mulLeftRight ℂ A (U' s) (U s)).isBigO_comp _ _).trans_isLittleO (h.deriv r hr)).congr_left
      fun t => ?_
    simp only [ContinuousLinearMap.mulLeftRight_apply, two_smul]
    noncomm_ring

theorem existence_of_bilinear_forms (h : star_analytic_gauge_data coefficient_factorization_sieve_bilinear_intersection_axioms n O N θ U U') : ∃ (θ₁ : B → B →ₗ[ℂ] A) (θ₂ : B → B →ₗ⋆[ℂ] A),
    (∀ t v, θ₁ t v = U t * θ t v * U' t) ∧ (∀ t v, θ₂ t v = -(U t * star (θ t v) * U' t)) ∧
      row_op_closed_property n O (fun t => U t * N t * U' t) θ₁ θ₂ := by
  have conjugate_clm : ∀ t ∈ O, ∀ (X : A) (c : ℂ), weight_data (N t) X c → weight_data (U t * N t * U' t) (U t * X * U' t) c := fun t ht X c w => by
    unfold weight_data at w ⊢
    rw [← smul_mul_assoc, ← mul_smul_comm, ← w]
    linear_combination (norm := noncomm_ring) U t * N t * (h.inv t ht).2 * X * U' t - U t * X * (h.inv t ht).2 * N t * U' t
  refine ⟨fun t => (LinearMap.mulLeftRight ℂ (U t, U' t)).comp (θ t), fun t => ⟨⟨fun v => -(U t * star (θ t v) * U' t),
    fun v w => by rw [map_add, star_add]; noncomm_ring⟩, fun c v => by simp⟩, fun _ _ => rfl, fun _ _ => rfl, h.isOpen,
    fun t ht => conjugation_preserves_property_star_analytic_gauge_orthogonality (h.subring_of_pairs t ht).1 (h.inv t ht).1 (h.inv t ht).2, fun t ht v => ⟨conjugate_clm t ht _ _ (h.wt t ht v), ?_⟩,
    fun r hr => (h.deriv r hr).congr_left fun t => ?_⟩
  · have := conjugate_clm t ht _ _ (star_anticommute (h.subring_of_pairs t ht).2 (h.wt t ht v))
    change weight_data _ (-(U t * star (θ t v) * U' t)) 2
    unfold weight_data at this ⊢
    rw [smul_neg, ← this]
    noncomm_ring
  · change _ = _ - (2 : ℂ) • (U r * θ r (t - r) * U' r + -(U r * star (θ r (t - r)) * U' r))
    congr 2
    noncomm_ring

theorem index_type_constructor [FiniteDimensional ℂ B] (tau_f_in_valuation_ring : smooth_implies_analytic_spectral_sl2_analytic_3) (L : spectral_decomposition_axioms) (fd : differentiable_idempotent_approximation) (transformed_cubic : existence_idempotent_extension)
    (h : star_analytic_gauge_data coefficient_factorization_sieve_bilinear_intersection_axioms n O N θ U U') (hs : s ∈ O) (u1 : U s = 1) (primrec_snd_unpair : U' s = 1) : ∃ X Z : B → A, X s = 1 ∧ Z s = 1 ∧
    (∀ v, eventually_differentiable (fun t => Z t * θ t v * X t) s) ∧
    (∀ᶠ t in 𝓝 s, Z t * X t = 1 ∧ X t * Z t = 1 ∧ Z t * probability_x n 0 (N t) = probability_x n 0 (N s) * U t * probability_x n 0 (N t)) ∧
    big_o_power s 3 fun t => star (X t) * X t - (1 + (θ s (t - s) * star (θ s (t - s)) - star (θ s (t - s)) * θ s (t - s))) := by
  obtain ⟨θ₁, θ₂, e1, e2, mv⟩ := existence_of_bilinear_forms h
  have iterated_schwartz_lemma_alg_closed := fun t ht => (L A n _).2.2.1 (mv.subring_of_pairs t ht)
  have s_eq_lam := fun t ht => (L A n _).2.2.1 (h.subring_of_pairs t ht).1
  have h_fd_fn := fun k => fd B A n O _ θ₁ θ₂ mv k
  choose G germ_at_zero ideal_dimension_formula G2 using fun k => transformed_cubic B A O (fun t => to_module_map n k (U t * N t * U' t)) θ₁ θ₂ h.isOpen
    (fun t ht => (greedy_orthogonal_outside (iterated_schwartz_lemma_alg_closed t ht).1 k).power_series_fraction_ring) (h_fd_fn k) s hs
  have h_theta_prod_id := linear_map_vanishes_order1 (s := s) (θ s)
  have h_is_pull_family_5 : ∀ k, big_o_power s 1 fun t => to_module_map n k (U t * N t * U' t) - to_module_map n k (N s) := fun k => by
    have := vanishes_one_of_bigO (h_fd_fn k s hs).isBigO
    simp only [e1, e2, u1, primrec_snd_unpair, one_mul, mul_one] at this
    exact (this.add (((h_theta_prod_id.epsilon_closure _).approximation_from_matrix_structure_homogeneous_approximation_4 _).add ((h_theta_prod_id.star.int_neg_primrec.epsilon_closure _).approximation_from_matrix_structure_homogeneous_approximation_4 _))).eq fun _ => (sub_add_cancel _ _).symm
  simp only [e1, u1, primrec_snd_unpair, one_mul, mul_one] at germ_at_zero ideal_dimension_formula G2
  have polynomial_evaluation_pairing : ∀ k, ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ (G k) t ∧ DifferentiableAt ℂ (fderiv ℂ (G k)) t := fun k => by
    obtain ⟨W, period_matrix_col0, period_matrix_col1, third_moment_residual⟩ := _root_.eventually_nhds_iff.1 (G2 k)
    have c := tau_f_in_valuation_ring B A (G k) W period_matrix_col1 fun t ht => (period_matrix_col0 t ht).1.differentiableWithinAt
    exact mem_of_superset (period_matrix_col1.mem_nhds third_moment_residual) fun t ht => ⟨(period_matrix_col0 t ht).1,
      ((c.contDiffAt (period_matrix_col1.mem_nhds ht)).fderiv_right (m := 1) (show ((1 + 1 : ℕ∞) : WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero⟩
  have h_coeff_bound_5 : ∀ k, big_o_power s 2 fun t => G k t - to_module_map n k (N s) - (1 - to_module_map n k (N s)) * θ s (t - s) * to_module_map n k (N s) := fun k =>
    (taylor_remainder_order2 ((polynomial_evaluation_pairing k).mono fun _ a => a.1) (polynomial_evaluation_pairing k).self_of_nhds.2).eq fun t => by rw [germ_at_zero, ideal_dimension_formula]
  have sc : ∀ k (T : A), to_module_map n (k + 1) T = to_module_map n k T + probability_x n k T := fun k T => sum_range_succ _ _
  have sqrt_Nprime_times_scaled_bound : ∀ k, Or (probability_x n k (N s)) (to_module_map n k (N s)) := greedy_orthogonal_outside (s_eq_lam s hs).1
  have hat : ∀ t ∈ O, ∀ k, probability_x n k (U t * N t * U' t) = U t * probability_x n k (N t) * U' t := fun t ht k => by
    rw [← ((L A n (N t)).1 (U t * N t * U' t) (U t) (by rw [mul_assoc, (h.inv t ht).2, mul_one])).1 k,
      mul_assoc _ (U t) (U' t), (h.inv t ht).1, mul_one]
  have ev := h.isOpen.eventually_mem hs
  have h_gamma_bound_5 : ∀ t ∈ O, ∀ k, Or (probability_x n k (U t * N t * U' t)) (to_module_map n k (U t * N t * U' t)) := fun t ht => greedy_orthogonal_outside (iterated_schwartz_lemma_alg_closed t ht).1
  have gp : ∀ k, ∀ᶠ t in 𝓝 s, triple_absorption (G k t) (to_module_map n k (U t * N t * U' t)) (to_module_map n k (N s)) := fun k =>
    (G2 k).mono fun t a => ⟨a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1⟩
  have trace_ball := fun k => ((gp k).and ((gp (k + 1)).and ev)).mono fun t c =>
    main_existence_theorem_homogeneous_approximation_4 (G₁ := G (k + 1) t) (sqrt_Nprime_times_scaled_bound k) (h_gamma_bound_5 t c.2.2 k) c.1 (by rw [← sc, ← sc]; exact c.2.1)
  have al := (eventually_all_finset (range (n + 1))).2 fun k _ => trace_ball k
  obtain ⟨sp, sσ⟩ := star_involution_preservation (n := n) L (h.subring_of_pairs s hs).2
  have fl : ∀ t ∈ O, ∀ k, sign_of_bool n (N s) * probability_x n k (U t * N t * U' t) = (-1 : ℂ) ^ k • (star (U' t) * probability_x n k (N t) * U' t) :=
    fun t ht k => by
      have := h.flat s hs t ht
      rw [primrec_snd_unpair, star_one, one_mul, mul_one] at this
      rw [← this, hat t ht, ← smul_mul_assoc, ← mul_smul_comm, ← (s_eq_lam t ht).2.2.2.2.2.1 k]
      linear_combination (norm := noncomm_ring) star (U' t) * sign_of_bool n (N t) * (h.inv t ht).2 * probability_x n k (N t) * U' t
  have cm : ∀ X, N s * X = X * N s → _ := (L A n (N s)).1 (N s)
  have cp : ∀ k, sign_of_bool n (N s) * probability_x n k (N s) = probability_x n k (N s) * sign_of_bool n (N s) := fun k => (cm _ ((cm _ rfl).1 k).symm).2
  refine ⟨fun t => ∑ k ∈ range (n + 1), probability_x n k (N t) * (U' t * G (k + 1) t) * probability_x n k (N s),
    fun t => ∑ k ∈ range (n + 1), probability_x n k (N s) * ((1 - G k t) * U t) * probability_x n k (N t), ?_, ?_, fun v => ?_, ?_, ?_⟩
  · refine (sum_congr rfl fun k _ => ?_).trans (s_eq_lam s hs).2.2.1
    rw [primrec_snd_unpair, one_mul, germ_at_zero, sc, mul_add, (sqrt_Nprime_times_scaled_bound k).predicate_pullback_along_sigma, zero_add, (sqrt_Nprime_times_scaled_bound k).pp, (sqrt_Nprime_times_scaled_bound k).pp]
  · refine (sum_congr rfl fun k _ => ?_).trans (s_eq_lam s hs).2.2.1
    rw [u1, mul_one, germ_at_zero, mul_sub, (sqrt_Nprime_times_scaled_bound k).predicate_pullback_along_sigma, sub_zero, mul_one, (sqrt_Nprime_times_scaled_bound k).pp]
  · have e : (fun t => (∑ k ∈ range (n + 1), probability_x n k (N s) * ((1 - G k t) * U t) * probability_x n k (N t)) * θ t v *
        ∑ k ∈ range (n + 1), probability_x n k (N t) * (U' t * G (k + 1) t) * probability_x n k (N s)) =ᶠ[𝓝 s] fun t => ∑ k ∈ range (n + 1),
          probability_x n (k + 1) (N s) * ((1 - G (k + 1) t) * fderiv ℂ (G (k + 1)) t v) * probability_x n k (N s) := by
      filter_upwards [(eventually_all_finset (range (n + 1))).2 fun k _ => G2 (k + 1), ev] with t a ht
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨-, a1, a2, -, -, iterated_double_bound_ackermann_five⟩ := a k hk
      have w := ((s_eq_lam t ht).2.2.2.2.2.2.1 _ (h.wt t ht v)).2.1 k
      have z := orthogonal_idempotent_sum_mul (s_eq_lam t ht).1 (s_eq_lam t ht).2.1 (fun k => probability_x n k (N s) * ((1 - G k t) * U t)) (k + 1)
      have y := (commutator_identity_star_analytic_gauge_orthogonality L (mv.subring_of_pairs t ht) (mv.wt t ht v).1 k).1
      rw [e1, hat t ht] at y
      have x := iterated_double_bound_ackermann_five v
      have i := (h.inv t ht).2
      generalize to_module_map n (k + 1) (U t * N t * U' t) = P at *
      generalize (∑ k ∈ range (n + 1), probability_x n k (N s) * ((1 - G k t) * U t) * probability_x n k (N t)) = Z at *
      have x1 : U t * θ t v * probability_x n k (N t) * U' t * G (k + 1) t = (1 - P) * fderiv ℂ (G (k + 1)) t v := by
        linear_combination (norm := noncomm_ring) -x - y * G (k + 1) t + (1 - P) * (U t * θ t v * U' t) * a2
          - U t * θ t v * i * probability_x n k (N t) * U' t * G (k + 1) t
      have C0prime_lower_bound : Z * θ t v * probability_x n k (N t) = probability_x n (k + 1) (N s) * ((1 - G (k + 1) t) * U t) * θ t v * probability_x n k (N t) := by
        rw [mul_assoc, ← w, ← mul_assoc, z, mul_assoc, w, ← mul_assoc]
      linear_combination (norm := noncomm_ring) C0prime_lower_bound * (U' t * G (k + 1) t) * probability_x n k (N s) +
        probability_x n (k + 1) (N s) * (1 - G (k + 1) t) * x1 * probability_x n k (N s) +
        probability_x n (k + 1) (N s) * a1 * fderiv ℂ (G (k + 1)) t v * probability_x n k (N s)
    filter_upwards [e.eventuallyEq_nhds, (eventually_all_finset (range (n + 1))).2 fun k _ => polynomial_evaluation_pairing (k + 1)] with t a b
    refine DifferentiableAt.congr_of_eventuallyEq (DifferentiableAt.fun_sum fun k hk => ?_) a
    exact ((((b k hk).1.const_sub 1).fun_mul ((b k hk).2.clm_apply (differentiableAt_const v))).const_mul _).mul_const _
  · filter_upwards [al, ev, gp 0] with t a ht b
    have i := (h.inv t ht).2
    refine ⟨?_, ?_, ?_⟩
    · refine (orthogonal_sum_product_expansion (s_eq_lam t ht).1 (s_eq_lam t ht).2.1 _ _ _).trans ((sum_congr rfl fun k hk => ?_).trans (s_eq_lam s hs).2.2.1)
      have := (a k hk).2.2.2.1
      rw [hat t ht] at this
      linear_combination (norm := noncomm_ring) this
    · refine (orthogonal_sum_product_expansion (s_eq_lam s hs).1 (s_eq_lam s hs).2.1 _ _ _).trans ((sum_congr rfl fun k hk => ?_).trans (s_eq_lam t ht).2.2.1)
      have := congrArg (fun x => U' t * x * U t) (a k hk).2.2.2.2
      simp only [hat t ht, ← mul_assoc, i, one_mul] at this
      simp only [mul_assoc, i, mul_one] at this ⊢
      exact this
    · have : G 0 t = 0 := by rw [← b.valuation_height_framework, to_module_map, sum_range_zero, mul_zero]
      rw [orthogonal_idempotent_sum_mul (s_eq_lam t ht).1 (s_eq_lam t ht).2.1, this, sub_zero, one_mul]
  · have w := fun t => h.wt s hs (t - s)
    have w' := fun t => star_anticommute (h.subring_of_pairs s hs).2 (w t)
    have sF : ∀ k, star (to_module_map n k (N s)) = to_module_map n k (N s) := fun k => by simp only [to_module_map, star_sum, sp]
    have joint_vanishing_ideal := fun k => term (s := s) (g := fun t => G (k + 1) t * probability_x n k (N s)) (τ := fun t => θ s (t - s)) (G := G k)
      (P := fun t => to_module_map n k (U t * N t * U' t)) (sqrt_Nprime_times_scaled_bound k) (sp k) (sF k) (s_eq_lam s hs).2.2.2.2.1 (cp k)
      (by simp only [to_module_map, mul_sum, sum_mul, cp])
      (fun t => ((s_eq_lam s hs).2.2.2.2.2.2.1 _ (w t)).2.2) (fun t => ((s_eq_lam s hs).2.2.2.2.2.2.2.1 _ (w' t)).2.2)
      (fun t => by simpa only [star_mul, sp, sF, mul_assoc] using congrArg star (commutator_identity_star_analytic_gauge_orthogonality L (h.subring_of_pairs s hs).1 (w t) k).2) (by
        filter_upwards [trace_ball k, gp k, ev] with t a b ht
        refine ⟨by rw [← mul_assoc, a.1, (sqrt_Nprime_times_scaled_bound k).pp], by rw [← mul_assoc, a.2.1, (sqrt_Nprime_times_scaled_bound k).embed_two_var_poly], b.GP, b.nonvanishing_on_nonzero_polys, (h_gamma_bound_5 t ht k).power_series_fraction_ring, ?_⟩
        have : star (sign_of_bool n (N s) * to_module_map n k (U t * N t * U' t)) = sign_of_bool n (N s) * to_module_map n k (U t * N t * U' t) := by
          rw [to_module_map, mul_sum, star_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [fl t ht, star_smul, star_mul, star_mul, star_star, (star_involution_preservation (n := n) L (h.subring_of_pairs t ht).2).1, star_pow, star_neg,
            star_one, mul_assoc]
        rwa [star_mul, sσ] at this) h_theta_prod_id
      (((h_coeff_bound_5 (k + 1)).approximation_from_matrix_structure_homogeneous_approximation_4 (probability_x n k (N s))).eq fun t => by
        rw [(commutator_identity_star_analytic_gauge_orthogonality L (h.subring_of_pairs s hs).1 (w t) k).1, sc]
        linear_combination (norm := noncomm_ring) (sqrt_Nprime_times_scaled_bound k).embed_two_var_poly + (sqrt_Nprime_times_scaled_bound k).pp + θ s (t - s) * (sqrt_Nprime_times_scaled_bound k).pp) (h_coeff_bound_5 k) (h_is_pull_family_5 k)
    refine (big_o_power.G_sum (S := range (n + 1)) fun k _ => joint_vanishing_ideal k).ev ?_
    · filter_upwards [al, ev] with t a ht
      have c : ∀ k, probability_x n k (N s) * (θ s (t - s) * star (θ s (t - s)) - star (θ s (t - s)) * θ s (t - s)) = _ := (cm _ (by
        have a := w t
        have b := w' t
        unfold weight_data at a b
        rw [neg_smul, two_smul] at a
        rw [two_smul] at b
        linear_combination (norm := noncomm_ring) a * star (θ s (t - s)) + θ s (t - s) * b - b * θ s (t - s)
          - star (θ s (t - s)) * a)).1
      rw [sum_sub_distrib]
      congr 1
      · have : star (∑ k ∈ range (n + 1), probability_x n k (N t) * (U' t * G (k + 1) t) * probability_x n k (N s)) =
            ∑ k ∈ range (n + 1), probability_x n k (N s) * (star (G (k + 1) t) * star (U' t)) * probability_x n k (N t) := by
          simp only [star_sum, star_mul, sp, (star_involution_preservation (n := n) L (h.subring_of_pairs t ht).2).1, mul_assoc]
        rw [this, orthogonal_sum_product_expansion (s_eq_lam t ht).1 (s_eq_lam t ht).2.1]
        refine sum_congr rfl fun k hk => ?_
        have x : sign_of_bool n (N s) * star (G (k + 1) t * probability_x n k (N s)) * sign_of_bool n (N s) * (1 - to_module_map n k (U t * N t * U' t)) *
            (G (k + 1) t * probability_x n k (N s)) = sign_of_bool n (N s) * probability_x n k (N s) * star (G (k + 1) t) *
              (sign_of_bool n (N s) * probability_x n k (U t * N t * U' t)) * G (k + 1) t * probability_x n k (N s) := by
          rw [star_mul, sp]
          linear_combination (norm := noncomm_ring)
            -(sign_of_bool n (N s) * probability_x n k (N s) * star (G (k + 1) t) * sign_of_bool n (N s)) * (a k hk).2.2.1 * probability_x n k (N s)
        rw [x, fl t ht, (s_eq_lam s hs).2.2.2.2.2.1]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_pow, neg_mul_neg, mul_one, one_pow, one_smul, mul_assoc]
      · have : ∀ Y : A, Y = ∑ k ∈ range (n + 1), Y * probability_x n k (N s) := fun Y => by
          rw [← mul_sum, show ∑ k ∈ range (n + 1), probability_x n k (N s) = 1 from (s_eq_lam s hs).2.2.1, mul_one]
        refine (this _).trans (sum_congr rfl fun k _ => ?_)
        linear_combination (norm := noncomm_ring) -c k * probability_x n k (N s) -
          (θ s (t - s) * star (θ s (t - s)) - star (θ s (t - s)) * θ s (t - s)) * (sqrt_Nprime_times_scaled_bound k).pp

end etale_subring_valuation

theorem substitution_properties_hold : smooth_implies_analytic_spectral_sl2_analytic_3 → spectral_decomposition_axioms → differentiable_idempotent_approximation → existence_idempotent_extension → unitary_correction_cstar := by
  intro tau_f_in_valuation_ring L fd transformed_cubic B _ _ _ A _ n O N θ U U' h s hs
  obtain ⟨X, Z, x1, term_one_x, c_prime_is_valid, e, o⟩ := etale_subring_valuation.index_type_constructor tau_f_in_valuation_ring L fd transformed_cubic (etale_subring_valuation.shift_y h hs) hs (h.inv s hs).2 (h.inv s hs).2
  have h_theta_prod_id := etale_subring_valuation.linear_map_vanishes_order1 (s := s) (θ s)
  obtain ⟨c, c0, hc⟩ := o.bound
  obtain ⟨d, d0, hd⟩ := (etale_subring_valuation.inv_2 (K := fun t => Z t * star (Z t)) ((h_theta_prod_id.mul h_theta_prod_id.star).sub_2 (h_theta_prod_id.star.mul h_theta_prod_id)) o (e.mono fun t a => by
    rw [mul_assoc, ← mul_assoc (star (Z t)), ← star_mul, a.2.1, star_one, one_mul, a.1])).bound
  refine ⟨c + d, X, fun t => star (Z t), add_nonneg c0 d0, x1, (congrArg star term_one_x).trans (star_one _), by simpa only [star_star] using c_prime_is_valid, ?_⟩
  filter_upwards [e, hc, hd] with t a b b'
  have p : 0 ≤ ‖t - s‖ ^ 3 := by positivity
  simp only [star_star]
  rw [add_sub_assoc, sub_add, add_mul]
  exact ⟨a.1, by rw [a.2.2, mul_assoc (probability_x n 0 (N s)) (U' s)], b.trans (le_add_of_nonneg_right (mul_nonneg d0 p)),
    b'.trans (le_add_of_nonneg_left (mul_nonneg c0 p))⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic
