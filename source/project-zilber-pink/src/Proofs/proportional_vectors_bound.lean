import Proofs.bounded_moment_schwarz

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.lifting_condition_integrality_embedding_bounded
open Matrix almost_complex_lattice_automorphic.smoothness_elimination_density.K
open W (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar is_zariski_dense_subset derivation_as_end taylor_determinant)

theorem trivial_parameters {κ : Type} {a b : κ → ℂ} {i : κ} (n : a i ≠ 0) (h : ∀ l, b l * a i = b i * a l) : a ≠ 0 ∧ ∃ s : ℂ, b = s • a :=
  ⟨fun z => n (congrFun z i), b i / a i, funext fun l => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n, h]⟩

theorem lam : goal_b := fun commutator_x pr li n => by
  obtain ⟨c₁, li⟩ := li n
  obtain ⟨c, nu⟩ := rational_num_bound n c₁
  refine ⟨c, fun D r M w z Δ bounded_of_succ h_witness_87 E r' u β Q S B e_base_sequence hβ hQ property_embedding_monotone_in_R valuation_prime_not_dvd sp hS => ?_⟩
  obtain ⟨cd, ch⟩ := ex commutator_x hβ
  obtain ⟨-, M0, block_matrix_type, w_is_grade_zero, wr'⟩ := E.pos
  have en : derivation_as_end D ≤ n := ((Fintype.card_fin _).symm.trans_le (hβ.1.fintype_card_le_finrank.trans_eq (Module.finrank_fin_fun ℂ))).trans bounded_of_succ
  have twist_map := fun J => (pr D M w r z β J M0 block_matrix_type E.theta_specialization hβ).1
  have hΔ : Δ * M ^ D.n ^ 2 * w ^ derivation_as_end D ≤ (Δ + 1) ^ (1 + n ^ 2 + n) := by
    rw [pow_add, pow_add, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul Δ.le_succ ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right Δ.succ_pos
      (Nat.pow_le_pow_left bounded_of_succ 2)))) ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right Δ.succ_pos en))
  have one_point_weighted_sum_probabilistic_independence_bounds : (derivation_as_end D + 1) * ((Δ + 1) ^ (1 + n ^ 2 + n) * (derivation_as_end D + 1) ^ derivation_as_end D * 1) ≤ twist_unit n Δ :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right n.succ_pos en))))
  have eZ : derivation_as_end D + 1 ≤ twist_unit n Δ := (Nat.le_mul_of_pos_right _ (by positivity)).trans one_point_weighted_sum_probabilistic_independence_bounds
  have single_derivation : Δ + 1 ≤ twist_unit n Δ := ((Nat.le_self_pow (by omega) _).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans
    ((mul_one _).ge.trans (Nat.le_mul_of_pos_left _ (by omega))))).trans one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨V, all_entries_in_trivial_subring, h_bound_76, hV⟩ := nu Δ B e_base_sequence
  obtain ⟨V₀, h_nu_zero, h_v0_property_2, v_bound⟩ := nu Δ 0 le_rfl
  generalize twist_unit n Δ = Z at one_point_weighted_sum_probabilistic_independence_bounds eZ single_derivation all_entries_in_trivial_subring h_nu_zero
  have cone_span_set : w ≤ Z := by omega
  have rZ : r ≤ Z := by omega
  have index_three : ∀ V : ℝ, 0 ≤ V → 0 ≤ card_le_two_pow_T n V := fun V h => by unfold card_le_two_pow_T bound_iterated; positivity
  have h_poly_bound_5 : Z * (Z * Z + 1) + (Z * (Z * Z + 1) + Z * (Z * (Z * (Z * Z)))) ≤ Q := le_trans (Nat.cast_le (α := ℝ).1 (by
    have := index_three V₀ h_v0_property_2
    rw [add_zero] at v_bound
    push_cast
    exact le_trans (by gcongr) ((le_add_of_nonneg_left (by positivity)).trans v_bound))) hQ
  have mZ : w * (derivation_as_end D + 1) + 1 ≤ Z * Z + 1 := by gcongr
  have m0 : 0 < w * (derivation_as_end D + 1) + 1 := Nat.succ_pos _
  have h_ker_eq := Nat.mul_le_mul cone_span_set mZ
  have x_param_var : w * Z ≤ Z * (Z * Z + 1) := Nat.mul_le_mul cone_span_set ((Nat.le_mul_self Z).trans (Nat.le_succ _))
  choose! t t0 ht using fun y m => (hS y m).1.2
  obtain ⟨I, hI⟩ := E.derivative_injectivity β hβ _ (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V (D := D))
  obtain ⟨d, d1, G, g1, ⟨x, hx, g2⟩, eta2_over_eta3_cubed⟩ := theta_proportionality ch E property_embedding_monotone_in_R (fun y m => ⟨t0 y m, fun i => W.matrix_determinant_and_nullspace.mono (ht y m i) h_bound_76⟩) hΔ one_point_weighted_sum_probabilistic_independence_bounds (by omega) all_entries_in_trivial_subring en hI
    rZ eZ fun J => (twist_map J).1.1
  have determinant_nat_abs := Nat.mul_le_mul cone_span_set (Nat.mul_le_mul cone_span_set d1)
  have triple_y_one_one_y_inv : ∀ i, D.symplectic_change_of_basis M _ (u · i) := fun i => (sp _).2 ⟨Pi.single i 1, fun y _ => (single_one_dotProduct i _).symm⟩
  have good_dim := E.dim M _ _ _ M0 triple_y_one_one_y_inv valuation_prime_not_dvd
  have kernel_vanishes_on_range_complement := e_base_sequence.trans h_bound_76
  have matrix_map_subtype : ∀ {a : ℕ}, a ≤ Z → (a : ℝ) ≤ V := fun h => (Nat.cast_le.2 h).trans all_entries_in_trivial_subring
  have eval_subst_valuation : 1 ≤ V := Nat.cast_one.symm.trans_le (matrix_map_subtype (by omega))
  have range_e_mulvec_iff_fixed : ((w * (derivation_as_end D + 1) + 1 : ℕ) : ℝ) ≤ V * V + 1 := (Nat.cast_le.2 mZ).trans (by push_cast; gcongr)
  have eventually_relation_at_top : ((w * (w * (derivation_as_end D + 1) + 1) : ℕ) : ℝ) ≤ V * (V * V + 1) := (Nat.cast_le.2 h_ker_eq).trans (by push_cast; gcongr)
  have radius_volume_bound : (r' : ℝ) ≤ V * V ^ n ^ 2 * (V * (V * V + 1) + 1) ^ n := (Nat.cast_le.2 good_dim).trans (by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_succ]
    exact mul_le_mul (mul_le_mul (matrix_map_subtype (by omega)) ((pow_le_pow_left₀ (by positivity) (matrix_map_subtype (by omega)) _).trans (pow_le_pow_right₀ eval_subst_valuation
      (Nat.pow_le_pow_left bounded_of_succ 2))) (by positivity) kernel_vanishes_on_range_complement) ((pow_le_pow_left₀ (by positivity) (add_le_add eventually_relation_at_top le_rfl) _).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) en)) (by positivity) (by positivity))
  have p1 : 0 ≤ V * (V * (V * bound_iterated (n + 2) V + V)) := by unfold bound_iterated; positivity
  have p2 : B ≤ (V * V + 1) * V := h_bound_76.trans (le_mul_of_one_le_left kernel_vanishes_on_range_complement (le_add_of_nonneg_left (by positivity)))
  have L : ∀ (κ : Type) [Fintype κ] (h g : vec_2 D.n ℝ → κ → ℂ) (k' : ℕ), (Fintype.card κ : ℝ) ≤ V ^ (n + 1) →
      w * (w * (derivation_as_end D + 1) + 1) + w * k' ≤ Q → (∀ j, bounded_moment_condition M w k' S t (g · j) (card_le_two_pow_T n V) ∧ D.symplectic_change_of_basis M (w * (w * (derivation_as_end D + 1) + 1)) (h · j)) →
      (∀ y ∈ D.X, ∃ i, h y i ≠ 0 ∧ ∀ l, g y l * h y i = g y i * h y l) → (∃ y ∈ D.X, ∃ i, g y i ≠ 0) → ∃ lam : ℂ, lam ≠ 0 ∧
        ∀ y ∈ S, ∀ s : ℂ, (∀ i, bounded_integral_element_conjecture_hypothesis_coercions B (s * u y i)) → ∀ j, bounded_integral_element_conjecture_hypothesis_coercions ((Δ + B + 2) ^ c) (s * (lam * h y j)) := fun κ _ h g k' a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ⟨y, hy, i, ackermann_bound_by_A⟩ => by
    have e := (Fintype.equivFin κ).symm
    obtain ⟨lam, a, p_adic_prime_nonzero, l1, choice_q_H_pi_bound⟩ := li D r M w z Δ bounded_of_succ h_witness_87 E _ r' _ u (fun y j => h y (e j)) (fun y j => g y (e j)) (w * k') S _ (index_three V kernel_vanishes_on_range_complement)
      ⟨property_embedding_monotone_in_R.1, fun k l => property_embedding_monotone_in_R.2 k (l.trans a2)⟩ triple_y_one_one_y_inv valuation_prime_not_dvd (fun j => ⟨(a3 _).1.1, (sp _).1 (a3 _).2⟩) (fun y hy => by
        obtain ⟨i, bound_iterated, k_leq_R_bound⟩ := a_le_t_minus_invR_times_J_with_Q y hy
        obtain ⟨i, rfl⟩ := e.surjective i
        exact trivial_parameters (i := i) bound_iterated fun l => k_leq_R_bound _) ⟨y, hy, fun o => ackermann_bound_by_A ((congrArg _ (e.apply_symm_apply i)).symm.trans (congrFun o _))⟩
      fun y m => ⟨(hS y m).2.imp_right (Exists.imp fun s => And.imp_right fun k i => W.matrix_determinant_and_nullspace.mono (k i) (p2.trans (le_add_of_nonneg_left p1))),
        fun o => ⟨o, _, pow_ne_zero k' (t0 y m), fun j => (a3 _).1.2 y m⟩⟩
    refine ⟨lam, p_adic_prime_nonzero, fun y m s hs j => ?_⟩
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [choice_q_H_pi_bound y (property_embedding_monotone_in_R.1 m) j, ← smul_eq_mul, ← dotProduct_smul]
    have := index_three V kernel_vanishes_on_range_complement
    have := matrix_map_subtype (a := Δ) (by omega)
    exact W.matrix_determinant_and_nullspace.mono (dot_product (l1 j) (u := s • u y) hs) (le_trans (add_le_add radius_volume_bound (add_le_add (by gcongr) h_bound_76))
      ((le_add_of_nonneg_right (by positivity)).trans hV))
  have integer_matrix_norm_bound : ∀ y ∈ D.X, ∃ i, z y i ≠ 0 := fun y hy => Function.ne_iff.1 fun o => let ⟨J, left_kernel_of_one_minus_eps⟩ := E.derivative_injectivity β hβ y hy
    left_kernel_of_one_minus_eps (det_eq_zero_of_column_eq_zero 0 fun j => congrFun o (J j))
  have frobenius_lift_degree_bound_result : ∀ i, D.symplectic_change_of_basis M (w * (w * (derivation_as_end D + 1) + 1)) fun y => z y i ^ (w * (derivation_as_end D + 1) + 1) := fun i => by
    rw [mul_comm w]; exact power_of_bounded_function_q_submodule_and_formal_series (E.theta_specialization i) _
  obtain ⟨l₁, n₁, h₁⟩ := L (Fin r) (fun y i => z y i ^ (w * (derivation_as_end D + 1) + 1)) (fun y i => z y i ^ (w * (derivation_as_end D + 1) + 1)) (w * (derivation_as_end D + 1) + 1)
    (by rw [Fintype.card_fin]; exact (matrix_map_subtype rZ).trans (le_self_pow₀ eval_subst_valuation n.succ_ne_zero)) (by omega) (fun i => ⟨⟨frobenius_lift_degree_bound_result i, fun y m => by
      rw [← mul_pow]
      exact W.matrix_determinant_and_nullspace.mono (W.matrix_determinant_and_nullspace.pow (ht y m i) _) ((mul_le_mul range_e_mulvec_iff_fixed h_bound_76 e_base_sequence (by positivity)).trans (le_add_of_nonneg_left p1))⟩, frobenius_lift_degree_bound_result i⟩)
    (fun y hy => (integer_matrix_norm_bound y hy).imp fun i o => ⟨pow_ne_zero _ o, fun l => mul_comm _ _⟩) ⟨x, hx, (integer_matrix_norm_bound x hx).imp fun i o => pow_ne_zero _ o⟩
  obtain ⟨l₂, n₂, h₂⟩ := L (Fin (derivation_as_end D + 1) → Fin r) (fun y J => taylor_determinant D β (fun x => z x ∘ J) y ^ w) (fun y J => G J y ^ w) (w * d) (by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      exact (pow_le_pow_left₀ (by positivity) (matrix_map_subtype rZ) _).trans (pow_le_pow_right₀ eval_subst_valuation (by omega))) (by omega)
    (fun J => ⟨((g1 J).pow w).mono ((mul_le_mul_of_nonneg_right (matrix_map_subtype cone_span_set) (by unfold bound_iterated; positivity)).trans
      (le_add_of_nonneg_right (by positivity))), power_of_bounded_function_q_submodule_and_formal_series (twist_map J) w⟩)
    (fun y hy => (E.derivative_injectivity β hβ y hy).imp fun J o => ⟨pow_ne_zero _ o, fun J' => by rw [← mul_pow, ← mul_pow, eta2_over_eta3_cubed J' J y hy]⟩)
    ⟨x, hx, I, pow_ne_zero _ g2⟩
  refine ⟨l₂ / l₁, hβ, div_ne_zero n₂ n₁, S, property_embedding_monotone_in_R, fun y m => ?_⟩
  obtain ⟨-, s, s0, hs⟩ := (hS y m).2
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (s * l₁) m0
  refine ⟨l, fun o => mul_ne_zero s0 n₁ (by rw [← hl, o, zero_pow m0.ne']), fun i => factorization_exponent_stability_result m0 (by positivity) ?_, fun J => ?_⟩
  · rw [mul_pow, hl, mul_assoc]
    exact h₁ y m s hs i
  · rw [hl, mul_assoc, ← mul_assoc l₁, mul_div_cancel₀ _ n₁]
    exact h₂ y m s hs J

end almost_complex_lattice_automorphic.smoothness_elimination_density.lifting_condition_integrality_embedding_bounded
