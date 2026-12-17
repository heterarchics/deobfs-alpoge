import Proofs.valuation_eval_auxiliary
import Proofs.polynomial_interpolation_transfer

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.analytic_functions_and_graded_rings.A
open MvPolynomial Classical
open W (derivation_as_end)
open lie_adjugation_intertwining (modular_form_transforms filtration_pair support_function_maximizer_membership)
set_option maxSynthPendingDepth 3
variable {S : zeta_measure_structure}
theorem existence_of_cover_at_double_scale (few_optimal_unfold : divisibility_covering_bound) (h_algebraic_props : algebraic_properties) (commutator_span : existence_claim S) (vanishing_characterization : vanishing_characterization_analytic_functions_and_graded_rings) (h_aux_condition : auxiliary_condition_a S) (tan : auxiliary_condition_b S) (n : ℕ) : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.C.eval_at_n_from_valuation_extension_auxiliary_evaluations_3 S n (2 * n) := by
  obtain ⟨⟨_, h_aux_condition⟩, _, tan⟩ := And.intro (h_aux_condition n) (tan n)
  refine fun D Γ M w Ξ Y s 𝔇 β h bounded_of_succ c orthogonal_pair_4 sub d ⟨m, U, x₀, d', sd, p_lifts_to_ring, block_to_move_alt⟩ k j => ?_
  obtain ⟨x, δ, dl, fin_n_vector⟩ := commutator_span D Γ M w Ξ Y s 𝔇 β h c
  obtain ⟨cons_vector_def, col_defect_vanishes⟩ := h_aux_condition D Γ M w Ξ Y s 𝔇 β h x δ bounded_of_succ c dl fin_n_vector
  obtain ⟨_, few_optimal_unfold⟩ := few_optimal_unfold (derivation_as_end D)
  obtain ⟨-, w_of_EE_identity, d1, -, nz⟩ := weight_function_sieve_bilinear_intersection_axioms c
  obtain ⟨lv, -, y2, sum_x_coords, -⟩ := c.tag_of
  have theta_specialization := fun k r => ((h_algebraic_props D M w).2.2.2.2 Γ lv.2.2.2 k r).1
  have t1 : (1 : ℝ) ≤ k + j + 1 := le_add_of_nonneg_left (by positivity)
  have one_le_y_x : 1 ≤ Y ^ 2 := by nlinarith
  have one : ∀ i, ∃ (ρ : ℕ) (Λ : PerfectoidData D M w →ₗ[ℂ] Fin ρ → ℂ), (ρ : ℝ) ≤ d' i * ((k + j + 1) * Y ^ 2) ^ derivation_as_end D ∧ ∀ r ∈ upper_triangle_function M w Γ k,
      Λ r = 0 → ∀ y ∈ D.shifted_set (U i) (x₀ i), of_Over_pair (aeval x 𝔇) y ≠ 0 → frobenius_lift_framework.integrated D (of_Over_pair r) y j := fun i => by
    by_cases e : ∃ y ∈ D.shifted_set (U i) (x₀ i), of_Over_pair (aeval x 𝔇) y ≠ 0
    swap
    · exact ⟨0, 0, by rw [Nat.cast_zero]; positivity, fun _ _ _ y a b => absurd ⟨y, a, b⟩ e⟩
    obtain ⟨J, delta_x_expansion_sum, delta_eq_difference⟩ := tan D Γ M w Ξ Y s 𝔇 β h x δ bounded_of_succ c dl fin_n_vector _ _ (p_lifts_to_ring i).1 e
    obtain ⟨𝔭, hp⟩ : ∃ 𝔭 : Ideal (PerfectoidData D M w), ∀ r, r ∈ 𝔭 ↔ ∀ y ∈ D.shifted_set (U i) (x₀ i), of_Over_pair r y = 0 :=
      ⟨⨅ y : D.shifted_set (U i) (x₀ i), RingHom.ker (evaluation_equivariance ⟨y.1, y.2.1⟩ 1), fun r => Ideal.mem_iInf.trans
        ⟨fun a y b => (evaluation_eq_specialization b.1 r).trans (a ⟨y, b⟩), fun a y => (evaluation_eq_specialization y.2.1 r).symm.trans (a y y.2)⟩⟩
    obtain ⟨Λ, hΛ⟩ := few_optimal_unfold _ _ x δ 𝔇 _ fin_n_vector 𝔭 J (fun k => d' i * (w * k + 1) ^ D.product_height (U i) (x₀ i)) (fun a b l => by dsimp only; gcongr)
      (fun k g a b c l => (hp _).2 (delta_eq_difference k g a (fun y u => ⟨(hp _).1 b y u, fun l v => (hp _).1 (c l v) y u⟩) l))
      (fun k f a => ((p_lifts_to_ring i).2.2 (w * k) (fun l => of_Over_pair (f l)) fun l => (theta_specialization _ _ (a l)).1).imp fun a b => ⟨b.1, (hp _).2 fun y u => by
        simpa only [evaluation_eq_specialization u.1, map_sum, map_smul, smul_eq_mul] using b.2 y u⟩) k j
    refine ⟨_, Λ, ?_, fun r a b y u v => (col_defect_vanishes r ⟨y, u.1⟩ j).1 ((((normal_basis_exists _).choose_spec _ _ x δ 𝔇 _ fin_n_vector).2.2.2 _ _ _ cons_vector_def _ k j r a).2
      (evaluation_eq_specialization u.1 _ ▸ v) fun l e => (evaluation_eq_specialization u.1 _).symm.trans ((hp _).1 (hΛ r a b l e) y u))⟩
    generalize 𝔇.totalDegree - 1 = e at d1
    have kappa_injective : (0 : ℝ) ≤ k := k.cast_nonneg
    have ring_int_embedding : (0 : ℝ) ≤ j := j.cast_nonneg
    have a1 : (j : ℝ) ≤ (k + j + 1) * Y ^ 2 := by nlinarith
    have a2 : (w : ℝ) * (k + j * e) + 1 ≤ (k + j + 1) * Y ^ 2 := by
      nlinarith [mul_le_mul w_of_EE_identity (show (k : ℝ) + j * e ≤ (k + j) * Y by nlinarith) (by positivity) (by linarith)]
    push_cast
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le t1 one_le_y_x) delta_x_expansion_sum)) (by positivity)
    rw [pow_add]; gcongr
  choose ρ Λ l1 choice_q_H_pi_bound using one
  refine ⟨∑ i, ρ i, .pi fun t => .proj (finSigmaFinEquiv.symm t).2 ∘ₗ Λ (finSigmaFinEquiv.symm t).1, ?_, fun r a z b hb => ?_⟩
  · rw [Nat.cast_sum]
    refine (Finset.sum_le_sum fun i _ => l1 i).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, mul_pow, ← mul_assoc, pow_mul]
    have := (le_dim D).trans bounded_of_succ
    gcongr
  obtain ⟨i, γ, g, y, u, rfl⟩ := block_to_move_alt b hb
  refine ((vanishing_characterization D).2.2 Γ lv.2.2.2 _ _ (theta_specialization _ _ a).1 γ g y u.1 j).2 (choice_q_H_pi_bound i r a (funext fun t => ?_) y u fun e => nz _ (sub hb) ?_)
  · exact (finSigmaFinEquiv.symm.surjective.forall (p := fun u => Λ u.1 r u.2 = 0)).2 (congrFun z) ⟨i, t⟩
  · rw [← monic_polynomial_lifts_to_subring dl ⟨_, sum_x_coords (sub hb)⟩, ← evaluation_eq_specialization, (theta_specialization _ _ (aeval_homogeneous_in_V fin_n_vector fin_n_vector.indicator_vec.1)).1.2 γ g y u.1, e, mul_zero]
set_option maxHeartbeats 1000000 in
theorem existence_of_cover_with_bounded_constants {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (domain_quotient_transfer : transcendence_and_height_property) (pi_single_one_degree_bound : congruence_entry_bound) (analytic_framework_implies_fourier_decomposition : fourier_decomposition_existence) (h_valuation_3 : homogeneous_vanishing_condition) (h_algebraic_props : algebraic_properties) (commutator_span : existence_claim S) (vanishing_characterization : vanishing_characterization_analytic_functions_and_graded_rings) (h_aux_condition : auxiliary_condition_a S)
    (span : hypothesis_pairwise S) {n C₂ c₁ c₃ c₄ : ℕ} {c₂ : ℕ → ℕ} (_ : n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : C₂ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : c₁ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : c₃ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : c₄ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation)
    (growth_bound_data_exists : ∀ e, fast_growing_bounds_algebraic.galois_descent_iterated_bounds.C.apply_hypothesis_n_right e (c₂ e)) (hC : ∀ e ≤ n, c₂ e ≤ C₂) (vanishing_set_closure : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.C.eval_at_n_from_valuation_extension_auxiliary_evaluations_2 S n c₁) (abs : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.C.eval_at_n_from_valuation_extension_auxiliary_evaluations_3 S n c₃) (dimension_bound_from_chart_and_distortion : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.C.eval_at_n_from_valuation_extension_auxiliary_evaluations_5 n c₄) :
    ∃ c ≤ fast_growing_bounds_algebraic.A 20 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.galois_descent_iterated_bounds.C.eval_at_n_from_valuation_extension_auxiliary_evaluations_4 S n c := by
  obtain ⟨⟨_, h_aux_condition⟩, _, span⟩ := And.intro (h_aux_condition n) (span n)
  obtain ⟨c, quarter_min, hc⟩ := fast_growing_bounds_algebraic.gl_scaling_invariance.aeval_exponent_bound ((2 * (2 * .X + 2 * .X ^ c₁ + n ^ 2 * .X) ^ C₂ + 2 + (.X + 1) * .X) + .X * (.X * (2 * .X ^ c₄)) ^ n * .X ^ c₃ +
    .X * ((n + 1) * (.X ^ c₁ * .X ^ n ^ 2)))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at hc
  refine ⟨c, quarter_min.trans (by simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X, Nat.cast_id]; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound), fun D Γ M w Ξ Y s 𝔇 β h bounded_of_succ ch orthogonal_pair_4 sub h_function d Z R m k₀ hp ad_orthogonality lt => ?_⟩
  obtain ⟨x, δ, dl, fin_n_vector⟩ := commutator_span D Γ M w Ξ Y s 𝔇 β h ch
  obtain ⟨cons_vector_def, col_defect_vanishes⟩ := h_aux_condition D Γ M w Ξ Y s 𝔇 β h x δ bounded_of_succ ch dl fin_n_vector
  obtain ⟨Δ, h_smooth_obj, cl⟩ := vanishing_set_closure D Γ M w Ξ Y s 𝔇 β h x δ bounded_of_succ ch dl fin_n_vector
  obtain ⟨q, q0, span⟩ := span D Γ M w Ξ Y s 𝔇 β h x δ bounded_of_succ ch dl fin_n_vector
  replace abs := abs D Γ M w Ξ Y s 𝔇 β h bounded_of_succ ch orthogonal_pair_4 sub d ad_orthogonality
  obtain ⟨w_is_grade_zero, w_of_EE_identity, d1, hz, nz⟩ := weight_function_sieve_bilinear_intersection_axioms ch
  obtain ⟨lv, iterated_schwartz_lemma_alg_closed, y2, sum_x_coords, al⟩ := ch.tag_of
  obtain ⟨x', δ', h_symbol_coeff, common_energy_witness⟩ := commutator_span D _ M w Ξ Y s 𝔇 β h ⟨ch.emb, ch.growth_rate_existence, ⟨lv.1, lv.2.1, lv.2.2.1.trans lv.2.2.2, le_rfl⟩, iterated_schwartz_lemma_alg_closed, y2, sum_x_coords, al⟩
  obtain rfl : x = x' := funext fun i => Subtype.ext ((dl i).1.trans (h_symbol_coeff i).1.symm)
  generalize 𝔇.totalDegree - 1 = e at d1 fin_n_vector
  have theta_specialization := fun k r => ((h_algebraic_props D M w).2.2.2.2 Γ lv.2.2.2 k r).1
  have en := (le_dim D).trans bounded_of_succ
  have y0_in_domain_X : 0 ≤ Y := by linarith
  have one_le_y_x : 1 ≤ Y := by linarith
  have good_point_struct : (1 : ℝ) ≤ M := Nat.one_le_cast.2 lv.1
  have nonvanishing_exists : ∀ b : D.X, b.1 ∈ Ξ → evaluation_equivariance b 1 (aeval x 𝔇) ≠ 0 := fun b a => monic_polynomial_lifts_to_subring dl b 𝔇 ▸ nz _ a
  obtain ⟨Y₁, hY⟩ : ∃ Y₁, Y₁ = 2 * Y + 2 * Y ^ c₁ + n ^ 2 * Y := ⟨_, rfl⟩
  have eigenvalue_condition_pullback : Y ≤ Y₁ := by rw [hY, two_mul, add_assoc, add_assoc]; exact le_add_of_nonneg_right (by positivity)
  obtain ⟨m', φ, κ, N, C, K, op⟩ := growth_bound_data_exists (derivation_as_end D) _ _ x δ 𝔇 e fin_n_vector Δ _ Y₁ cl (fun μ => ⟨(hz μ).1, fun τ => ((hz μ).2 τ).trans
    (Real.exp_le_exp.2 eigenvalue_condition_pullback)⟩) (by
      have : Real.log (Δ * M ^ D.n ^ 2 : ℕ) ≤ Δ + n ^ 2 * Y := by
        obtain rfl | z := eq_or_ne Δ 0
        · simp; positivity
        rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (Nat.cast_ne_zero.2 z) (by positivity), Real.log_pow, Nat.cast_pow]
        exact add_le_add (Real.log_le_self Δ.cast_nonneg) (mul_le_mul (by gcongr) iterated_schwartz_lemma_alg_closed (Real.log_nonneg good_point_struct) (by positivity))
      linarith)
  have poly_q : Y₁ ^ c₂ (derivation_as_end D) ≤ Y₁ ^ C₂ := pow_le_pow_right₀ (one_le_y_x.trans eigenvalue_condition_pullback) (hC _ en)
  have P0 : 0 ≤ Y₁ ^ c₂ (derivation_as_end D) := pow_nonneg (y0_in_domain_X.trans eigenvalue_condition_pullback) _
  generalize Y₁ ^ c₂ (derivation_as_end D) = P at op P0 poly_q
  have bound_iterated : 2 * P + 2 + (Y + 1) * Y ≤ Y ^ c := by
    refine le_trans ?_ (hc Y y2)
    rw [← hY, add_assoc (_ + _ + _)]
    exact le_add_of_le_of_nonneg (by linarith) (by positivity)
  obtain ⟨𝒯, h_tower_exists⟩ : ∃ 𝒯 : Finset (Finset (vec_2 D.n ℝ)), ∀ T, T ∈ 𝒯 ↔ T ⊆ h_function ∧ ∃ h_dense_subspace : Finset _, R ≤ h_dense_subspace.card ∧ support_function_maximizer_membership D Γ Z h_dense_subspace ∧
      ∀ b ∈ h_dense_subspace, ∃ γ ∈ Γ, ∃ a ∈ T, a ∈ D.X ∧ b = multiplicative_action_instance γ a :=
    ⟨h_function.powerset.filter _, fun T => Finset.mem_filter.trans (and_congr_left' Finset.mem_powerset)⟩
  obtain ⟨C', pi_single_one_degree_bound⟩ := (pi_single_one_degree_bound (derivation_as_end D)).choose_spec _ _ x δ 𝔇 e fin_n_vector m' φ κ N P C K _ _ _ (orthogonal_pair_4.subtype (· ∈ D.X)) Y 𝒯.card op cons_vector_def P0 y0_in_domain_X
    fun b a => ⟨nonvanishing_exists b (sub (Finset.mem_subtype.1 a)), matrix_eval_commute dl b ▸ hp _ (Finset.mem_subtype.1 a)⟩
  obtain ⟨C'', analytic_framework_implies_fourier_decomposition⟩ := (analytic_framework_implies_fourier_decomposition (derivation_as_end D)).choose_spec _ _ x δ 𝔇 e fin_n_vector Ξ.card
  obtain ⟨t, ht⟩ := exists_nat_ge (C'' + C')
  obtain ⟨j₀, hj⟩ : ∃ j₀, j₀ = q * (t + k₀ + 1) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * (Z + 2) ^ c₄ * j₀ := ⟨_, rfl⟩
  have delta_x_expansion_sum : t + k₀ + 1 ≤ j₀ := hj ▸ Nat.le_mul_of_pos_left _ q0
  have delta_eq_difference : j₀ ≤ k := hk ▸ Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨ρ, Λ, product_triple_le, hΛ⟩ := abs k (m * k)
  have finsupp_of_tuple : (m + 1 + 1) * ρ < R * j₀ ^ derivation_as_end D := by
    have double_submodule_via_product : 2 ≤ Y + Z + m := by linarith [(Z.cast_nonneg : (0 : ℝ) ≤ Z), (m.cast_nonneg : (0 : ℝ) ≤ m)]
    have triple_product_of_t_minus_one_is_zero : Y ≤ Y + Z + m ∧ (m + 1 + 1 : ℝ) ≤ Y + Z + m ∧ (Z + 2 : ℝ) ≤ Y + Z + m := by
      refine ⟨?_, ?_, ?_⟩ <;> linarith [(Z.cast_nonneg : (0 : ℝ) ≤ Z), (m.cast_nonneg : (0 : ℝ) ≤ m)]
    have u4 := hc _ double_submodule_via_product
    generalize Y + Z + m = U at double_submodule_via_product triple_product_of_t_minus_one_is_zero u4 lt
    have u0 : 0 < U := by linarith
    have matrix_right_inverse : (k + (m * k : ℕ) + 1 : ℝ) ≤ U * (2 * U ^ c₄) * j₀ :=
      calc _ ≤ (m + 1 + 1) * (k : ℝ) := by push_cast; linarith [(Nat.one_le_cast.2 (by omega) : (1 : ℝ) ≤ k)]
        _ = (m + 1 + 1) * (2 * (Z + 2) ^ c₄) * (j₀ : ℝ) := by rw [hk]; push_cast; ring
        _ ≤ _ := by gcongr; exacts [triple_product_of_t_minus_one_is_zero.2.1, triple_product_of_t_minus_one_is_zero.2.2]
    have matrix_left_inverse : (U * (2 * U ^ c₄)) ^ derivation_as_end D ≤ (U * (2 * U ^ c₄)) ^ n := pow_le_pow_right₀ (by
      nlinarith [one_le_pow₀ (show 1 ≤ U by linarith) (n := c₄)]) en
    have ring_int_embedding : (0 : ℝ) < j₀ := Nat.cast_pos.2 (by omega)
    refine Nat.cast_lt (α := ℝ).1 ?_
    push_cast
    calc _ ≤ U * (d * (U * (2 * U ^ c₄) * j₀) ^ derivation_as_end D * U ^ c₃) := mul_le_mul triple_product_of_t_minus_one_is_zero.2.1 (product_triple_le.trans (by gcongr; exact triple_product_of_t_minus_one_is_zero.1))
          ρ.cast_nonneg u0.le
      _ = d * (U * (U * (2 * U ^ c₄)) ^ derivation_as_end D * U ^ c₃) * j₀ ^ derivation_as_end D := by ring
      _ ≤ d * U ^ c * j₀ ^ derivation_as_end D := by
        gcongr
        exact le_trans (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) (by gcongr)) (by positivity)) u4
      _ < _ := by gcongr
  obtain ⟨E, hE⟩ : ∃ E : Finset (vec_2 D.n ℝ) → Submodule ℂ (PerfectoidData D M w), ∀ T r, r ∈ E T ↔ ∀ b : D.X, b.1 ∈ T → r ∈ subring_def b (w * k) :=
    ⟨fun T => ⨅ (b : D.X) (_ : b.1 ∈ T), (subring_def b (w * k)).restrictScalars ℂ, fun T r => by simp [Submodule.mem_iInf]⟩
  obtain ⟨F, f1, f2, l_fixes_vector_c⟩ := pi_single_one_degree_bound k (m * k) (m + 1) ρ Λ (fun i => E (𝒯.equivFin.symm i)) m.succ_pos
    (span k (hk ▸ (hj ▸ dvd_mul_right q _).mul_left _)) (fun r a z b u => (col_defect_vanishes r b _).2 (hΛ r a z _ (Finset.mem_subtype.1 u))) fun i => by
      obtain ⟨-, h_dense_subspace, a1, a2, a3⟩ := (h_tower_exists _).1 (𝒯.equivFin.symm i).2
      obtain ⟨f, p1, p2⟩ := dimension_bound_from_chart_and_distortion D Γ M Z h_dense_subspace bounded_of_succ lv a2 j₀ (w * k) (le_trans (by
        rw [hk, mul_comm 2, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)) (Nat.le_mul_of_pos_left k w_is_grade_zero))
      choose r r1 r2 using fun i => mk lv (p1 i)
      have li : LinearIndependent ℂ ((E (𝒯.equivFin.symm i)).mkQ ∘ r) := Fintype.linearIndependent_iff.2 fun a z =>
        congrFun (p2 a fun b hb => by
          obtain ⟨γ, g, b, u, v, rfl⟩ := a3 b hb
          have m := sum_mem fun i (_ : i ∈ Finset.univ) => (upper_triangle_function M w Γ k).smul_mem (a i) (r1 i)
          refine eq_on_transfer (fun y u => ?_) (((vanishing_characterization D).2.2 Γ lv.2.2.2 _ _ (theta_specialization _ _ m).1 γ g b v _).2 ((col_defect_vanishes _ ⟨b, v⟩ _).1
            ((hE _ _).1 ((Submodule.Quotient.mk_eq_zero _).1 (.trans ?_ z)) _ u)))
          · simp only [evaluation_eq_specialization u, map_sum, map_smul, smul_eq_mul, r2]
          · exact (map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun _ _ => map_smul _ _ _))
      have le := Nat.succ_le_of_lt (finsupp_of_tuple.trans_le (Nat.mul_le_mul_right _ a1))
      refine ⟨r ∘ Fin.castLE le, fun i => r1 _, fun a z => funext (Fintype.linearIndependent_iff.1
        (li.comp _ (Fin.castLE_injective le)) a (.trans ?_ ((Submodule.Quotient.mk_eq_zero _).2 z)))⟩
      exact ((map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun _ _ => map_smul _ _ _)).symm
  refine ⟨k, by omega, of_Over_pair F, (theta_specialization _ _ f1.1).1, fun b a => (col_defect_vanishes F ⟨b, sum_x_coords (sub a)⟩ _).1 (f2 _ (Finset.mem_subtype.2 a)),
    fun h_dense_subspace a1 a2 a3 => ?_, fun j T a1 a2 => ?_, fun ⟨y, u, v⟩ => ?_⟩
  · by_contra! o
    have make_tuple : ∀ γ ∈ Γ, ∀ a, multiplicative_action_instance γ a ∈ D.X → a ∈ D.X := fun γ g a u => conjugate_sandwich_eq_id (lv.2.2.2 g) u
    refine (𝒯.equivFin.symm.surjective.forall (p := fun T => F ∉ E T)).2 l_fixes_vector_c ⟨h_function.filter fun a => ∃ γ ∈ Γ, multiplicative_action_instance γ a ∈ h_dense_subspace, (h_tower_exists _).2 ⟨Finset.filter_subset _ _,
      h_dense_subspace, a2, a3, fun b hb => ?_⟩⟩ ((hE _ _).2 fun b hb => ?_)
    · obtain ⟨γ, g, a, u, rfl⟩ := a1 hb
      exact ⟨γ, g, a, Finset.mem_filter.2 ⟨u, γ, g, hb⟩, make_tuple γ g a (a3 _ hb).1, rfl⟩
    · obtain ⟨γ, g, u⟩ := (Finset.mem_filter.1 hb).2
      exact (col_defect_vanishes F b _).2 (((vanishing_characterization D).2.2 Γ lv.2.2.2 _ _ (theta_specialization _ _ f1.1).1 γ g b b.2 _).1 (o _ u))
  · obtain ⟨G, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result⟩ := analytic_framework_implies_fourier_decomposition _ _ _ (T.subtype (· ∈ D.X)) N P _ k F j cons_vector_def ((Finset.card_subtype _ _).trans_le
      ((Finset.card_filter_le _ _).trans (Finset.card_le_card a1))) op.pos.1 P0 f1 fun b a =>
        ⟨nonvanishing_exists b (a1 (Finset.mem_subtype.1 a)), mt (col_defect_vanishes F b j).1 (a2 _ (Finset.mem_subtype.1 a))⟩
    have kappa_injective : (0 : ℝ) ≤ k := k.cast_nonneg
    have ring_int_embedding : (0 : ℝ) ≤ j := j.cast_nonneg
    refine ⟨_, of_Over_pair G, by push_cast; nlinarith, (theta_specialization _ _ g1).1, ((domain_quotient_transfer (derivation_as_end D)).choose_spec _ _ x δ 𝔇 e fin_n_vector).1 _ _ G g2 (fun τ χ a =>
      (eta2_over_eta3_cubed τ χ a).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity))) _ _ _ _ fun y u =>
      ⟨evaluation_equivariance ⟨y, u⟩ 1, (evaluation_eq_specialization u G).symm, matrix_eval_commute dl _⟩, fun b a => evaluation_eq_specialization (sum_x_coords (a1 a)) G ▸ analytic_zeta_polynomial_dependence_result _ (Finset.mem_subtype.2 a),
      fun y u i o => (col_defect_vanishes G ⟨y, u⟩ i).1 (integer_null_vector_existence_result _ i ((col_defect_vanishes F ⟨y, u⟩ _).2 o))⟩
    rw [show ((k : ℝ) + (m * k : ℕ)) * (P + (e + 1) * Y) / (m + 1 : ℕ) = k * (P + (e + 1) * Y) by push_cast; field_simp; ring]
    have real_commutation_property : (t : ℝ) ≤ k := Nat.cast_le.2 (by omega)
    nlinarith [mul_le_mul_of_nonneg_left bound_iterated (add_nonneg kappa_injective ring_int_embedding), mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right d1 y0_in_domain_X) kappa_injective,
      mul_nonneg ring_int_embedding P0, mul_nonneg ring_int_embedding (mul_nonneg y0_in_domain_X y0_in_domain_X), mul_nonneg ring_int_embedding y0_in_domain_X]
  obtain ⟨j, a1, Ψ, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := (h_valuation_3 (derivation_as_end D)).choose_spec _ _ x δ 𝔇 e fin_n_vector _ _ _
    ((Ξ.filter (frobenius_lift_framework.integrated D (of_Over_pair F) · k)).subtype (· ∈ D.X)) _ k F f1.1 cons_vector_def cl.1 (by omega) (fun z => v (by rw [evaluation_eq_specialization u, z, map_zero]))
    fun b a => (Finset.mem_filter.1 (Finset.mem_subtype.1 a)).imp (nonvanishing_exists b) (col_defect_vanishes F b k).2
  obtain ⟨g1, g2⟩ := ((h_algebraic_props D M w).2.2.2.2 _ le_rfl j _).1 (aeval_homogeneous_in_V common_energy_witness a3)
  refine ⟨w * j, _, ?_, g1, by_contra fun z => a2 (indep_2 fin_n_vector (Subtype.ext (g2.trans (funext fun p => ?_)) |>.trans (map_zero _).symm)),
    fun b a o => (evaluation_eq_specialization (sum_x_coords a) _).trans (a_le_t_minus_invR_times_J_with_Q _ (Finset.mem_subtype.2 (Finset.mem_filter.2 ⟨a, o⟩)))⟩
  · have v1 : Y ≤ Y * M := le_mul_of_one_le_right y0_in_domain_X good_point_struct
    have v2 : M ≤ Y * M := le_mul_of_one_le_left (by linarith) one_le_y_x
    refine le_trans (le_add_of_nonneg_of_le (by positivity) ?_) (hc _ (y2.trans v1))
    push_cast
    refine mul_le_mul (w_of_EE_identity.trans v1) ((Nat.cast_le.2 a1).trans ?_) j.cast_nonneg (by positivity)
    push_cast
    exact mul_le_mul (by gcongr) (mul_le_mul (h_smooth_obj.trans (by gcongr)) ((pow_le_pow_left₀ (by positivity) v2 _).trans
      (pow_le_pow_right₀ (one_le_y_x.trans v1) (by gcongr))) (by positivity) (by positivity)) (by positivity) (by positivity)
  · exact mul_eq_zero_of_right _ (not_not.1 fun a => z ⟨_, p.1.2, a⟩)
end almost_complex_lattice_automorphic.analytic_functions_and_graded_rings.A
