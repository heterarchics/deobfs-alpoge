import Proofs.analytic_polynomial_approximation_2
import Proofs.bounded_lattice_approximation_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.bounded_approximation_properties_2
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Matrix Complex Metric
open lie_adjugation_intertwining.analytic_with_poly_derivatives (of_Over_pair matrix_vec_mul_norm_bound)
variable {D : data_bundle_almost_complex_lattice_automorphic} {b : ℕ}

theorem matrix_entry_bound_bounded_approximation_properties_2_3 (f_preserves_bound : 4 ≤ b) (l : D.n ≤ b) (h : ∀ y ∈ D.X, let T := b * (1 + ‖y‖) ^ 2
    (∀ x, ‖x‖ ^ 2 ≤ T * (x ⬝ᵥ D.real_quadratic_operator y *ᵥ x)) ∧ ∀ i j, |D.real_quadratic_operator y i j| ≤ T) (U y N v) (o : D.compatible_tau_lie U y) (p : D.projection_structure_step_filtration_projection U N v) (i j) :
    |(v i j : ℝ)| ≤ N * (b * (1 + ‖y‖)) ^ b := by
  obtain ⟨h1, h2⟩ := h y o.1
  obtain ⟨m, z⟩ := p.2 (Pi.single j 1)
  have k := bounded_lattice_approximation.span_map_eq_map_span (toLinearMap₂' ℝ (transpose_relation D.L ℝ) (int_to_rat_coe ((N : ℚ) • cast_vec_int_to_rat (Pi.single j 1) - cast_vec_int_to_rat (v *ᵥ Pi.single j 1)))) ⊥ (fun a ha => by
    rw [toLinearMap₂'_apply', bounded_lattice_approximation.dot_prod_coe_commute, z a ha]; simp) (bounded_lattice_approximation.mulVec_mem_extension o (bounded_lattice_approximation.toR_mem_span_toR m))
  have e : |(v i j : ℝ)| ≤ ‖int_to_rat_coe (cast_vec_int_to_rat (v *ᵥ Pi.single j 1))‖ := le_of_eq_of_le (by simp [int_to_rat_coe, cast_vec_int_to_rat]) (norm_le_pi_norm _ i)
  rw [toLinearMap₂'_apply', Submodule.mem_bot, ← neg_eq_zero, ← bounded_lattice_approximation.bilinear_form_antisymmetry_bounded_lattice_approximation, show int_to_rat_coe ((N : ℚ) • cast_vec_int_to_rat (Pi.single j 1) -
    cast_vec_int_to_rat (v *ᵥ Pi.single j 1)) = Pi.single j (N : ℝ) - int_to_rat_coe (cast_vec_int_to_rat (v *ᵥ Pi.single j 1)) from funext fun a => by
      by_cases c : a = j <;> simp [int_to_rat_coe, cast_vec_int_to_rat, c], sub_dotProduct, single_dotProduct, sub_eq_zero] at k
  generalize int_to_rat_coe (cast_vec_int_to_rat (v *ᵥ Pi.single j 1)) = w at k e
  have bound_iterated : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (le_trans (by decide) f_preserves_bound)
  have n : (D.n : ℝ) ≤ b ^ 2 := (Nat.cast_le.2 l).trans (le_self_pow₀ bound_iterated two_ne_zero)
  have q : D.n * (b * (1 + ‖y‖) ^ 2) ^ 2 ≤ (b * (1 + ‖y‖)) ^ b := ((mul_le_mul_of_nonneg_right n (by positivity)).trans_eq (by ring)).trans
    (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le bound_iterated (le_add_of_nonneg_right (norm_nonneg y))) f_preserves_bound)
  have spec_condition_a : 0 ≤ b * (1 + ‖y‖) ^ 2 := by positivity
  replace h1 := h1 w
  generalize b * (1 + ‖y‖) ^ 2 = T at h1 h2 q spec_condition_a
  have s : (D.real_quadratic_operator y *ᵥ w) j ≤ D.n * (T * ‖w‖) := (Finset.sum_le_card_nsmul Finset.univ (fun a => D.real_quadratic_operator y j a * w a) _ fun a _ =>
    (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul (h2 j a) (norm_le_pi_norm w a) (abs_nonneg _) spec_condition_a))).trans_eq (by simp)
  have t := h1.trans (mul_le_mul_of_nonneg_left (k.symm.trans_le (mul_le_mul_of_nonneg_left s N.cast_nonneg)) spec_condition_a)
  refine e.trans (le_trans (le_of_not_gt fun c => ?_) (mul_le_mul_of_nonneg_left q N.cast_nonneg))
  linarith [mul_pos (lt_of_le_of_lt (by positivity) c) (sub_pos.2 c)]

theorem ad_orthogonality {E V W : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (a : E →L[ℂ] V →L[ℂ] V) (F : V →L[ℂ] W) {e : E} {y : V} {x b : ℝ} (x1 : 1 ≤ x)
    (ha : ‖a‖ ≤ x) (he : ‖e‖ ≤ 1) (hF : ‖F‖ ≤ x) (hy : ‖y‖ ≤ x) (hb : 200 * x ^ 4 ≤ b) (z : a e y = 0) {q M : E → V →L[ℂ] V}
    (hq : ∀ g, q g = (2 : ℂ)⁻¹ • (I • 1 - a g)) (hM : ∀ g, M g = q g * a g * (q e * a e) + (1 - q g * a g) * (1 - q e * a e))
    (m1 : M e = 1) {Φ : E → W} (hΦ : ∀ g, Φ g = F (I • Ring.inverse (M g) (q g (a g y)))) : DifferentiableOn ℂ Φ (ball e b⁻¹) ∧
      (∀ g ∈ ball e b⁻¹, IsUnit (M g) ∧ ‖Φ g‖ ≤ b * ‖g - e‖) ∧ ∀ d, fderiv ℂ Φ e d = F (I • q e (a d y)) := by
  have delta_le_v0_times_two_pow_T : 1 ≤ x ^ 4 := one_le_pow₀ x1
  have c0_prime_bound : 1 ≤ x ^ 2 := one_le_pow₀ x1
  have index_three : 0 < b := by linarith
  have n1 : ‖(1 : V →L[ℂ] V)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities := a.differentiable
  have dq : Differentiable ℂ q := by rw [funext hq]; fun_prop
  have matrix_fderiv : Differentiable ℂ M := by rw [funext hM]; fun_prop
  have bound_iterated : ∀ g ∈ ball e 1, ‖q g‖ ≤ 2 * x ∧ ‖q g * a g‖ ≤ 4 * x ^ 2 ∧ ‖1 - q g * a g‖ ≤ 5 * x ^ 2 := fun g m => by
    have u : ‖a g‖ ≤ x * 2 := a.le_of_opNorm_le_of_le ha (by linarith [norm_sub_norm_le g e, mem_ball_iff_norm.1 m])
    have v : ‖q g‖ ≤ 2 * x := by
      have := norm_sub_le (I • (1 : V →L[ℂ] V)) (a g)
      rw [norm_smul, norm_I] at this
      rw [hq, norm_smul, norm_inv, Complex.norm_two]
      linarith
    have w : ‖q g * a g‖ ≤ 4 * x ^ 2 := (norm_mul_le_of_le v u).trans_eq (by ring)
    exact ⟨v, w, (norm_sub_le _ _).trans (by linarith)⟩
  have k_leq_R_bound : ∀ g ∈ ball e b⁻¹, g ∈ ball e 1 ∧ ‖1 - M g‖ ≤ 2⁻¹ := fun g m => by
    have u := ball_subset_ball (inv_le_one_of_one_le₀ (by linarith)) m
    have o := bound_iterated e (mem_ball_self one_pos)
    have v := lie_adjugation_intertwining.analytic_with_poly_derivatives.automorphic_form_bound (B := 41 * x ^ 4) one_pos matrix_fderiv.differentiableOn (fun g m => (congrArg _ (hM g)).trans_le ((norm_add_le_of_le
      (norm_mul_le_of_le (bound_iterated g m).2.1 o.2.1) (norm_mul_le_of_le (bound_iterated g m).2.2 o.2.2)).trans_eq (by ring))) u
    have w := mem_ball_iff_norm.1 m
    rw [← mul_one b⁻¹, lt_inv_mul_iff₀ index_three] at w
    rw [m1, norm_sub_rev (M g)] at v
    exact ⟨u, by linarith [mul_le_mul_of_nonneg_right hb (norm_nonneg (g - e))]⟩
  have card_le_two_pow_T : ∀ g ∈ ball e b⁻¹, IsUnit (M g) := fun g m =>
    sub_sub_cancel 1 (M g) ▸ isUnit_one_sub_of_norm_lt_one ((k_leq_R_bound g m).2.trans_lt (by norm_num))
  have discriminant_of_z : ∀ g ∈ ball e b⁻¹, DifferentiableAt ℂ (fun g => F ∘L (I • (Ring.inverse (M g) * q g))) g := fun g m =>
    (differentiableAt_const F).clm_comp ((((matrix_fderiv g).inverse (card_le_two_pow_T g m)).mul (dq g)).const_smul I)
  have phi_equiv_frame : Φ = fun g => (F ∘L (I • (Ring.inverse (M g) * q g))) (a.flip y g) := funext hΦ
  refine ⟨fun g m => phi_equiv_frame ▸ ((discriminant_of_z g m).clm_apply (a.flip y).differentiableAt).differentiableWithinAt, fun g m => ⟨card_le_two_pow_T g m, ?_⟩, fun d => ?_⟩
  · have u : ‖Ring.inverse (M g)‖ ≤ 2 := by
      have := norm_add_le_of_le n1 (norm_mul_le_of_le (k_leq_R_bound g m).2 (le_refl ‖Ring.inverse (M g)‖))
      rw [sub_mul, one_mul, Ring.mul_inverse_cancel _ (card_le_two_pow_T g m), add_sub_cancel] at this
      linarith
    have v := (a (g - e)).le_of_opNorm_le_of_le (a.le_of_opNorm_le ha (g - e)) hy
    rw [map_sub, _root_.sub_apply, z, sub_zero] at v
    have w := ContinuousLinearMap.le_of_opNorm_le_of_le _ u ((q g).le_of_opNorm_le_of_le (bound_iterated g (k_leq_R_bound g m).1).1 v)
    rw [hΦ]
    refine (F.le_of_opNorm_le_of_le hF (le_of_eq_of_le (by rw [norm_smul, norm_I, one_mul]) w)).trans ?_
    linarith [mul_le_mul_of_nonneg_right hb (norm_nonneg (g - e)), mul_nonneg (zero_le_one.trans delta_le_v0_times_two_pow_T) (norm_nonneg (g - e))]
  · rw [phi_equiv_frame, ((discriminant_of_z e (mem_ball_self (inv_pos.2 index_three))).hasFDerivAt.clm_apply (a.flip y).hasFDerivAt).fderiv]
    simp [z, m1]

theorem local_solution_with_derivative (c : group_action_analytic_solution.chart_data_structure D) {G : Matrix (Fin c.N) (Fin D.n) ℂ} {R R' X b : ℝ} (sum_bounded_by_next_growth : 0 ≤ R) (opaque_implication_3 : 0 ≤ R') (s : ∀ i j k, |(D.L.c i j k : ℝ)| ≤ R)
    (one_le_y_x : ‖unit_conjugate D.y₀‖ ≤ R + 1) (h_main_conjunction : G * c.B = 1) (G2 : ∀ i j, ‖G i j‖ ≤ R') (hX : X = D.n * (D.n * R * (D.n * (R + 1))) + D.n * R' + (R + 1))
    (hb : 200 * X ^ 4 ≤ b) : ∃ (Φ : (Fin D.n → Fin D.n → ℂ) → Fin c.N → ℂ) (T : vec_2 D.n ℂ →ₗ[ℂ] Fin c.N → ℂ), 0 < b⁻¹ ∧ 0 < b ∧
    DifferentiableOn ℂ Φ (ball (of_Over_pair 1) b⁻¹) ∧ (∀ h ∈ ball (of_Over_pair 1) b⁻¹, ‖Φ h - c.cd D.y₀‖ ≤ b * ‖h - of_Over_pair 1‖) ∧
    (∀ Z, fderiv ℂ Φ (of_Over_pair 1) (of_Over_pair (ad D.L ℂ Z)) = T Z ∧ c.B *ᵥ T Z = D.pm D.y₀ *ᵥ Z) ∧
    ∀ h, matrix_entrywise_analytic_complex_structure_analytic_matrices.uniformly_expressible_family D h → of_Over_pair (h.map ofReal) ∈ ball (of_Over_pair 1) b⁻¹ → c.pt (Φ (of_Over_pair (h.map ofReal))) = h *ᵥ D.y₀ := by
  have m0 := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V (D := D)
  have t1 : (0 : ℝ) ≤ D.n * (D.n * R * (D.n * (R + 1))) := by positivity
  have t2 : (0 : ℝ) ≤ D.n * R' := by positivity
  have schwarz_form_and_metric_smoothness : 0 < X := by linarith
  have index_three : 0 < b := lt_of_lt_of_le (by positivity) hb
  obtain ⟨f, hf⟩ : ∃ f : (Fin D.n → Fin D.n → ℂ) →ₗ[ℂ] vec_2 D.n ℂ →ₗ[ℂ] vec_2 D.n ℂ, ∀ g v, f g v = ad D.L ℂ (of g *ᵥ unit_conjugate D.y₀) *ᵥ v :=
    ⟨toLin'.toLinearMap ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ ∘ₗ LinearMap.applyₗ (unit_conjugate D.y₀) ∘ₗ toLin'.toLinearMap ∘ₗ (ofLinearEquiv ℂ).toLinearMap, fun _ _ => rfl⟩
  have fb : ∀ g v, ‖f g v‖ ≤ X * ‖g‖ * ‖v‖ := fun g v => by
    have u := (matrix_vec_mul_norm_bound (M := of g) (norm_nonneg g) (fun i j => (norm_le_pi_norm (g i) j).trans (norm_le_pi_norm g i)) _).trans
      (mul_le_mul_of_nonneg_left one_le_y_x (by positivity))
    rw [hf]
    generalize of g *ᵥ unit_conjugate D.y₀ = w at u
    have := matrix_vec_mul_norm_bound (M := ad D.L ℂ w) (by positivity) (fun i j => le_of_eq_of_le (by
      simp [ad, Matrix.sum_apply, mulVec, dotProduct, mul_comm]) ((norm_le_pi_norm _ ()).trans ((matrix_vec_mul_norm_bound (M := of fun _ k =>
        (D.L.c k i j : ℂ)) sum_bounded_by_next_growth (fun _ k => (norm_intCast _).trans_le (s k i j)) w).trans
          (mul_le_mul_of_nonneg_left u (by positivity))))) v
    rw [Fintype.card_fin] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right (show
      D.n * (D.n * R * (D.n * (R + 1))) ≤ (X : ℝ) by linarith) (norm_nonneg g))) (norm_nonneg v))
  obtain ⟨a, a1, a2⟩ : ∃ a : (Fin D.n → Fin D.n → ℂ) →L[ℂ] vec_2 D.n ℂ →L[ℂ] vec_2 D.n ℂ, ‖a‖ ≤ X ∧ ∀ g v,
      a (of_Over_pair g) v = ad D.L ℂ (g *ᵥ unit_conjugate D.y₀) *ᵥ v := ⟨f.mkContinuous₂ X fb, f.mkContinuous₂_norm_le schwarz_form_and_metric_smoothness.le fb, fun g => hf _⟩
  obtain ⟨F, f1, f2⟩ : ∃ F : vec_2 D.n ℂ →L[ℂ] Fin c.N → ℂ, ‖F‖ ≤ X ∧ ∀ v, F v = G *ᵥ v := ⟨_, G.mulVecLin.mkContinuous_norm_le schwarz_form_and_metric_smoothness.le
    fun v => (matrix_vec_mul_norm_bound opaque_implication_3 G2 v).trans (mul_le_mul_of_nonneg_right (by rw [Fintype.card_fin]; linarith) (norm_nonneg v)), fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : _ → vec_2 D.n ℂ →L[ℂ] vec_2 D.n ℂ, ∀ g, q g = (2 : ℂ)⁻¹ • (I • 1 - a g) := ⟨_, fun _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : _ → vec_2 D.n ℂ →L[ℂ] vec_2 D.n ℂ, ∀ g, M g = q g * a g * (q (of_Over_pair 1) * a (of_Over_pair 1)) +
    (1 - q g * a g) * (1 - q (of_Over_pair 1) * a (of_Over_pair 1)) := ⟨_, fun _ => rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : _ → Fin c.N → ℂ, ∀ g, Φ g = F (I • Ring.inverse (M g) (q g (a g (unit_conjugate D.y₀)))) := ⟨_, fun _ => rfl⟩
  have q_bracket_bound : ∀ g v, q g v = (2 : ℂ)⁻¹ • (I • v - a g v) := fun g v => by rw [hq]; rfl
  have e1 : (1 : sq_matrix D.n ℝ).map ofReal = 1 := Matrix.map_one _ ofReal_zero ofReal_one
  have p1 : ∀ (g : sq_matrix D.n ℝ) v, q (of_Over_pair (g.map ofReal)) (a (of_Over_pair (g.map ofReal)) v) = D.pm (g *ᵥ D.y₀) *ᵥ v := fun g v => by
    rw [q_bracket_bound, a2, a2, ← mat_vec_mul_commutes_real_embedding, data_bundle_almost_complex_lattice_automorphic.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]; rfl
  have p0 := p1 1
  rw [e1, one_mulVec] at p0
  have p2 : ∀ (g : sq_matrix D.n ℝ) v, M (of_Over_pair (g.map ofReal)) v = (D.pm (g *ᵥ D.y₀) * D.pm D.y₀ + (1 - D.pm (g *ᵥ D.y₀)) * (1 - D.pm D.y₀)) *ᵥ v :=
    fun g v => by
      simp only [hM, _root_.add_apply, ContinuousLinearMap.mul_apply, _root_.sub_apply,
        ContinuousLinearMap.one_apply, p0, p1, add_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec]
  obtain ⟨d1, d2, d3⟩ := ad_orthogonality a F (e := of_Over_pair 1) (show (1 : ℝ) ≤ X by linarith) a1 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by rw [of_Over_pair, one_apply]; split_ifs <;> simp) f1 (by linarith) hb
    (by rw [a2, one_mulVec, ad_self_zero]) hq hM (ContinuousLinearMap.ext fun v => by
      rw [← e1, p2]
      simp only [add_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub, transfer_structure_congruence.Ab.pm_y0_idempotent m0, ContinuousLinearMap.one_apply]
      abel) hΦ
  have two_pow_le_ack_three : ∀ g : sq_matrix D.n ℝ, g *ᵥ D.y₀ ∈ D.X → of_Over_pair (g.map ofReal) ∈ ball (of_Over_pair 1) (b : ℝ)⁻¹ → Φ (of_Over_pair (g.map ofReal)) = c.cd (g *ᵥ D.y₀) :=
    fun g u m => by
      have k := fun w => (p2 g _).symm.trans (ContinuousLinearMap.ext_iff.1 (Ring.mul_inverse_cancel _ (d2 _ m).1) w)
      have i := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 fun w => ⟨_, k w⟩))
      rw [hΦ, p1, f2, ← one_mulVec (c.cd _), ← h_main_conjunction, ← mulVec_mulVec, (c.bij.2 _ u).2.2]
      exact congrArg (fun w => G *ᵥ I • w) ((one_mulVec _).symm.trans ((congrArg (· *ᵥ _) i.symm).trans ((mulVec_mulVec _ _ _).symm.trans
        (congrArg _ (k _)))))
  have pow_four_le_two_pow := two_pow_le_ack_three 1 (by rwa [one_mulVec]) (e1.symm ▸ mem_ball_self (inv_pos.2 index_three))
  have ad_H_is_diagonalizable := (d2 _ (mem_ball_self (inv_pos.2 index_three))).2
  rw [e1, one_mulVec] at pow_four_le_two_pow
  rw [sub_self, norm_zero, mul_zero, norm_le_zero_iff, pow_four_le_two_pow] at ad_H_is_diagonalizable
  refine ⟨Φ, G.mulVecLin ∘ₗ (D.pm D.y₀).mulVecLin, inv_pos.2 index_three, index_three, d1, fun g m => by rw [ad_H_is_diagonalizable, sub_zero]; exact (d2 g m).2,
    fun Z => ⟨?_, ?_⟩, fun g r m => (congrArg c.pt (two_pow_le_ack_three g (r.2 _ m0) m)).trans (c.bij.2 _ (r.2 _ m0)).2.1⟩
  · have j := congrArg (· *ᵥ Z) (ad_left_cubed_is_neg_self D.mem)
    simp only [pow_succ, pow_zero, one_mul, ← mulVec_mulVec, neg_mulVec] at j
    rw [d3, f2, q_bracket_bound, a2, a2, one_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie _ (unit_conjugate D.y₀), ad_antisymmetric_simultaneous_diagonalization_lie Z, mulVec_neg, neg_neg, j, sub_neg_eq_add, smul_comm, smul_add, smul_smul,
      I_mul_I, neg_one_smul, neg_add_eq_sub]
    refine congrArg (G *ᵥ ·) ?_
    rw [mulVecLin_apply, data_bundle_almost_complex_lattice_automorphic.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]; rfl
  · obtain ⟨w, hw⟩ := group_action_analytic_solution.bordered_matrix_and_killing_form.matrix_image c lie_algebra_property_instance lie_instance Z
    show c.B *ᵥ G *ᵥ D.pm D.y₀ *ᵥ Z = _
    rw [← hw, mulVec_mulVec w G, h_main_conjunction, one_mulVec]

end fast_growing_bounds_algebraic.bounded_approximation_properties_2
