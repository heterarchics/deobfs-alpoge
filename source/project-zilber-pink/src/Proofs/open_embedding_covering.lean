import Proofs.nonvanishing_integrability

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.K
open Matrix MvPolynomial W Filter Topology

variable {D : data_bundle_almost_complex_lattice_automorphic} {M w r Δ : ℕ} {z : vec_2 D.n ℝ → Fin r → ℂ} {y : vec_2 D.n ℝ} {β : Fin (derivation_as_end D) → vec_2 D.n ℂ}
  {cd : vec_2 D.n ℝ → Fin (derivation_as_end D) → ℂ} {s : vec_2 D.n ℝ → Fin (derivation_as_end D + 1) → ℂ} (c : local_chart_structure_nonvanishing_interpolation D β cd)
include c
theorem local_chart_structure_nonvanishing_interpolation.unit_avoidance_subset (h : ∀ j, D.smooth_decay_condition (s · j)) (hy : y ∈ D.X) {l : ℂ} (p_adic_prime_nonzero : l ≠ 0) (h0 : taylor_determinant D β s y ≠ 0) :
    ∃ T : ((Fin (derivation_as_end D) → ℂ) × ℂ) ≃L[ℂ] (Fin (derivation_as_end D + 1) → ℂ),
      HasStrictFDerivAt (fun q : (Fin (derivation_as_end D) → ℂ) × ℂ => q.2 • s (scaled_y0 D β q.1)) T.toContinuousLinearMap (cd y, l) := by
  have a : AnalyticAt ℂ (fun v => s (scaled_y0 D β v)) (cd y) := analyticAt_pi_iff.2 fun j => c.analytic (h j) _ (c.inv y hy).1
  obtain ⟨T, b, hT⟩ : ∃ T : ((Fin (derivation_as_end D) → ℂ) × ℂ) →L[ℂ] (Fin (derivation_as_end D + 1) → ℂ),
      HasStrictFDerivAt (fun q : (Fin (derivation_as_end D) → ℂ) × ℂ => q.2 • s (scaled_y0 D β q.1)) T (cd y, l) ∧
      ∀ q j, T q j = l * fderiv ℂ (fun v => s (scaled_y0 D β v)) (cd y) q.1 j + q.2 * s (scaled_y0 D β (cd y)) j :=
    ⟨_, (hasStrictFDerivAt_snd (𝕜 := ℂ) (p := (cd y, l))).smul
      (HasStrictFDerivAt.comp (cd y, l) (f := Prod.fst) a.hasStrictFDerivAt hasStrictFDerivAt_fst), fun _ _ => rfl⟩
  refine ⟨(LinearMap.linearEquivOfInjective T.toLinearMap ((injective_iff_map_eq_zero _).2 fun q hq => ?_)
    (by simp)).toContinuousLinearEquiv, b.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)⟩
  have := (nonvanishing_iff_trivial_solution _ _).1 h0 q.2 (l • q.1) fun j => by
    have h1 := (hT q j).symm.trans (congrFun hq j)
    rw [(c.inv y hy).2] at h1
    rw [← c.fderiv_composition_formula h hy, map_smul, add_comm, mul_comm]
    exact h1
  exact Prod.ext ((smul_eq_zero.1 this.2).resolve_left p_adic_prime_nonzero) this.1
theorem local_chart_structure_nonvanishing_interpolation.pair_shift : IsOpenEmbedding fun p : D.X × ℂˣ => (cd p.1, (p.2 : ℂ)) := by
  let η : D.X ≃ₜ saturation_set D β := ⟨⟨fun y => ⟨cd y, (c.inv y y.2).1⟩, fun v => ⟨scaled_y0 D β v, (c.mem v v.2).1⟩,
    fun y => Subtype.ext (c.inv y y.2).2, fun v => Subtype.ext (c.mem v v.2).2⟩, c.cc.restrict.subtype_mk _,
    c.cp.restrict.subtype_mk _⟩
  exact (c.op.isOpenEmbedding_subtypeVal.comp η.isOpenEmbedding).prodMap Units.isOpenEmbedding_val
theorem local_chart_structure_nonvanishing_interpolation.twisted_determinant (E : embedding_data_automorphic_transfer_framework D M w z Δ) {γ : gl_int D.n} (hγ : γ ∈ D.tag_of M) : (∀ y ∈ D.X, D.twisted_determinant (γ.1.map Int.cast) y ^ w ≠ 0) ∧
    Continuous fun y : D.X => D.twisted_determinant (γ.1.map Int.cast) y ^ w := by
  have m := fun y (hy : y ∈ D.X) => matrix_entrywise_analytic_complex_structure_analytic_matrices.P.group_action_preserves_subset (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition hγ) hy
  have e : ∀ y ∈ D.X, z (multiplicative_action_instance γ y) = D.twisted_determinant (γ.1.map Int.cast) y ^ w • z y := fun y hy => funext fun i => (E.theta_specialization i).2 γ hγ y hy
  have zc := continuousOn_pi.2 fun i => c.matrix_content (E.theta_specialization i).1.1
  have n : ∀ y : D.X, star (z y) ⬝ᵥ z y ≠ 0 := fun y h => zeta_one_nonzero E y.2 (by
    open ComplexOrder in exact dotProduct_star_self_eq_zero.1 h)
  refine ⟨fun y hy h => zeta_one_nonzero E (m y hy) (by rw [e y hy, h, zero_smul]), ((zc.restrict.star.dotProduct (zc.comp_continuous
    (continuous_const.matrix_mulVec continuous_subtype_val) fun y => m y y.2)).div (zc.restrict.star.dotProduct zc.restrict) n).congr
      fun y => ?_⟩
  show star (z y) ⬝ᵥ z (multiplicative_action_instance γ y) / (star (z y) ⬝ᵥ z y) = _
  rw [e y y.2, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ _ (n y)]
theorem local_chart_structure_nonvanishing_interpolation.diophantine_union (block_to_move_alt : function_growth_property) (E : embedding_data_automorphic_transfer_framework D M w z Δ) (fs : ∀ j, D.symplectic_change_of_basis M w (s · j)) {m : ℕ} (m0 : 0 < m) {G : vec_2 D.n ℝ → ℂ}
    (constraint_function : D.symplectic_change_of_basis M (w * m) G) (hG : asymptotic_decay_condition M z m G) (eqv_scaling : ∀ y ∈ D.X, taylor_determinant D β s y = 0 → G y = 0)
    (H : MvPolynomial (Option (Fin (derivation_as_end D + 1))) ℂ)
    (hH : ∀ y ∈ D.X, ∀ l : ℂ, eval (fun o : Option _ => o.elim (l ^ m * G y) (l • s y)) H = 0) {C : ℝ} (C0 : 0 ≤ C)
    (hC : ∀ y ∈ D.X, ‖z y‖ ≤ C * ‖s y‖) :
    IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • s p.1) {x | eval (fun o : Option _ => o.elim 0 x) H ≠ 0} := by
  have hc : Continuous fun q : ℂ × (Fin (derivation_as_end D + 1) → ℂ) => eval (fun o : Option _ => o.elim q.1 q.2) H :=
    H.continuous_eval.comp (continuous_pi fun o => by cases o <;> simp only [Option.elim] <;> fun_prop)
  have hc0 : Continuous fun x : Fin (derivation_as_end D + 1) → ℂ => eval (fun o : Option _ => o.elim 0 x) H :=
    H.continuous_eval.comp (continuous_pi fun o => by cases o <;> simp only [Option.elim] <;> fun_prop)
  let g : D.tag_of M → D.X × ℂˣ → D.X × ℂˣ := fun γ p => (⟨multiplicative_action_instance γ.1 p.1, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.group_action_preserves_subset (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition γ.2) p.1.2⟩,
    p.2 * (Units.mk0 _ ((c.twisted_determinant E γ.2).1 _ p.1.2))⁻¹)
  refine block_to_move_alt _ _ _ _ (Set.range g) ((Units.continuous_val.comp continuous_snd).smul
    ((continuousOn_pi.2 fun j => c.matrix_content (fs j).1.1).restrict.comp continuous_fst))
    (isOpen_ne_fun hc0 continuous_const) ?_ ?_ fun b hb => ?_
  · have h1 : IsLocalHomeomorphOn (fun q : (Fin (derivation_as_end D) → ℂ) × ℂ => q.2 • s (scaled_y0 D β q.1))
        {q | ∃ y ∈ D.X, taylor_determinant D β s y ≠ 0 ∧ q.2 ≠ 0 ∧ q.1 = cd y} := by
      rintro ⟨_, l⟩ ⟨y, hy, h1, h2, rfl⟩
      obtain ⟨T, hT⟩ := c.unit_avoidance_subset (fun j => (fs j).1.1) hy h2 h1
      exact ⟨_, hT.mem_toOpenPartialHomeomorph_source, rfl⟩
    have h2 := h1.comp (s := (fun p : D.X × ℂˣ => (p.2 : ℂ) • s p.1) ⁻¹' {x | eval (fun o : Option _ => o.elim 0 x) H ≠ 0})
      c.pair_shift.isLocalHomeomorph.isLocalHomeomorphOn fun p hp => ⟨p.1, p.1.2, fun h => hp (by
        simpa [eqv_scaling _ p.1.2 h] using hH _ p.1.2 p.2), p.2.ne_zero, rfl⟩
    convert h2 using 1
    exact funext fun p => by simp [(c.inv _ p.1.2).2]
  · rintro _ ⟨γ, rfl⟩
    refine ⟨((continuous_const.matrix_mulVec (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      (continuous_snd.mul (Continuous.inv (Units.isEmbedding_val₀.continuous_iff.2 ((c.twisted_determinant E γ.2).2.comp continuous_fst)))),
      fun p => funext fun j => ?_⟩
    have := (c.twisted_determinant E γ.2).1 _ p.1.2
    simp only [g, Pi.smul_apply, smul_eq_mul, show s (multiplicative_action_instance γ.1 p.1) j = _ from (fs j).2 _ γ.2 _ p.1.2, Units.val_mul,
      Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp
  have h1 := (hc.continuousAt (x := (0, b))).eventually_ne hb
  rw [nhds_prod_eq, eventually_prod_iff] at h1
  obtain ⟨pa, a1, pb, a2, a3⟩ := h1
  obtain ⟨η, eta_pos, a_le_t_minus_invR_times_J_with_Q⟩ := Metric.eventually_nhds_iff.1 a1
  generalize hR : C * (‖b‖ + 1) = R
  have pair_relation_def : 0 ≤ R := by rw [← hR]; positivity
  obtain ⟨K, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := hG (η / (R ^ m + 1)) (by positivity)
  obtain ⟨δ, δ0, hδ⟩ := c.low E matrix_right_inverse matrix_left_inverse
  obtain ⟨B, hB⟩ := matrix_left_inverse.exists_bound_of_continuousOn ((c.matrix_content constraint_function.1.1).mono matrix_right_inverse)
  refine ⟨(Subtype.val ⁻¹' K) ×ˢ (Units.val ⁻¹' (Metric.closedBall 0 (R / δ) ∩ {l : ℂ | η ≤ ‖l‖ ^ m * B})),
    (IsInducing.subtypeVal.isCompact_preimage' matrix_left_inverse (by simpa using matrix_right_inverse)).prod (Units.isOpenEmbedding_val.isInducing.isCompact_preimage'
      ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))) fun l hl =>
        ⟨Units.mk0 l (by rintro rfl; simpa [m0.ne', eta_pos.not_ge] using hl.2), rfl⟩), ?_⟩
  filter_upwards [a2, continuous_norm.continuousAt.eventually_lt continuousAt_const (lt_add_one ‖b‖)]
  rintro _ bound_iterated k_leq_R_bound ⟨⟨y, hy⟩, l⟩ rfl
  have h2 : η ≤ ‖(l : ℂ) ^ m * G y‖ := not_lt.1 fun h => a3 (a_le_t_minus_invR_times_J_with_Q (by rwa [dist_zero_right])) bound_iterated (hH y hy l)
  have h3 : ‖(l : ℂ) • z y‖ ≤ R := by
    rw [norm_smul] at k_leq_R_bound ⊢
    rw [← hR]
    exact (mul_le_mul_of_nonneg_left (hC y hy) (norm_nonneg _)).trans (by rw [mul_left_comm]; gcongr)
  obtain ⟨γ, hγ, x, hx, rfl⟩ : y ∈ jet_universe_contains_special_set (D.tag_of M) K := by
    by_contra hn
    rw [norm_mul, norm_pow] at h2
    have h4 := h2.trans (mul_le_mul_of_nonneg_left (unit_shift_lemma y ⟨hy, hn⟩) (by positivity))
    rw [mul_left_comm, ← mul_pow, ← norm_smul, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h4
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h3 m]
  rw [constraint_function.2 γ hγ x (matrix_right_inverse hx), pow_mul, ← mul_assoc, ← mul_pow, norm_mul, norm_pow] at h2
  rw [show z (multiplicative_action_instance γ x) = D.twisted_determinant (γ.1.map Int.cast) x ^ w • z x from funext fun i => (E.theta_specialization i).2 γ hγ x (matrix_right_inverse hx), smul_smul,
    norm_smul] at h3
  exact ⟨_, ⟨⟨γ, hγ⟩, rfl⟩, (⟨x, matrix_right_inverse hx⟩, l * Units.mk0 _ ((c.twisted_determinant E hγ).1 _ (matrix_right_inverse hx))), ⟨hx, mem_closedBall_zero_iff.2
    ((le_div_iff₀ δ0).2 ((mul_le_mul_of_nonneg_left (hδ x hx) (norm_nonneg _)).trans h3)),
    h2.trans (mul_le_mul_of_nonneg_left (hB x hx) (by positivity))⟩, Prod.ext rfl (mul_inv_cancel_right _ _).symm⟩

end almost_complex_lattice_automorphic.smoothness_elimination_density.K
