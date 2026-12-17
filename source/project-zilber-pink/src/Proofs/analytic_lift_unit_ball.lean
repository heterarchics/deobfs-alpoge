import Proofs.equiv_positive_definite

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_chart_data.rho_structure
open Matrix Complex almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H Filter Topology Metric
open MvPolynomial (eval)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out relation_path_of_length well_separated_set weight_ker_subgroup matrix_compatibility_under_map weight_exception_sum_bound size_bound_class int_to_complex_polynomial zero_t sub_module_closure_inductive fraction_ring_embedding cocycle_like_condition p_adic_valuation_bound_spectral_decomposition_core upper_half_plane_nat_add imaginary_unit_in_upper_half_plane)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup full_point approximation_structure_probabilistic_independence_bounds good_set_conditions fiber_action_on_point extend_action multiplicative_submultiplicative upper_triangle_function)
open Function.Periodic
variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem surj_onto_image {m : ℝ} (hm : 0 < m) {q : ℂ} (h : q ∈ ball (0 : ℂ) 1) (h0 : q ≠ 0) : ∃ u ∈ bounded_coefficient_condition_bounded_growth_radical, qParam m u = q :=
  ⟨_, (norm_qParam_lt_iff hm 0 _).1 (by rw [qParam_right_inv hm.ne' h0]; simpa using h), qParam_right_inv hm.ne' h0⟩

theorem construct_lattice_data {m C : ℝ} (hm : 0 < m) {f : ℂ → ℂ} (d : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, DifferentiableAt ℂ f u) (p : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, f (u + m) = f u)
    (b : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ‖f u‖ ≤ C) : ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, F (qParam m u) = f u := by
  have perm_cond_apply : Function.Periodic (bounded_coefficient_condition_bounded_growth_radical.indicator f) m := fun u => by
    have e : u + m ∈ bounded_coefficient_condition_bounded_growth_radical ↔ u ∈ bounded_coefficient_condition_bounded_growth_radical := by simp [bounded_coefficient_condition_bounded_growth_radical]
    by_cases h : u ∈ bounded_coefficient_condition_bounded_growth_radical
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (e.2 h), p u h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt e.1 h)]
  have d' : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, DifferentiableAt ℂ (bounded_coefficient_condition_bounded_growth_radical.indicator f) u := fun u h => (d u h).congr_of_eventuallyEq
    (((isOpen_lt continuous_const continuous_im).eventually_mem h).mono fun _ h => Set.indicator_of_mem h f)
  have ev : ∀ᶠ z in comap im atTop, z ∈ bounded_coefficient_condition_bounded_growth_radical := preimage_mem_comap (Ioi_mem_atTop 0)
  refine ⟨cuspFunction m (bounded_coefficient_condition_bounded_growth_radical.indicator f), fun q h => DifferentiableAt.differentiableWithinAt ?_,
    fun u h => (eq_cuspFunction hm.ne' perm_cond_apply u).trans (Set.indicator_of_mem h f)⟩
  by_cases h0 : q = 0
  · exact h0 ▸ differentiableAt_cuspFunction_zero hm perm_cond_apply (ev.mono d') (Asymptotics.IsBigO.of_bound C (ev.mono fun z h => by
      rw [Set.indicator_of_mem h, Pi.one_apply, norm_one, mul_one]; exact b z h))
  · obtain ⟨u, hu, rfl⟩ := surj_onto_image hm h h0
    exact differentiableAt_cuspFunction hm.ne' perm_cond_apply (d' u hu)

theorem convex_open_image_contains_origin {N : ℕ} {Ω : Set (Fin N → ℂ)} (o : IsOpen Ω) (c : Convex ℝ Ω) {F : ℂ → Fin N → ℂ}
    (d : DifferentiableOn ℂ F (ball 0 1)) (m : ∀ q ∈ ball (0 : ℂ) 1, q ≠ 0 → F q ∈ Ω) : F 0 ∈ Ω := by
  by_contra n
  obtain ⟨l, hl⟩ := RCLike.geometric_hahn_banach_open_point (𝕜 := ℂ) c o n
  have b : ∀ᶠ q in 𝓝 (0 : ℂ), q ∈ ball (0 : ℂ) 1 := ball_mem_nhds _ one_pos
  have k : ∀ q ∈ ball (0 : ℂ) 1, q ≠ 0 → ‖cexp (l (F q))‖ < ‖cexp (l (F 0))‖ := fun q h h0 => by
    rw [norm_exp, norm_exp]; exact Real.exp_lt_exp.2 (hl _ (m q h h0))
  obtain ⟨q, ⟨h1, h2⟩, h3⟩ := ((((norm_eventually_eq_of_isLocalMax (f := fun q => cexp (l (F q))) (b.mono fun q h =>
    (l.differentiableAt.comp q (d.differentiableAt (isOpen_ball.mem_nhds h))).cexp) (b.mono fun q h => by
      by_cases h0 : q = 0
      exacts [h0 ▸ le_rfl, (k q h h0).le])).and b).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  exact (k q h2 h3).ne h1

theorem affine_transform {m : ℝ} (hm : 0 < m) {β : ℂ → vec_2 D.n ℝ} (mp : Set.MapsTo β bounded_coefficient_condition_bounded_growth_radical D.X)
    (analytic : AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) bounded_coefficient_condition_bounded_growth_radical) (p : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β (u + m) = β u) :
    ∃ β' : ℂ → vec_2 D.n ℝ, Set.MapsTo β' (ball 0 1) D.X ∧ AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β' u)) (ball 0 1) ∧
      ContinuousAt β' 0 ∧ ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β' (qParam m u) = β u := by
  obtain ⟨c⟩ := chart_data_nonempty D
  obtain ⟨G, -, hG⟩ := group_action_analytic_solution.bilinear_symplectic_bounds.left c
  obtain ⟨C, hC⟩ := c.op.2.2.1.exists_norm_le
  choose F d hF using fun i => construct_lattice_data (f := fun u => G (D.co D.y₀ (β u)) i) (C := C) hm (fun u h =>
    differentiableAt_pi.1 ((group_action_analytic_solution.analytic_matrix_valued_functions.linear_combination_of_evaluations G _).comp (analytic u h)).differentiableAt i) (fun u h => by rw [p u h]) fun u h => by
      rw [hG _ (mp h)]; exact (norm_le_pi_norm _ i).trans (hC _ (c.bij.2 _ (mp h)).1)
  have e : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, (fun i => F i (qParam m u)) = c.cd (β u) := fun u h => (funext fun i => hF i u h).trans (hG _ (mp h))
  have d' : DifferentiableOn ℂ (fun q i => F i q) (ball 0 1) := differentiableOn_pi.2 d
  have m1 : ∀ q ∈ ball (0 : ℂ) 1, q ≠ 0 → (fun i => F i q) ∈ c.Ω := fun q h h0 => by
    obtain ⟨u, hu, rfl⟩ := surj_onto_image hm h h0
    exact e u hu ▸ (c.bij.2 _ (mp hu)).1
  have double_poly_map : ∀ q ∈ ball (0 : ℂ) 1, (fun i => F i q) ∈ c.Ω := fun q h => by
    by_cases h0 : q = 0
    exacts [h0 ▸ convex_open_image_contains_origin c.op.1 c.op.2.1 d' m1, m1 q h h0]
  have a := d'.analyticOnNhd isOpen_ball
  exact ⟨fun q => c.pt fun i => F i q, fun q h => (c.bij.1 _ (double_poly_map q h)).1, AnalyticOnNhd.congr isOpen_ball
    (fun q h => (group_action_analytic_solution.analytic_matrix_valued_functions.linear_combination_of_evaluations c.B.mulVecLin _).comp (a q h)) fun q h => (group_action_analytic_solution.bilinear_symplectic_bounds.co_composition_eq_B_mul c (double_poly_map q h)).symm,
    ContinuousAt.comp (f := fun q i => F i q) (c.analytic.1 _ (double_poly_map 0 (mem_ball_self one_pos))).continuousAt
      (a 0 (mem_ball_self one_pos)).continuousAt, fun u h => by beta_reduce; rw [e u h, (c.bij.2 _ (mp h)).2.1]⟩

theorem finite_set_bounded_integer_matrices (n : ℕ) (B : ℝ) : {A : sq_matrix n ℤ | shift_le_out B A}.Finite :=
  (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => (isCompact_closedBall (0 : ℤ) B).finite_of_discrete).subset
    fun _ h i j => mem_closedBall_zero_iff.2 (h i j)

theorem combined_theorem_implication_instance : combined_theorem_implication := fun _ _ us eq un D => by
  obtain ⟨c, hc⟩ := us D
  obtain ⟨c', he⟩ := eq D
  refine ⟨6 * c, fun m β T mp analytic m0 opaque_implication_3 p => ?_⟩
  have ha : ∀ (Y δ κ : ℝ) t, 0 < δ → ‖t - Y * I‖ ≤ Y - δ → Y ≤ κ * δ → Eqv D (κ ^ c) (β (Y * I)) (β t) := fun Y δ κ t h1 h2 h3 => by
    have s : ball (Y * I) Y ⊆ bounded_coefficient_condition_bounded_growth_radical := fun u h => by
      have := (abs_lt.1 ((abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 h))).1
      simpa [bounded_coefficient_condition_bounded_growth_radical] using this
    have b : t ∈ ball (Y * I) Y := mem_ball_iff_norm.2 (by linarith)
    have covering_property_fast_growing_bounds_algebraic := pos_of_mem_ball b
    exact equiv_monotone_scale (mp (s (mem_ball_self covering_property_fast_growing_bounds_algebraic))) (mp (s b)) (pow_le_pow_left₀ (div_nonneg covering_property_fast_growing_bounds_algebraic.le (by linarith))
      ((div_le_div_of_nonneg_left covering_property_fast_growing_bounds_algebraic.le h1 (by linarith)).trans ((div_le_iff₀ h1).2 h3)) c) (hc β _ Y (mp.mono_left s) (analytic.mono s) t b)
  have E : ∀ x : ℕ, Eqv D ((x + 2) ^ (6 * c)) (β I) (β (I + x)) := fun x => by
    have x0 : (0 : ℝ) ≤ x := x.cast_nonneg
    have k : ∀ z : ℝ, z ^ 2 ≤ x ^ 2 → Eqv D (((x + 2) ^ 3) ^ c) (β ((x ^ 2 + 1 : ℝ) * I)) (β (I + z)) := fun z h =>
      ha _ (1 / 2) _ _ one_half_pos ((abs_le_of_sq_le_sq' (by
        rw [Complex.sq_norm, normSq_apply]
        simp only [sub_re, add_re, I_re, ofReal_re, mul_re, ofReal_im, I_im, sub_im, add_im, mul_im]
        nlinarith) (by nlinarith)).2) (by nlinarith [pow_nonneg x0 3])
    have := equiv_trans_mul (by positivity) (by positivity) (equiv_symm_derivation_property_equivalence (k 0 (by simp))) (k x le_rfl)
    rwa [ofReal_zero, add_zero, ofReal_natCast, ← mul_pow, ← pow_add, ← pow_mul] at this
  have nat_poly_bound_growth_bound_predicates : ∀ n : ℕ, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β (u + (n * m : ℕ)) = multiplicative_action_instance (T ^ n).1 (β u) := fun n u h => by
    induction n with
    | zero => rw [zero_mul, Nat.cast_zero, add_zero]; exact (gl_rep_one _).symm
    | succ n ih => rw [Nat.succ_mul, Nat.cast_add, ← add_assoc, p _ (upper_half_plane_nat_add u h _), ih, pow_succ']; exact (action_composition_group_action_height_bounds_2 _ _ _).symm
  have i0 := mp imaginary_unit_in_upper_half_plane
  have rc : strong_valuation_condition D β → T = 1 := fun ⟨B, h⟩ => by
    obtain ⟨B', bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ : ∃ B' : ℝ, 2 ≤ B' ∧ 2 ^ c ≤ B' ∧ B ≤ B' :=
      ⟨max 2 (max (2 ^ c) B), le_max_left _ _, le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _)⟩
    obtain ⟨y, ⟨γ, g1, g2⟩, one_le_y_x⟩ := (h.and_eventually (eventually_gt_atTop
      (2 * ((finite_set_bounded_integer_matrices D.n (B' ^ c')).toFinset.card * m : ℕ) : ℝ))).exists
    have y0_in_domain_X : 0 < y := lt_of_le_of_lt (by positivity) one_le_y_x
    have eventually_vanishing_lift : (y : ℂ) * I ∈ bounded_coefficient_condition_bounded_growth_radical := by simpa [bounded_coefficient_condition_bounded_growth_radical] using y0_in_domain_X
    lift γ to D.tag_of 3 using g1
    obtain ⟨j, -, k, -, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (_ + 1))
      (t := (finite_set_bounded_integer_matrices D.n (B' ^ c')).toFinset) (by rw [Finset.card_range]; exact Nat.lt_succ_self _)
      (f := fun j => (γ * T ^ j * γ⁻¹).1.1) fun j hj => by
        have l : ((j * m : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 (Nat.mul_le_mul_right m (Nat.le_of_lt_succ (Finset.mem_range.1 hj)))
        have := equiv_invariant_under_rotation γ (ha y (y / 2) 2 (y * I + (j * m : ℕ)) (by positivity) (by
          rw [add_sub_cancel_left, norm_natCast]; linarith) (by linarith))
        exact (finite_set_bounded_integer_matrices _ _).mem_toFinset.2 ((((((he _ (group_action_preserves_subset γ (mp eventually_vanishing_lift))).2 _ (group_action_preserves_subset γ (mp (upper_half_plane_nat_add _ eventually_vanishing_lift _)))).2 _ this).2 B' bound_iterated k_leq_R_bound
          (g2.trans card_le_two_pow_T)).2 _ (γ * T ^ j * γ⁻¹).2 (by
            rw [nat_poly_bound_growth_bound_predicates j _ eventually_vanishing_lift, Subgroup.coe_mul, Subgroup.coe_mul, action_composition_group_action_height_bounds_2, action_composition_group_action_height_bounds_2, Subgroup.coe_inv, action_inv_right])).1)
    obtain ⟨C, hC⟩ := ((not_not.1 (mt injective_pow_iff_not_isOfFinOrder.2 fun i => ne (i (mul_left_cancel (mul_right_cancel
      (Subtype.ext (Units.ext e) : γ * T ^ j * γ⁻¹ = γ * T ^ k * γ⁻¹)))))).finite_powers.image
        fun A : D.tag_of 3 => ‖fun i j => A.1.1 i j‖).bddAbove
    exact Subtype.ext (Units.ext ((un _ T.1.1 C 0 opaque_implication_3 fun n i j => by
      rw [pow_zero, mul_one]
      exact ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => (T ^ n).1.1 i j) i)).trans (hC ⟨_, ⟨n, rfl⟩, rfl⟩)).2 rfl))
  have perm_cond_apply : T = 1 → ∃ b, structure_good_function D β b ∧ Eqv D ((m + 2) ^ (6 * c)) (β I) b := fun h => by
    have m1 : (0 : ℝ) < m := Nat.cast_pos.2 m0
    obtain ⟨β', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := affine_transform m1 mp analytic fun u hu => (p u hu).trans (h ▸ gl_rep_one _)
    have z := a1 (mem_ball_self one_pos)
    refine ⟨β' 0, ⟨z, (a3.tendsto.comp (((qParam_tendsto m1).mono_right nhdsWithin_le_nhds).comp (tendsto_comap_iff.2
      (tendsto_id.congr fun y => by simp)))).congr' ((eventually_gt_atTop 0).mono fun y h => a_le_t_minus_invR_times_J_with_Q _ (by simpa [bounded_coefficient_condition_bounded_growth_radical] using h))⟩, ?_⟩
    have q_bracket_bound := norm_qParam_lt_one m1 imaginary_unit_in_upper_half_plane
    have := hc β' 0 1 a1 a2 _ (mem_ball_zero_iff.2 q_bracket_bound)
    rw [a_le_t_minus_invR_times_J_with_Q _ imaginary_unit_in_upper_half_plane, sub_zero] at this
    refine equiv_monotone_scale i0 z ((pow_le_pow_left₀ (div_nonneg zero_le_one (by linarith)) ?_ c).trans (pow_le_pow_right₀ (by linarith)
      (by omega))) (equiv_symm_derivation_property_equivalence this)
    have k : ‖qParam m I‖ * (1 / m + 1) ≤ 1 := by
      rw [norm_qParam, I_im, mul_one]
      refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← add_div]
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_gt_three]) m1.le)
    rw [div_add_one m1.ne', ← mul_div_assoc, div_le_one m1] at k
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine ⟨(un _ T.1.1 ((‖β I‖ + (m + 2) ^ (6 * c) + 2) ^ c') (6 * c * c') opaque_implication_3 fun n => ?_).1, fun h => (perm_cond_apply h).imp fun _ h => h.1,
    rc, p I imaginary_unit_in_upper_half_plane ▸ E m, fun b hb => ?_⟩
  · have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have m1 : (0 : ℝ) ≤ m := m.cast_nonneg
    have n1 : (1 : ℝ) ≤ (n + 1) ^ (6 * c) := one_le_pow₀ (by linarith)
    have shift_two : (0 : ℝ) ≤ (m + 2) ^ (6 * c) := by positivity
    have degree_triple := norm_nonneg (β I)
    have square_cubic_bound := le_mul_of_one_le_right (show 0 ≤ ‖β I‖ + (m + 2) ^ (6 * c) + 2 by positivity) n1
    rw [pow_mul _ (6 * c), ← mul_pow]
    refine ((((((he _ i0).2 _ (mp (upper_half_plane_nat_add _ imaginary_unit_in_upper_half_plane _))).2 _ (E (n * m))).2 _ (le_trans (by linarith) square_cubic_bound) ?_
      (le_trans (by linarith) square_cubic_bound)).2 _ (T ^ n).2 (nat_poly_bound_growth_bound_predicates n I imaginary_unit_in_upper_half_plane)).1 :)
    calc _ ≤ (((m : ℝ) + 2) * (n + 1)) ^ (6 * c) := pow_le_pow_left₀ (by positivity) (by push_cast; nlinarith) _
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · obtain ⟨b', h1, h2⟩ := perm_cond_apply (rc ⟨‖b‖ + 1, ((hb.2.norm.eventually_lt_const (lt_add_one _)).mono fun y h =>
      ⟨1, one_mem _, by rw [gl_rep_one]; exact h.le⟩).frequently⟩)
    exact tendsto_nhds_unique h1.2 hb.2 ▸ h2

end almost_complex_lattice_automorphic.group_action_analytic_chart_data.rho_structure
