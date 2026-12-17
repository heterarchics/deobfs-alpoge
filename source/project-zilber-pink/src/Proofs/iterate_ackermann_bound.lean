import Proofs.approximation_data_algebra

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.approximation_data_main
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic analytic_diophantine_approximation Filter

theorem iterate_map_multiply {c t : ℕ} (B : growth_param_conditions t) (l : c ≤ t) (k : ℕ) : (fun t => A 10 (t + c))^[k] t ≤ A (11 * k) t := by
  induction k with
  | zero => exact le_rfl
  | succ k h =>
    rw [Function.iterate_succ_apply']
    exact (ackermann_monotone_in_level 10 (gl_scaling_invariance.ad B h (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer l))).trans_eq (gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.trans (congrArg (A · t) (by ring)))
theorem iterate_bound_ack7 {c t : ℕ} (B : growth_param_conditions t) (l : c ≤ t) : one_le_pow_2 (iterate_99 fun t => A 10 (t + c)) t ≤ ack 7 (ack 7 (A 1 t)) := by
  have h : iterate_99 _ t ≤ _ := iterate_map_multiply B l 99
  unfold one_le_pow_2
  generalize iterate_99 (fun t => A 10 (t + c)) t = y at h ⊢
  rw [iterate_99, ← Function.iterate_mul]
  refine (iterate_map_multiply B l _).trans ((J.ack_iterate_le_ack_succ_ackermann_iterate_bounds_2 6 _ _).trans (J.abs_bound 7 ?_))
  rw [← mul_assoc]
  exact (gl_scaling_invariance.ad B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl) (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)) h)).trans ((J.ack_iterate_le_ack_succ_ackermann_iterate_bounds_2 6 _ _).trans
    (J.abs_bound 7 (gl_scaling_invariance.ad (j := 0) B le_rfl (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)))))

theorem final_property_implication_from_lie_algebra (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : almost_complex_lattice_automorphic.F.gram_matrix_determinant) (F S) : final_property_implication F S := fun top_level_sigma_equals_base li ac g implies_E ge property_downward re D C M R sd c l => by
  obtain rfl : C = S.C D := c.2.trans (implies_E D).2.symm
  obtain ⟨K, ζ, z, b₀, index_three, i⟩ := property_downward D M R sd l
  have r := J.infl_le_one_step g.tofast_growing_structure
  have B : growth_param_conditions (F R) := sd.1.trans (r R)
  have n1 : D.n ≤ F R := sd.2.1.1.trans (r R)
  have fa : ∀ {j} x, j ≤ 9 → A j x ≤ F x := fun x h => (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds h).trans (g.le x)
  have G_property_7 : ∀ x, ack 7 x ≤ F x := fun x => le_trans (ack_le_ack (by decide) le_rfl) (g.f_i_nonzero x)
  obtain ⟨b, hb⟩ : ∃ b, b = A 3 (F R) := ⟨_, rfl⟩
  have bound_iterated : F R ≤ b := hb ▸ gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl
  have k_leq_R_bound : b ≤ F (F R) := hb ▸ fa _ (by decide)
  have card_le_two_pow_T : F b ≤ iterate_99 F R := (g.mono k_leq_R_bound).trans (J.iterated_ack5_le_ack6 g.tofast_growing_structure (a := 3) (by decide) R)
  have B' : growth_param_conditions b := B.trans bound_iterated
  have p0 : (0 : ℝ) < F R := Nat.cast_pos.2 (J.to_nat_primrec g.tofast_growing_structure R)
  have block_extract_lower_right : bounded_integral_element_bounded_integrality D b := have e := (r R).trans bound_iterated
    ⟨B', ⟨n1.trans bound_iterated, fun i j k => (sd.2.1.2 i j k).trans (Nat.cast_le.2 e)⟩, fun j =>
      let ⟨P, u, v, w, x⟩ := sd.2.2 j; ⟨P, u, v.trans e, fun i => (w i).trans (Nat.cast_le.2 e), x⟩⟩
  obtain ⟨PP, p1, p2⟩ := exists_finite_set_bounded_card_compatibility D.n b
  refine ⟨J.to_nat_primrec (J.g_implies_g_iterated g.tofast_growing_structure) R, PP, 1 / b, p1.trans (((gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B' (gl_scaling_invariance.ad B' (gl_scaling_invariance.filter_mul_step (j := 0) B' (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B' (by decide)) le_rfl)
    (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B' (by decide))) (gl_scaling_invariance.filter_mul_step B' (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (n1.trans bound_iterated)) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (n1.trans bound_iterated)))).trans (fa _ (by decide))).trans card_le_two_pow_T),
    fun y m => ?_, fun P m => ⟨fun U y N u v w => ?_, monotone_bound_preservation_F (top_level_sigma_equals_base D M _ _ _ l.1 l.2.1 ((S.C D).base M l.1 l.2.1).1 1 ![ζ] _ b
      (li 1 _ _ B (le_trans (by decide) B) fun i => by rwa [Subsingleton.elim i 0]) (ge D R b sd bound_iterated).1
      (ac D _ K M 1 _ _ b i (hb ▸ ackermann_monotone_in_level 3 index_three)) P ((p2 P).1 m)) (monotone_in_first_arg_approximation_data_main ?_)⟩⟩
  · obtain ⟨γ, a, P, u, v⟩ := (re D R sd).1 y m
    obtain ⟨t, t1, t2, sum_bounded_by_next_growth⟩ := ((re D R sd).2.2 M l.1 l.2.2).2 γ (transfer_structure_congruence.set_antitone_in_M (one_dvd _) a)
    exact ⟨_, sum_bounded_by_next_growth, _, (p2 _).2 (compatibility_condition_le_mono (approx_mul_approximation_data_main (inv_N_mem_subring_gen t1) u) (hb ▸ gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer n1) (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl)))),
      bounded_lattice_approximation.action_composition_group_action_height_bounds_2 t⁻¹ γ y ▸ monotone_lower_bound_preservation_D (fast_growing_bounds_algebraic.F.rational_polynomial_bounds.scaled_polynomial_bound (((lv D 1).1 _).1 (inv_mem t2)).1 v) (one_div_le_one_div_of_le p0 (Nat.cast_le.2 bound_iterated))⟩
  · obtain ⟨q, k⟩ := ((le_H_plus_one_times_pi D U y v).2.1 N).1 w
    exact ⟨q, fun i j => le_trans (by exact_mod_cast (re D b block_extract_lower_right).2.1 U y N q ⟨P, (p2 P).1 m, u⟩ v k i j)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 card_le_two_pow_T) (sq_nonneg _)), k.2⟩
  · exact (iterate_bound_ack7 B' bound_iterated).trans ((G_property_7 _).trans ((g.mono ((G_property_7 _).trans (g.mono ((fa _ (by decide)).trans (g.mono k_leq_R_bound))))).trans
      (J.iterated_ack5_le_ack6 g.tofast_growing_structure (a := 5) (by decide) R)))

theorem auxiliary_conclusion_from_lv_and_index : main_implication_chain_analytic_diophantine_approximation := fun top_level_sigma_equals_base li ac ge i0 re monomial_inverse_map D C M M0 block_matrix_type => by
  obtain ⟨K, s, ζ, b₀, i⟩ := i0 D C M M0 block_matrix_type
  obtain ⟨F, f⟩ := li s ζ
  obtain ⟨c, PP, c0, r⟩ := re D M M0
  obtain ⟨K', g⟩ := ge D
  have z : ∀ x : ℤ, ∀ᶠ b : ℕ in atTop, x ≤ b := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  have y : ∀ x : ℝ, ∀ᶠ b : ℕ in atTop, x ≤ b := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  obtain ⟨b, ⟨bound_iterated, -⟩, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := (g.and ((eventually_ge_atTop (A 3 b₀)).and ((y (1 / c)).and
    (PP.eventually_all.2 fun P _ => show ∀ᶠ b in atTop, pure_shimura_bounds_composite_structure b P from
      eventually_all.2 fun i => eventually_all.2 fun j => (z _).and (z _))))).exists
  have p : (0 : ℝ) < b := (one_div_pos.2 c0).trans_le card_le_two_pow_T
  choose E e using fun P => monomial_inverse_map D P _ (one_div_pos.2 p)
  refine eventually_atTop.1 (((eventually_gt_atTop 0).and ((eventually_ge_atTop PP.card).and ((eventually_ge_atTop (one_le_pow_2 (iterate_99 F) b)).and
    (PP.eventually_all.2 fun P _ => y (E P))))).mono fun a ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ => ⟨a1, PP, 1 / b, a2, fun x m => ?_, fun P m =>
      ⟨fun U x N u v w => (e P U x N u v w).imp fun q k => ⟨fun i j => (k.1 i j).trans
        (mul_le_mul_of_nonneg_right (a_le_t_minus_invR_times_J_with_Q P m) (sq_nonneg _)), k.2⟩,
      monotone_bound_preservation_F (top_level_sigma_equals_base D M _ _ _ M0 block_matrix_type (C.base M M0 block_matrix_type).1 s ζ F b f bound_iterated (ac D C K M s ζ _ b i k_leq_R_bound) P (block_matrix_assembly P m)) (monotone_in_first_arg_approximation_data_main a3)⟩⟩)
  obtain ⟨γ, u, P, v, w⟩ := r x m
  exact ⟨γ, u, P, v, monotone_lower_bound_preservation_D w ((one_div_le p c0).2 card_le_two_pow_T)⟩

end fast_growing_bounds_algebraic.approximation_data_main
