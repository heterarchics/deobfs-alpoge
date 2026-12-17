import Proofs.bounded_existence_chains
import Proofs.bounded_prime_finiteness
import Proofs.analytic_lift_unit_ball
import Proofs.ramification_smooth_implication

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_chart_data.rho_structure
open Matrix Complex almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H Filter Topology Metric
open MvPolynomial (eval)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out relation_path_of_length well_separated_set weight_ker_subgroup matrix_compatibility_under_map weight_exception_sum_bound size_bound_class int_to_complex_polynomial zero_t sub_module_closure_inductive fraction_ring_embedding cocycle_like_condition p_adic_valuation_bound_spectral_decomposition_core transfer_structure_embedding_tower_proportionality perturbed_point close_to_complement relation_base_case_iff_equality relation_path_successor_decomposition upper_half_plane_nat_add imaginary_unit_in_upper_half_plane exists_dominating_exponent prime_avoidance_product_bound)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup full_point approximation_structure_probabilistic_independence_bounds good_set_conditions fiber_action_on_point extend_action multiplicative_submultiplicative upper_triangle_function)
open fast_growing_bounds_algebraic.gl_scaling_invariance (extract_witness_from_existential_bounded_field_degree_framework)
variable {D : data_bundle_almost_complex_lattice_automorphic} {c c₀ c₁ c₂ c₃ c₄ h_witness_32 C : ℕ}
open Function.Periodic
def identity_property_wrapper := extract_witness_from_existential_bounded_field_degree_framework fun h : main_analytic_bound_statement_group_action_analytic_chart_data => h
def evaluation_property (D : data_bundle_almost_complex_lattice_automorphic) := extract_witness_from_existential_bounded_field_degree_framework fun h : analytic_equivalence_bound_instance => unit_factor_two h D
def application_property (D : data_bundle_almost_complex_lattice_automorphic) := extract_witness_from_existential_bounded_field_degree_framework fun h : nilpotent_periodic_statement => h D
def parameterized_application_property (D : data_bundle_almost_complex_lattice_automorphic) (c₀ : ℕ) := extract_witness_from_existential_bounded_field_degree_framework fun h : main_approximation_theorem_number_theoretic_transfer => h D c₀

theorem main_bounding_result (two : extract_witness_from_existential_bounded_field_degree_framework (fun h : matrix_quadratic_form_bounds.number_theoretic_transfer.polynomial_step_bound => h) C) : extract_witness_from_existential_bounded_field_degree_framework (fun h : bounded_analytic_extension => h) (6 * C + 10) := by
  classical
  have submatrix_2 := matrix_quadratic_form_bounds.number_theoretic_transfer.main_result_95 matrix_quadratic_form_bounds.number_theoretic_transfer.relation_power_axioms_holds
  refine fun g d e _ _ h S Γ b o ρ Y hc hH hP hn hsep hY h_sep hρ h_stability ⟨q₀, hq₀⟩ hj => ?_
  have matrix_map_subtype : transfer_structure_embedding_tower_proportionality h S := ⟨fun p hp => (hc.mem p hp).1, covering_map_on_nonzero_locus_lemma g d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := fiber_chain_relation_proof g d e h S Γ b o hc hH hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ matrix_compatibility_under_map S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [matrix_compatibility_under_map]
  let act := mul_action_instance_number_theoretic_transfer hc hH b o
  let el : matrix_compatibility_under_map S b o Set.univ → bounded_by_iterated g := fun p => ⟨p.1.1, infDist p.1.1 (weight_ker_subgroup h b o), fun t => (σ p.1 t).1⟩
  let r : matrix_compatibility_under_map S b o Set.univ → matrix_compatibility_under_map S b o Set.univ → Prop := fun p q =>
    close_to_complement (weight_ker_subgroup h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : matrix_compatibility_under_map S b o Set.univ) s, relation_path_of_length (close_to_complement (weight_ker_subgroup h b o)) k x.1.1 s →
      ∃ y : matrix_compatibility_under_map S b o Set.univ, y.1.1 = s ∧ relation_path_of_length r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, relation_base_case_iff_equality.1 hs, relation_base_case_iff_equality.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := relation_path_successor_decomposition.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.scaled_real_in_ball hP hn)⟩, rfl, relation_path_successor_decomposition.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, analytic_approx_3, -, implies_chain_step⟩ := h_stability b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (matrix_compatibility_under_map S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : matrix_compatibility_under_map S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) analytic_approx_3, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : matrix_compatibility_under_map S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := submatrix_2 Γ (matrix_compatibility_under_map S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ perturbed_point (weight_ker_subgroup h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY h_sep hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' matrix_map_subtype hP hsep (fun s _ t ht h0 => ?_)
      (hj q q' ((fib _).1 hq) ((fib _).1 hq')))
    · generalize ((0 : ℂ), q') = y at a1 hq'
      induction a1 with
      | refl => exact .refl
      | tail _ a2 ih => exact (ih ⟨trivial, a2.2.1.2⟩).tail ⟨a2.1, a2.2.1.1, a2.2.2.1⟩
    · rw [← add_smul, sub_add_cancel, one_smul] at h0
      have := ht.2 t h0
      rw [sub_self, norm_zero] at this
      linarith [hsep.1]
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0)
    obtain ⟨γ, hγ, a⟩ := implies_chain_step q ((fib _).1 hq)
    exact ⟨⟨γ, hγ⟩, hT' _ rfl a⟩
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 ≤ (6 * C + 10) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨h_main_conjunction, G2⟩ := key
  have adj : ∀ x y, r x y → weight_split_data (el x) (el y) := fun x y a => ((H1 _ x.2).2.2.1 _ a).2.1
  have last : ∀ k (γ : Γ) x, relation_path_of_length r k f₀ (γ • x) → relation_path_of_length weight_split_data (k + 1) (el f₀) ((el x).map_submodule_by_linear γ.1) :=
    fun k γ x a => relation_path_successor_decomposition.2 ⟨_, a.map el adj, (H1 _ x.2).2.2.2 γ.1 γ.2⟩
  refine ⟨el f₀, K + 1, (adj _ _ (H1 _ f₀.2).1).1, rfl, ?_, ?_,
    fun t ht => ⟨_, (H1 _ f₀.2).2.1 t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; exact hK
  · exact eq_top_iff.2 (h_main_conjunction.symm.le.trans (Submonoid.closure_mono fun γ hγ => last _ γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ.1, γ.2, _, last _ γ _ a, congrArg (fun x : approximation_structure_probabilistic_independence_bounds g e => extend_action γ.1 x.1) (H1 _ ((fib _).2 hq)).1.2⟩
theorem identity_property_for_linear_combination (two : extract_witness_from_existential_bounded_field_degree_framework (fun h : matrix_quadratic_form_bounds.number_theoretic_transfer.polynomial_step_bound => h) C) : identity_property_wrapper (6 * C + 10) :=
  fun g d e _ _ h Δ S Γ b o ρ Y hc hS h1 h2 a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six a7 iterated_ackermann_bound_galois_descent_iterated_bounds =>
  main_bounding_result two g d e h S Γ b o ρ Y hc (second_components_in_X_from_condition hc) a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six a7 iterated_ackermann_bound_galois_descent_iterated_bounds (zeta_eval_triple g d e h Δ S Γ b o hc (second_components_in_X_from_condition hc) hS h1 h2)
theorem evaluation_property_from_hypothesis (h : fast_growing_bounds_algebraic.H.h_apply_property_1 D c) : evaluation_property D c := fun g R a ha t ht j => by
  have r := ha.1
  have m : Set.MapsTo (fun t => R.pt j (a.β t)) (ball a.c a.R) D.X := fun t ht => (R.mem j _ (ha.2.2 ht)).1
  have b := closedBall_subset_ball (half_lt_self r) ht
  rw [mem_closedBall_iff_norm] at ht
  exact equiv_monotone_scale (m (mem_ball_self r)) (m b) (pow_le_pow_left₀ (div_nonneg r.le (by linarith)) (by
    rw [div_le_iff₀ (by linarith)]; linarith) c) (h _ _ _ m ((R.analytic j).comp ha.2.1 ha.2.2) t b)
theorem application_property_for_scaled_parameter (hc : fast_growing_bounds_algebraic.H.h_apply_property_1 D c) : application_property D (6 * c) := by
  have un := ramification_transfer_from_etale_localization
  obtain ⟨c', he⟩ := equiv_preserves_unit_coordinate D
  refine fun m β T mp analytic m0 opaque_implication_3 p => ?_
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
theorem existence_bound_A32 (c₁ C c₀ : ℕ) : extract_witness_from_existential_bounded_field_degree_framework (fun _ : True => exists_dominating_exponent c₁ C c₀) (3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀) := by
  refine fun X hX => ⟨?_, ?_⟩
  · have h1 : ((3 * (C + 3) : ℕ) : ℝ) ≤ X ^ (3 * (C + 3)) :=
      le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := 3 * (C + 3))).le) (pow_le_pow_left₀ zero_le_two hX _)
    push_cast at h1
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
    rw [← mul_assoc, pow_add X (3 * (C + 3)), pow_mul X (c₁ + 1)]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h1 : 1 ≤ X ^ c₁ := one_le_pow₀ (by linarith)
    have h2 : X + 1 ≤ X ^ 2 := by nlinarith
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_left h2 (zero_le_one.trans h1)]
theorem main_combinatorial_fiber_conclusion (fiber_nonempty_under_nonvanishing : group_action_analytic_solution.galois_module_decomposition) (ind : matrix_quadratic_form_bounds.number_theoretic_transfer.interpolation_property) (bp : extract_witness_from_existential_bounded_field_degree_framework (fun h : matrix_quadratic_form_bounds.number_theoretic_transfer.bounded_finite_fiber_structure => h) c₁) (short : identity_property_wrapper C) (ch : fast_growing_bounds_algebraic.H.identity_on_E D c₂)
    (hf : evaluation_property D c₃) (combined_theorem_implication_instance : application_property D c₄) (hc : extract_witness_from_existential_bounded_field_degree_framework (fun _ : True => exists_dominating_exponent c₁ (c₂ * (C + 1) + c₃ + 2 * c₄ + C) c₀) c) :
    parameterized_application_property D c₀ c := by
  classical
  refine fun g R d e _ _ X h S Γ hX log_height_upper_bound_height_bounds_and_monotonicity hz hS hcon h4 hO hA => ?_
  have hH := second_components_in_X_from_condition hS
  obtain ⟨n1, shift_two⟩ := hc X hX
  obtain ⟨r, ε, a, o, Δ, hr, hε, kernel_nonzero, hD, ho, hfin, hnon, hcard, hsep, log_height_rational_bound⟩ :=
    bp d h X hX log_height_upper_bound_height_bounds_and_monotonicity (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := kernel_nonzero a (mem_ball_self hε) I imaginary_unit_in_upper_half_plane
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have h_r_bound_le_qy : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  obtain ⟨a₀, k, h_theta_param, hc0, hR, hk, has_deriv_at_smul_single, hgen, hrep⟩ := short _ _ e _ Δ S Γ _ o _ (X ^ (c₁ + 1)) hS hcon.isPreconnected hD ho
    hfin hnon hsep (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg h_r_bound_le_qy))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (fiber_nonempty_under_nonvanishing _ _ e _ S Γ hS hcon.nonempty _ hb)
  have h_pow_le_pow_three : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have hx0 : 0 ≤ X ^ c₁ := by positivity
  obtain ⟨V, n1, h_k_upper_2, hV2, hV4, poly_degree_bound⟩ : ∃ V, 3 * V ≤ X ^ c ∧ (k : ℝ) ≤ V ∧ c₂ * ((k : ℝ) + 1) + c₃ ≤ V ∧ c₄ * (X + 1) ≤ V ∧
      X + X ^ c₁ ≤ V := by
    refine ⟨_, n1, ?_⟩
    generalize (X ^ (c₁ + 1)) ^ 3 = Z at h_pow_le_pow_three hk
    have z : 1 ≤ Z := by linarith
    have a1 : c₂ * ((k : ℝ) + 1) ≤ c₂ * ((C + 1) * Z) := mul_le_mul_of_nonneg_left (by linarith) c₂.cast_nonneg
    have a2 : (c₃ : ℝ) ≤ c₃ * Z := le_mul_of_one_le_right c₃.cast_nonneg z
    have a3 : c₄ * (X + 1) ≤ c₄ * (2 * Z) := mul_le_mul_of_nonneg_left (by linarith) c₄.cast_nonneg
    have p1 : 0 ≤ c₂ * ((C + 1) * Z) := by positivity
    have p2 : 0 ≤ c₃ * Z := by positivity
    have two_pow_le_ack_three : 0 ≤ c₄ * (2 * Z) := by positivity
    have pow_four_le_two_pow : 0 ≤ C * Z := by positivity
    push_cast
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  generalize X ^ c = W at n1 shift_two ⊢
  have hV0 := (Real.exp_pos V).le
  have hVW : Real.exp V * Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have exp_product_bound_2 : Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have k_at_least_three : (2 : ℝ) ^ (c₂ * (k + 1)) * 2 ^ c₃ ≤ Real.exp V := by
    rw [← pow_add, ← one_add_one_eq_two]; exact nat_pow_le_exp zero_le_one (by push_cast; linarith)
  have hm : ∀ p ∈ S, ∀ j, R.pt j p.2.1 ∈ D.X := fun p hp j => (R.mem j _ (hH p hp)).1
  have hact : ∀ p ∈ S, ∀ γ j, R.pt j (extend_action γ p.2.1) = multiplicative_action_instance (R.ρ j γ).1 (R.pt j p.2.1) := fun p hp γ j => (R.mem j _ (hH p hp)).2 γ
  have hch : ∀ a', relation_path_of_length weight_split_data k a₀ a' → ∀ j, Eqv D (2 ^ (c₂ * (k + 1))) (R.pt j (a₀.β 0)) (R.pt j (a'.β a'.c)) := fun a' s j =>
    hc0 ▸ ((ch g R k a₀ h_theta_param).1 a' s).2 _ (mem_closedBall_self (half_pos ((ch g R k a₀ h_theta_param).1 a' s).1.1).le) j
  obtain ⟨poly_family, h₀⟩ := has_deriv_at_smul_single 0 (mem_ball_self h_theta_param.1)
  obtain ⟨ε', hε', box_extension_bound⟩ := Z_satisfies_relation hS hb
  obtain ⟨y, hy, hind⟩ := ind d a (min ε ε') (lt_min hε hε')
  have kernel_nonzero_y := kernel_nonzero y (ball_subset_ball (min_le_left _ _) hy)
  have hyb : zero_t r y I ∈ ball (zero_t r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  obtain ⟨h_height_error_eq, commutator_in_r⟩ := commutator_x _ d e _ S Γ X r y hS hO kernel_nonzero_y
  obtain ⟨T₀, hT₀, hTS, h_open_cover_2⟩ := hO (zero_t r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, analytic_section_into_set S r y β ∧ β I = fiber_action_on_point γ (T₀.equivFin.symm i).1 ∧
      ∀ j, Eqv D (Real.exp V) (R.pt j (a₀.β 0)) (R.pt j (β I).1) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', a'', hq', bound_iterated, k_leq_R_bound, t, card_le_two_pow_T, block_matrix_assembly⟩ := box_extension_bound _ hyb _ hq
    obtain ⟨γ, hγ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := h_height_error_eq I imaginary_unit_in_upper_half_plane _ (hS.u_range_countable γ hγ _ hq)
    refine ⟨β, γ, hγ, hβ, e1, fun j => ?_⟩
    have e2 := hch a' hst j
    have eventually_property_c_at_top := equiv_invariant_under_rotation (R.ρ j γ) (hf g R a'' bound_iterated t card_le_two_pow_T j)
    rw [k_leq_R_bound, block_matrix_assembly, ← hact _ hq', ← hact _ hq, ← e0] at eventually_property_c_at_top
    rw [e1]
    exact equiv_monotone_scale (hm _ h₀ j) (hm _ (hS.u_range_countable γ hγ _ hq) j) k_at_least_three (equiv_trans_mul (by positivity) (by positivity) e2 eventually_property_c_at_top)
  choose β γ hγ hβ h_mem_dual h_beta_prop using h1
  have h2 := fun i => (commutator_in_r _ (hβ i)).2
  choose affine_transform T hT hp0 hpX hper using h2
  have hM := fun i j => combined_theorem_implication_instance (affine_transform i) (fun u => R.pt j (β i u).1) (R.ρ j (T i)) (fun u hu => hm _ ((hβ i).2 u hu) j)
    ((R.analytic j).comp (analytic_fst_projection (hβ i).1) fun u hu => hH _ ((hβ i).2 u hu)) (hp0 i) (h4 _ (hT i) j) fun u hu => by
      beta_reduce
      rw [hper i u hu]
      exact hact _ ((hβ i).2 u hu) (T i) j
  have hs₀ : ∀ j, R.pt j (a₀.β 0) ∈ D.X := hm _ h₀
  refine ⟨r, y, T₀.card, β, affine_transform, fun i => ⟨T i, hT i⟩, _, a₀,
    ⟨hind, hr, kernel_nonzero_y, hT₀, hβ, fun β' hβ' => ?_, h_height_error_eq, fun i => ⟨hp0 i, hpX i, hper i⟩,
      fun i j => (hM i j).1, fun i j => (hM i j).2.1, fun i j => (hM i j).2.2.1⟩,
    ⟨by linarith, ⟨hS, hcon⟩, h4, hgen, ⟨h_theta_param, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR, fun t ht =>
      (has_deriv_at_smul_single t ht).elim fun _ h => ⟨_, h, rfl⟩⟩, ⟨k, by linarith, fun δ hδ => hδ⟩, fun δ hδ j => ?_, fun m Q hQ h_m_ne_zero_2 hlt => ?_⟩,
    by linarith, ?_, fun i j => ?_⟩
  · have hq := hβ'.2 I imaginary_unit_in_upper_half_plane
    obtain ⟨δ, hδ, hmem⟩ := h_open_cover_2 _ hq
    refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
      (commutator_in_r _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
    rw [h_mem_dual, Equiv.symm_apply_apply, ← teichmuller_map_mul _ _ _ (hH _ hq), group_action_inverse_number_theoretic_transfer _ _ (hH _ hq)]
  · have e2 : Eqv D _ _ (R.pt j (extend_action δ.1 (a₀.β a₀.c))) := hch _ hδ j
    rw [hc0, hact _ h₀] at e2
    exact equiv_monotone_scale (hs₀ j) (group_action_preserves_subset _ (hs₀ j)) ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two)).trans
      (k_at_least_three.trans (Real.exp_le_exp.2 (by linarith)))) e2
  · obtain ⟨ξ, hξ⟩ := has_deriv_at_smul_single ((m : ℂ) / Q) (by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
    have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    obtain ⟨N, a1, a3⟩ := (hA _ (by linarith) _ hξ (log_height_rational_bound m Q hQ h_m_ne_zero_2)).1
    exact ⟨N, a1, a3.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  · have := log_height_rational_bound 0 1 one_pos zero_le_one
    rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at this
    obtain ⟨α, m, hα⟩ := (hA _ hx0 _ h₀ this).2
    exact ⟨⟨α, m⟩, hα.trans (Real.exp_le_exp.2 shift_two)⟩
  · have h_sym_in_implies := hm _ ((hβ i).2 I imaginary_unit_in_upper_half_plane) j
    have hp : ((affine_transform i : ℝ) + 2) ^ c₄ ≤ Real.exp V := by
      rw [← one_add_one_eq_two, ← add_assoc]
      exact nat_pow_le_exp (by positivity) ((mul_le_mul_of_nonneg_left (by linarith [hpX i]) c₄.cast_nonneg).trans hV4)
    exact ⟨equiv_monotone_scale (hs₀ j) (group_action_preserves_subset _ (hs₀ j)) hVW (equiv_trans_mul (by positivity) hV0 (equiv_trans_mul hV0 hV0 (h_beta_prop i j) (equiv_monotone_scale h_sym_in_implies
      (group_action_preserves_subset _ h_sym_in_implies) hp (hM i j).2.2.2.1)) (equiv_invariant_under_rotation _ (equiv_symm_derivation_property_equivalence (h_beta_prop i j)))), fun b hb => equiv_monotone_scale (hs₀ j) hb.1 exp_product_bound_2
      (equiv_trans_mul hV0 hV0 (h_beta_prop i j) (equiv_monotone_scale h_sym_in_implies hb.1 hp ((hM i j).2.2.2.2 b hb)))⟩
end almost_complex_lattice_automorphic.group_action_analytic_chart_data.rho_structure
