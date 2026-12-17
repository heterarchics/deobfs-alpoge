import Proofs.chart_correspondence_lipschitz

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering.height_reduction
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix Complex Metric Filter Topology K group_action_analytic_chart_data.rho_structure
open group_action_analytic_solution (chart_data_structure)
variable {D : data_bundle_almost_complex_lattice_automorphic} (c : chart_data_structure D) {R b : ℕ}

def good_point_structure_analytic_rigidity_jet_transfer (u : ℝ) : Prop := ∀ v₀ v y, G c v₀ D.y₀ → G c v y → ‖v - v₀‖ ≤ u ∧ ∀ η : ℝ, u * ‖v - v₀‖ ≤ η → 2 * η ≤ 1 → ∀ x,
  x ⬝ᵥ D.real_quadratic_operator y *ᵥ x ≤ (1 + 2 * η) * (x ⬝ᵥ D.real_quadratic_operator D.y₀ *ᵥ x) ∧ x ⬝ᵥ D.real_quadratic_operator D.y₀ *ᵥ x ≤ (1 + 2 * η) * (x ⬝ᵥ D.real_quadratic_operator y *ᵥ x)
theorem eventually_property_c_at_top : ∀ᶠ u in atTop, good_point_structure_analytic_rigidity_jet_transfer c u := by
  obtain ⟨K, -, h⟩ := unit_avoidance_subset c
  obtain ⟨C, hC⟩ := c.op.2.2.1.exists_norm_le
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop (C + C)] with u l l' v₀ v y m m'
  refine ⟨(norm_sub_le _ _).trans ((add_le_add (hC _ m'.lift_zero_mem) (hC _ m.lift_zero_mem)).trans l'), fun η k k' => ?_⟩
  exact m'.scaled_y0 ▸ h v η (m.to_lex_ordering ▸ (mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans k) (by linarith)
theorem D4_vec_mul_injective {s : Sc} [class_preserves_equivalence theta_series_sum_theta_series_lie_algebra s] [diophantine_approx_class s D 0] [K.algebraic_element ℝ s c.B 1] : derivation_eval_structure (s.tower_10_pow_100 99) (good_point_structure_analytic_rigidity_jet_transfer c) := by
  unfold good_point_structure_analytic_rigidity_jet_transfer
  exact predicate_approximation_truncation s 99

theorem approximate_function {K : ℝ} (K0 : 0 < K) (h : good_point_structure_analytic_rigidity_jet_transfer c K) (β : ℂ → vec_2 D.n ℝ) (z : ℂ) (R : ℝ) (m : Set.MapsTo β (ball z R) D.X)
    (analytic : AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z R)) (t : ℂ) (ht : t ∈ ball z R) (l : K * K * (‖t - z‖ / R) ≤ 1 / 2) :
    H.Eqv D (1 + 2 * (K * K * (‖t - z‖ / R))) (β z) (β t) := by
  obtain ⟨F, -, hF⟩ := group_action_analytic_solution.bilinear_symplectic_bounds.left c
  obtain ⟨a, ha, e⟩ := transpose_2 (m (mem_ball_self (pos_of_mem_ball ht)))
  have ha' := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.inverse_preserves_condition_galois_analytic_approximation ha
  have e' : a⁻¹ *ᵥ β z = D.y₀ := e ▸ (inv_mul_cancel_action ha.1 _).1
  have k := fun u hu => h _ _ _ (cd_satisfies_correspondence group_action_analytic_solution.polynomial_data_structure.y0_in_X_adjoint_action_invariant_subspace) (cd_satisfies_correspondence (ha'.2 (β u) (m hu)))
  have d : DifferentiableOn ℂ (fun u => c.cd (a⁻¹ *ᵥ β u)) (ball z R) :=
    ((transfer_structure_congruence.Ab.tau_difference_formula c L.lie_algebra_property_instance L.lie_instance ha').comp (f := fun u => F (D.co D.y₀ (β u)))
      (fun u hu => ((group_action_analytic_solution.analytic_matrix_valued_functions.linear_combination_of_evaluations F _).comp (analytic u hu)).differentiableAt.differentiableWithinAt)
      fun u hu => Set.mem_of_eq_of_mem (hF _ (m hu)) (c.bij.2 _ (m hu)).1).congr fun u hu => by
        rw [Function.comp_apply, hF _ (m hu), (c.bij.2 _ (m hu)).2.1]
  have s := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := K) d (fun u hu => by
    beta_reduce; rw [e']; exact mem_closedBall_iff_norm.2 (k u hu).1) ht
  rw [e', dist_eq_norm, dist_eq_norm] at s
  have := equiv_invariant_under_linear_map ha.1 (y := D.y₀) (y' := a⁻¹ *ᵥ β t) (κ := 1 + 2 * (K * K * (‖t - z‖ / R)))
    ((k t ht).2 _ ((mul_le_mul_of_nonneg_left s K0.le).trans_eq (by ring)) (by linarith))
  rwa [e, (inv_mul_cancel_action ha.1 _).2] at this

open H (Eqv) in
theorem error_bound_for_injective_evaluation {K : ℝ} (K0 : 0 < K) (h : ∀ (β : ℂ → vec_2 D.n ℝ) z (R : ℝ), Set.MapsTo β (ball z R) D.X →
    AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z R) → ∀ t ∈ ball z R, K * (‖t - z‖ / R) ≤ 1 / 2 →
      H.Eqv D (1 + 2 * (K * (‖t - z‖ / R))) (β z) (β t)) {c : ℕ} (hc : 2 * K ≤ c) : analytic_equivalence_bound_diophantine_approximation_and_covering D c := fun β z R m analytic t ht => by
  have l : 0 < R - ‖t - z‖ := sub_pos.2 (mem_ball_iff_norm.1 ht)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * K * ‖t - z‖ / (R - ‖t - z‖))
  have n0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  obtain ⟨w, rfl⟩ : ∃ w, t = z + n * w := ⟨(t - z) / n, by
    rw [mul_div_cancel₀ _ (by exact_mod_cast n0.ne'), add_sub_cancel]⟩
  have fiber_norm_scaling : ∀ k : ℕ, ‖z + k * w - z‖ = k * ‖w‖ := fun k => by rw [add_sub_cancel_left, norm_mul, norm_natCast]
  rw [fiber_norm_scaling] at l hn ⊢
  have w_is_grade_zero := norm_nonneg w
  have l1 : 2 * K * ‖w‖ ≤ R - n * ‖w‖ := le_of_mul_le_mul_left (by rw [div_lt_iff₀ l] at hn; linarith) n0
  suffices ∀ k : ℕ, k ≤ n → H.Eqv D ((R / (R - k * ‖w‖)) ^ c) (β z) (β (z + k * w)) from this n le_rfl
  intro k hk
  induction k with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero, zero_mul, zero_mul, sub_zero, add_zero, div_self (pos_of_mem_ball ht).ne', one_pow]
    exact equiv_refl_derivation_property_equivalence
  | succ k ih =>
    have matrix_right_inverse := mul_le_mul_of_nonneg_right (show (k : ℝ) + 1 ≤ n by exact_mod_cast hk) w_is_grade_zero
    have matrix_left_inverse : 0 ≤ k * ‖w‖ := by positivity
    obtain ⟨r, hr⟩ : ∃ r, r = R - k * ‖w‖ := ⟨_, rfl⟩
    have r1 : 0 < r - ‖w‖ := by linarith
    have height_zero_real : 0 < r := by linarith
    have pair_relation_def : 0 < R := by linarith
    have s : ball (z + k * w) r ⊆ ball z R := ball_subset_ball' (by rw [dist_eq_norm, fiber_norm_scaling]; linarith)
    have b : z + k * w + w ∈ ball (z + k * w) r := by rw [mem_ball_iff_norm, add_sub_cancel_left]; linarith
    have := h β _ r (m.mono_left s) (analytic.mono s) _ b (by
      rw [add_sub_cancel_left, ← mul_div_assoc, div_le_iff₀ height_zero_real]; linarith)
    rw [add_sub_cancel_left] at this
    have := equiv_trans_mul (by positivity) (by positivity) (hr ▸ ih (Nat.le_of_succ_le hk)) (equiv_monotone_scale (κ' := (r / (r - ‖w‖)) ^ c)
      (m (s (mem_ball_self height_zero_real))) (m (s b)) (by
        have p : 0 ≤ ‖w‖ / r := by positivity
        calc _ ≤ 1 + c * (‖w‖ / r) := by nlinarith
          _ ≤ _ := one_add_mul_le_pow (by linarith) c
          _ ≤ _ := pow_le_pow_left₀ (by positivity) (by
            rw [one_add_div height_zero_real.ne', div_le_div_iff₀ height_zero_real r1]; nlinarith) c) this)
    rw [← mul_pow, div_mul_div_cancel₀ height_zero_real.ne', hr] at this
    rwa [Nat.cast_succ, Nat.cast_succ, add_one_mul, add_one_mul, ← add_assoc, ← sub_sub]


theorem radius_bound_implies_property (h : bounded_integral_element_bounded_integrality D R) (l : A 208 R ≤ b) : analytic_equivalence_bound_diophantine_approximation_and_covering D b := by
  obtain ⟨c, a⟩ := small h
  have h' := monotone_in_rank_bound h (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl (j := 106))
  have := holds_free_lattice_evaluation.opaque_prop_two_as_bounded_equivalence_instance_two.sc_from_ack_two h'.1
  have : diophantine_approx_class (sc_from_ack_two h'.1) D 0 := ⟨h'⟩
  have := basis_implies_k_property (s := sc_from_ack_two h'.1) (j := 0) a
  have K0 : (0 : ℝ) < A 206 R := Nat.cast_pos.2 (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements h.1 (a := 1) (by omega))
  refine error_bound_for_injective_evaluation (mul_pos K0 K0) (approximate_function c K0 (asymptotic_relation_real_one_dim (gl_scaling_invariance.tower_one_lower_bound h'.1 (j := 99)) (D4_vec_mul_injective c (s := sc_from_ack_two h'.1)) (eventually_property_c_at_top c) (by rw [gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence, gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence]))) ?_
  exact_mod_cast (count_in_set (sc_from_ack_two h.1) (2 * ((sc_from_ack_two h.1).tower_10_pow_100 206 * (sc_from_ack_two h.1).tower_10_pow_100 206)) 208).trans l
theorem analytic_equivalence_bound_exists {F : ℕ → ℕ} (g : fast_growing_structure F) : analytic_equivalence_bound_instance (iterate_99 F) := fun _ R _ h l => radius_bound_implies_property h ((infl_bound_via_A g (n := 99) (by omega) R).trans l)

end fast_growing_bounds_algebraic.diophantine_approximation_and_covering.height_reduction
