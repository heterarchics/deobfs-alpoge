import Proofs.covering_map_analytic_action
import Proofs.projection_intertwining
import Proofs.continuity_lie_algebra_maps
import Proofs.symplectic_bilinear_bounds
import Proofs.lie_algebra_ad_stability
import Proofs.scalar_mul_congruence
import Proofs.noetherian_analytic_equiv

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_chart_data.rho_structure
open Matrix Complex almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H Filter Topology Metric
open MvPolynomial (eval)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out relation_path_of_length well_separated_set weight_ker_subgroup matrix_compatibility_under_map weight_exception_sum_bound size_bound_class int_to_complex_polynomial zero_t sub_module_closure_inductive fraction_ring_embedding cocycle_like_condition p_adic_valuation_bound_spectral_decomposition_core relation_base_case_iff_equality relation_path_successor_decomposition relation_path_length_one_iff)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup full_point approximation_structure_probabilistic_independence_bounds good_set_conditions fiber_action_on_point extend_action multiplicative_submultiplicative upper_triangle_function)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family)
open almost_complex_lattice_automorphic.N (is_good_transform)
open almost_complex_lattice_automorphic.L (gl_int_to_matrix_R)
variable {D : data_bundle_almost_complex_lattice_automorphic} {y y' y'' : vec_2 D.n ℝ} {κ κ' : ℝ} {a a' : sq_matrix D.n ℝ}

theorem prime_span_is_prime (h : y ∈ D.X) : (D.real_quadratic_operator y).PosDef := (L.X_mem_domain_of_L h).2
theorem twisted_form_nonneg (h : y ∈ D.X) (x : vec_2 D.n ℝ) : 0 ≤ x ⬝ᵥ D.real_quadratic_operator y *ᵥ x :=
  let ⟨_, s0, hs⟩ := group_action_analytic_solution.bilinear_symplectic_bounds.pos_def_lower_bound_bilinear_symplectic_bounds (prime_span_is_prime h); (mul_nonneg s0.le (sq_nonneg _)).trans (hs x)
theorem equiv_refl_derivation_property_equivalence : Eqv D 1 y y := fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩
theorem equiv_symm_derivation_property_equivalence (h : Eqv D κ y y') : Eqv D κ y' y := fun x => (h x).symm
theorem equiv_monotone_scale (m : y ∈ D.X) (m' : y' ∈ D.X) (l : κ ≤ κ') (h : Eqv D κ y y') : Eqv D κ' y y' := fun x =>
  ⟨(h x).1.trans (mul_le_mul_of_nonneg_right l (twisted_form_nonneg m x)), (h x).2.trans (mul_le_mul_of_nonneg_right l (twisted_form_nonneg m' x))⟩
theorem equiv_trans_mul (k : 0 ≤ κ) (k' : 0 ≤ κ') (h : Eqv D κ y y') (h' : Eqv D κ' y' y'') : Eqv D (κ * κ') y y'' := fun x =>
  ⟨(h' x).1.trans ((mul_le_mul_of_nonneg_left (h x).1 k').trans_eq (by ring)),
    (h x).2.trans ((mul_le_mul_of_nonneg_left (h' x).2 k).trans_eq (by ring))⟩
theorem diag_inv_congruence (h : is_good_transform D a) (y x : vec_2 D.n ℝ) : x ⬝ᵥ D.real_quadratic_operator (a *ᵥ y) *ᵥ x = (a⁻¹ *ᵥ x) ⬝ᵥ D.real_quadratic_operator y *ᵥ (a⁻¹ *ᵥ x) := by
  rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.P.inverse_transform_action h, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec]
theorem equiv_invariant_under_linear_map (h : is_good_transform D a) (e : Eqv D κ y y') : Eqv D κ (a *ᵥ y) (a *ᵥ y') := fun x => by
  rw [diag_inv_congruence h, diag_inv_congruence h]; exact e _
theorem rotation_is_orthogonal {γ : gl_int D.n} (h : γ ∈ D.tag_of 3) : uniformly_expressible_family D (gl_int_to_matrix_R ℝ γ) :=
  have k := (((L.field_property_instance D 3).1 γ).1 h).1
  ⟨⟨isUnit_det_of_right_inverse (L.gl_int_to_matrix_R_inv γ).1, L.ad_int_equivariance k⟩, fun y hy => k.2.subset ⟨y, hy, rfl⟩⟩
theorem group_action_preserves_subset (γ : D.tag_of 3) (h : y ∈ D.X) : multiplicative_action_instance γ.1 y ∈ D.X := (rotation_is_orthogonal γ.2).2 y h
theorem equiv_invariant_under_rotation (γ : D.tag_of 3) (e : Eqv D κ y y') : Eqv D κ (multiplicative_action_instance γ.1 y) (multiplicative_action_instance γ.1 y') := equiv_invariant_under_linear_map (rotation_is_orthogonal γ.2).1 e
theorem action_composition_group_action_height_bounds_2 {n : ℕ} (γ δ : gl_int n) (y : vec_2 n ℝ) : multiplicative_action_instance (γ * δ) y = multiplicative_action_instance γ (multiplicative_action_instance δ y) :=
  (congrArg (· *ᵥ y) (L.gl_int_to_matrix_R_mul γ δ)).trans (mulVec_mulVec _ _ _).symm
theorem gl_rep_one {n : ℕ} (y : vec_2 n ℝ) : multiplicative_action_instance 1 y = y := (congrArg (· *ᵥ y) L.gl_int_to_matrix_R_one).trans (one_mulVec y)
theorem action_inv_right {n : ℕ} (γ : gl_int n) (y : vec_2 n ℝ) : multiplicative_action_instance γ⁻¹ (multiplicative_action_instance γ y) = y := by rw [← action_composition_group_action_height_bounds_2, inv_mul_cancel, gl_rep_one]
theorem transpose_2 (h : y ∈ D.X) : ∃ a, uniformly_expressible_family D a ∧ a *ᵥ D.y₀ = y :=
  let ⟨Y, _, _, e⟩ := (L.lie_algebra_property_instance _ D.L D.y₀ D.mem).2.2.2.2.2.1 y h; ⟨_, L.exp_ad_preserves_data_structure D Y, e.symm⟩
theorem inv_mul_cancel_action (h : is_good_transform D a) (x : vec_2 D.n ℝ) : a⁻¹ *ᵥ a *ᵥ x = x ∧ a *ᵥ a⁻¹ *ᵥ x = x := by
  rw [mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ h.1, mul_nonsing_inv _ h.1, one_mulVec, and_self]

theorem dot_product_bound_derivation_property_equivalence {n : ℕ} {u v : vec_2 n ℝ} {A B : ℝ} (h : ∀ i, |u i| ≤ A) (h' : ∀ i, |v i| ≤ B) : |u ⬝ᵥ v| ≤ n * (A * B) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (abs_mul _ _).trans_le
    (mul_le_mul (h i) (h' i) (abs_nonneg _) ((abs_nonneg _).trans (h i)))).trans_eq (by simp))

theorem nat_poly_bound_growth_bound_predicates (K : ℝ) (k : ℕ) : ∃ c : ℕ, ∀ B : ℝ, 2 ≤ B → K * B ^ k ≤ B ^ c := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt K (one_lt_two (α := ℝ))
  refine ⟨j + k, fun B h => ?_⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (hj.le.trans (pow_le_pow_left₀ zero_le_two h j)) (by positivity)

theorem matrix_eq_entrywise (D : data_bundle_almost_complex_lattice_automorphic) : ∃ K : ℝ, 0 ≤ K ∧ ∀ a, is_good_transform D a → ∀ y ∈ D.X, ∀ i j, |a i j| ≤ K * ((1 + ‖a *ᵥ y‖) * (1 + ‖y‖)) := by
  obtain ⟨C, h⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.sequence_selector_def (D := D)
  refine ⟨D.n * C ^ 2, by positivity, fun a ha y m i j => ?_⟩
  obtain ⟨b, hb, rfl⟩ := transpose_2 m
  have := dot_product_bound_derivation_property_equivalence (fun k => (h (a * b) ⟨det_mul a b ▸ ha.1.mul hb.1.1, L.parabolic_automorphism_structure.mul ha.2 hb.1.2⟩ i k).1) fun k => (h b hb.1 k j).2
  rw [← mulVec_mulVec] at this
  exact ((congrArg (fun M : sq_matrix D.n ℝ => |M i j|) (mul_nonsing_inv_cancel_right b a hb.1.1)).symm.trans_le this).trans_eq (by ring)

theorem low (D : data_bundle_almost_complex_lattice_automorphic) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ D.X, ∀ x, ‖x‖ ^ 2 ≤ K * (1 + ‖y‖) ^ 2 * (x ⬝ᵥ D.real_quadratic_operator y *ᵥ x) := by
  obtain ⟨C, h⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.sequence_selector_def (D := D)
  obtain ⟨s, s0, hs⟩ := group_action_analytic_solution.bilinear_symplectic_bounds.pos_def_lower_bound_bilinear_symplectic_bounds (prime_span_is_prime (D := D) group_action_analytic_solution.polynomial_data_structure.y0_in_X_adjoint_action_invariant_subspace)
  refine ⟨(D.n * C) ^ 2 / s, by positivity, fun y m x => ?_⟩
  obtain ⟨b, hb, rfl⟩ := transpose_2 m
  obtain ⟨w, rfl⟩ : ∃ w, b *ᵥ w = x := ⟨_, (inv_mul_cancel_action hb.1 x).2⟩
  have := pow_le_pow_left₀ (norm_nonneg (b *ᵥ w)) ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i =>
    (dot_product_bound_derivation_property_equivalence (fun k => (h b hb.1 i k).1) (norm_le_pi_norm w)).trans (le_abs_self _)) 2
  rw [diag_inv_congruence hb.1, (inv_mul_cancel_action hb.1 w).1]
  refine this.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hs w) (by positivity)))
  rw [sq_abs]
  field_simp

theorem special_perm_commutes_with_product (m : y ∈ D.X) (m' : y' ∈ D.X) (h : ad D.L ℝ y *ᵥ y' = 0) : y = y' := by
  have p := L.X_mem_domain_of_L m
  obtain ⟨b, hb, e⟩ := (L.complexify_cone_eq_image p).1.subset (L.on_X_is_X m ▸ m')
  have e1 := (L.cayley_transform_equation hb).1 e.symm
  have t : L.left_mult_conjugation D.L y *ᵥ y' = y' := by
    rw [L.left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h, mulVec_zero, smul_zero, add_zero]
  rw [sub_mulVec, add_mulVec, one_mulVec, one_mulVec] at e1
  have e2 := congrArg (L.left_mult_conjugation D.L y *ᵥ ·) e1
  simp only [mulVec_sub, mulVec_add, (L.left_mult_matrix_is_invertible p.1).commutator_x, show L.left_mult_conjugation D.L y *ᵥ b = -b from hb.1, t, L.left_inverse_on_vector, L.ad_negation_simultaneous_diagonalization_lie,
    neg_mulVec] at e2
  exact smul_right_injective _ (two_ne_zero' ℝ) (show (2 : ℝ) • y = (2 : ℝ) • y' by linear_combination (norm := module) -e1 - e2)

theorem equiv_preserves_unit_coordinate : group_action_bounds := fun D => by
  obtain ⟨K, K0, hK⟩ := low D
  obtain ⟨K', K1, hK'⟩ := matrix_eq_entrywise D
  have kappa_injective := twisted_form_nonneg (D := D) group_action_analytic_solution.polynomial_data_structure.y0_in_X_adjoint_action_invariant_subspace D.y₀
  obtain ⟨c, hc⟩ := nat_poly_bound_growth_bound_predicates (K * 4 * (D.y₀ ⬝ᵥ D.real_quadratic_operator D.y₀ *ᵥ D.y₀)) 3
  obtain ⟨c', hc'⟩ := nat_poly_bound_growth_bound_predicates (K' * 4) (c + 1)
  refine ⟨c + c', fun y m => ⟨prime_span_is_prime m, fun y' m' => ⟨special_perm_commutes_with_product m m', fun κ e => ⟨fun γ h => equiv_invariant_under_rotation ⟨γ, h⟩ e, fun B h1 h2 h3 => ?_⟩⟩⟩⟩
  have bound_iterated : 1 ≤ B := one_le_two.trans h1
  have k_leq_R_bound := one_le_pow₀ bound_iterated (n := c)
  have n1 : ‖y'‖ ≤ B ^ c := by
    obtain ⟨b, hb, rfl⟩ := transpose_2 m'
    have := (e (b *ᵥ D.y₀)).2
    rw [diag_inv_congruence hb.1, (inv_mul_cancel_action hb.1 _).1] at this
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc _ ≤ _ := hK y m _
      _ ≤ K * (2 * B) ^ 2 * (B * (D.y₀ ⬝ᵥ D.real_quadratic_operator D.y₀ *ᵥ D.y₀)) := by
        gcongr
        · exact twisted_form_nonneg m _
        · linarith
        · exact this.trans (mul_le_mul_of_nonneg_right h2 kappa_injective)
      _ ≤ B ^ c := le_trans (le_of_eq (by ring)) (hc B h1)
      _ ≤ _ := le_self_pow₀ k_leq_R_bound two_ne_zero
  have shift_two : K' * ((1 + ‖y'‖) * (1 + ‖y‖)) ≤ B ^ (c + c') :=
    calc _ ≤ K' * ((2 * B ^ c) * (2 * B)) := by gcongr <;> linarith
      _ ≤ B ^ c' := le_trans (le_of_eq (by ring)) (hc' B h1)
      _ ≤ _ := pow_le_pow_right₀ bound_iterated (Nat.le_add_left _ _)
  refine ⟨n1.trans (pow_le_pow_right₀ bound_iterated (Nat.le_add_right _ _)), fun γ h e' => ⟨fun i j => ?_, fun i j => ?_⟩⟩
  · exact (hK' _ (rotation_is_orthogonal h).1 y m i j).trans (e' ▸ shift_two :)
  · have := hK' _ (rotation_is_orthogonal (inv_mem h)).1 y' m' i j
    rw [show gl_int_to_matrix_R ℝ γ⁻¹ *ᵥ y' = y from e' ▸ action_inv_right γ y, mul_comm (1 + ‖y‖)] at this
    exact this.trans shift_two

theorem chart_data_nonempty (D : data_bundle_almost_complex_lattice_automorphic) : Nonempty (group_action_analytic_solution.chart_data_structure D) := group_action_analytic_solution.analytic_matrix_valued_functions.ex L.lie_algebra_property_instance L.lie_instance theta_series_lie_algebra.good_uniformization_hypotheses.Q.differentiable_implies_analytic_opaque D

theorem unit_avoidance_subset (c : group_action_analytic_solution.chart_data_structure D) : ∃ K : ℝ, 0 < K ∧ ∀ v η, K * ‖v - c.cd D.y₀‖ ≤ η → η ≤ 1 / 2 → Eqv D (1 + 2 * η) D.y₀ (c.pt v) := by
  obtain ⟨m, e, -⟩ := c.bij.2 _ group_action_analytic_solution.polynomial_data_structure.y0_in_X_adjoint_action_invariant_subspace
  obtain ⟨s, s0, hs⟩ := group_action_analytic_solution.bilinear_symplectic_bounds.pos_def_lower_bound_bilinear_symplectic_bounds (prime_span_is_prime (D := D) group_action_analytic_solution.polynomial_data_structure.y0_in_X_adjoint_action_invariant_subspace)
  have analytic : group_action_analytic_solution.analytic_matrix_valued_functions.matrix_entry_analytic_analytic_matrix_valued_functions ℝ (fun v => D.real_quadratic_operator (c.pt v)) (c.cd D.y₀) :=
    .neg_2 (.mul (.const _) (.add (.const _) (.smul (.e_is_idempotent (.ad D.L (c.analytic.1 _ m))) 2)))
  obtain ⟨C, C0, h⟩ := (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 (analytic i) : AnalyticAt ℝ
    (fun v i j => D.real_quadratic_operator (c.pt v) i j) _).differentiableAt.isBigO_sub.exists_pos
  obtain ⟨δ, δ0, h⟩ := Metric.eventually_nhds_iff.1 h.bound
  refine ⟨D.n ^ 2 * C / s + 1 / δ, by positivity, fun v η h1 h2 x => ?_⟩
  have n := norm_nonneg (v - c.cd D.y₀)
  have n1 : 0 ≤ D.n ^ 2 * C / s * ‖v - c.cd D.y₀‖ := by positivity
  have shift_two : 0 ≤ 1 / δ * ‖v - c.cd D.y₀‖ := by positivity
  rw [add_mul] at h1
  have h3 := h (y := v) (by
    rw [dist_eq_norm, ← div_lt_one δ0, div_eq_inv_mul, ← one_div]; linarith)
  rw [e] at h3
  have h4 : |x ⬝ᵥ (D.real_quadratic_operator (c.pt v) - D.real_quadratic_operator D.y₀) *ᵥ x| ≤ _ := dot_product_bound_derivation_property_equivalence (norm_le_pi_norm x) fun i => dot_product_bound_derivation_property_equivalence
    (fun j => (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans h3)) (norm_le_pi_norm x)
  have h5 := h4.trans (le_trans (le_of_eq (by field_simp)) (mul_le_mul (show D.n ^ 2 * C / s * ‖v - c.cd D.y₀‖ ≤ η by linarith)
    (hs x) (by positivity) (by linarith)))
  rw [sub_mulVec, dotProduct_sub, abs_le] at h5
  have q0 := twisted_form_nonneg (D := D) group_action_analytic_solution.polynomial_data_structure.y0_in_X_adjoint_action_invariant_subspace x
  have eta_pos : 0 ≤ η := by linarith
  have := mul_nonneg eta_pos q0
  exact ⟨by linarith, by nlinarith [mul_nonneg this (sub_nonneg.2 h2), mul_le_mul_of_nonneg_left h5.1 eta_pos]⟩

theorem approximate_function (D : data_bundle_almost_complex_lattice_automorphic) : ∃ K : ℝ, 0 < K ∧ ∀ (β : ℂ → vec_2 D.n ℝ) z (R : ℝ), Set.MapsTo β (ball z R) D.X →
    AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z R) → ∀ t ∈ ball z R, K * (‖t - z‖ / R) ≤ 1 / 2 →
      Eqv D (1 + 2 * (K * (‖t - z‖ / R))) (β z) (β t) := by
  obtain ⟨c⟩ := chart_data_nonempty D
  obtain ⟨K, K0, h⟩ := unit_avoidance_subset c
  obtain ⟨F, -, hF⟩ := group_action_analytic_solution.bilinear_symplectic_bounds.left c
  obtain ⟨ρ, product_triple_homomorphism, hρ⟩ := c.op.2.2.1.subset_closedBall_lt 0 (c.cd D.y₀)
  refine ⟨K * ρ, by positivity, fun β z R m analytic t ht l => ?_⟩
  obtain ⟨a, ha, e⟩ := transpose_2 (m (mem_ball_self (pos_of_mem_ball ht)))
  have ha' := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.inverse_preserves_condition_galois_analytic_approximation ha
  have e' : a⁻¹ *ᵥ β z = D.y₀ := e ▸ (inv_mul_cancel_action ha.1 _).1
  have d : DifferentiableOn ℂ (fun u => c.cd (a⁻¹ *ᵥ β u)) (ball z R) :=
    ((transfer_structure_congruence.Ab.tau_difference_formula c L.lie_algebra_property_instance L.lie_instance ha').comp (f := fun u => F (D.co D.y₀ (β u)))
      (fun u hu => ((group_action_analytic_solution.analytic_matrix_valued_functions.linear_combination_of_evaluations F _).comp (analytic u hu)).differentiableAt.differentiableWithinAt)
      fun u hu => Set.mem_of_eq_of_mem (hF _ (m hu)) (c.bij.2 _ (m hu)).1).congr fun u hu => by
        rw [Function.comp_apply, hF _ (m hu), (c.bij.2 _ (m hu)).2.1]
  have s := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := ρ) d (fun u hu => by
    beta_reduce; rw [e']; exact hρ (c.bij.2 _ (ha'.2 _ (m hu))).1) ht
  rw [e', dist_eq_norm, dist_eq_norm] at s
  have := equiv_invariant_under_linear_map ha.1 (h _ _ ((mul_le_mul_of_nonneg_left s K0.le).trans_eq (by ring)) l)
  rwa [e, (c.bij.2 _ (ha'.2 _ (m ht))).2.1, (inv_mul_cancel_action ha.1 _).2] at this

theorem analytic_equivalence_bound_exists : analytic_equivalence_bound_instance := fun D => by
  obtain ⟨K, K0, h⟩ := approximate_function D
  obtain ⟨c, hc⟩ := exists_nat_ge (2 * K)
  refine ⟨c, fun β z R m analytic t ht => ?_⟩
  have l : 0 < R - ‖t - z‖ := sub_pos.2 (mem_ball_iff_norm.1 ht)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * K * ‖t - z‖ / (R - ‖t - z‖))
  have n0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  obtain ⟨w, rfl⟩ : ∃ w, t = z + n * w := ⟨(t - z) / n, by
    rw [mul_div_cancel₀ _ (by exact_mod_cast n0.ne'), add_sub_cancel]⟩
  have fiber_norm_scaling : ∀ k : ℕ, ‖z + k * w - z‖ = k * ‖w‖ := fun k => by rw [add_sub_cancel_left, norm_mul, norm_natCast]
  rw [fiber_norm_scaling] at l hn ⊢
  have w_is_grade_zero := norm_nonneg w
  have l1 : 2 * K * ‖w‖ ≤ R - n * ‖w‖ := le_of_mul_le_mul_left (by rw [div_lt_iff₀ l] at hn; linarith) n0
  suffices ∀ k : ℕ, k ≤ n → Eqv D ((R / (R - k * ‖w‖)) ^ c) (β z) (β (z + k * w)) from this n le_rfl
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

variable {g : main_structure_unitary_approximation_setup}
theorem property_preserved_under_action {a : bounded_by_iterated g} (ha : a.integral_at_top) (γ : multiplicative_submultiplicative g) : (a.map_submodule_by_linear γ).integral_at_top :=
  ⟨ha.1, (action_is_analytic_on_X γ).comp ha.2.1 ha.2.2, fun _ h => action_preserves_X_derivation_property_equivalence γ (ha.2.2 h)⟩
theorem relation_preserved_under_map_derivation_property_equivalence {k : ℕ} {a b : bounded_by_iterated g} (h : relation_path_of_length weight_split_data k a b) (γ : multiplicative_submultiplicative g) : relation_path_of_length weight_split_data k (a.map_submodule_by_linear γ) (b.map_submodule_by_linear γ) :=
  h.map (bounded_by_iterated.map_submodule_by_linear γ) fun _ _ ⟨h1, h2, h3, h4, h5⟩ => ⟨property_preserved_under_action h1 γ, property_preserved_under_action h2 γ, h3, h4, fun _ ht => congrArg (extend_action γ) (h5 ht)⟩
theorem relation_eq_on_ball_implies {a b : bounded_by_iterated g} (ha : a.integral_at_top) (hc : b.c = a.c) (hR : b.R = a.R) (h : Set.EqOn a.β b.β (ball a.c a.R)) :
    weight_split_data a b := by
  have := ha.1
  refine ⟨ha, ⟨hR ▸ ha.1, ?_, ?_⟩, ?_, ?_, h.mono Set.inter_subset_left⟩
  · rw [hc, hR]
    exact ha.2.1.congr isOpen_ball h
  · rw [hc, hR]
    exact ha.2.2.congr h
  · rw [hc, hR, sub_self, norm_zero, min_self]
    positivity
  · rw [hc, hR, sub_self, sub_self, abs_zero, norm_zero]

theorem unit_factor_two (u : analytic_equivalence_bound_instance) (D : data_bundle_almost_complex_lattice_automorphic) : ∃ c : ℕ, ∀ (g : main_structure_unitary_approximation_setup) (R : e7_structure D g) (a : bounded_by_iterated g), a.integral_at_top → ∀ t ∈ closedBall a.c (a.R / 2), ∀ j,
    Eqv D (2 ^ c) (R.pt j (a.β a.c)) (R.pt j (a.β t)) := (u D).imp fun c h g R a ha t ht j => by
  have r := ha.1
  have m : Set.MapsTo (fun t => R.pt j (a.β t)) (ball a.c a.R) D.X := fun t ht => (R.mem j _ (ha.2.2 ht)).1
  have b := closedBall_subset_ball (half_lt_self r) ht
  rw [mem_closedBall_iff_norm] at ht
  exact equiv_monotone_scale (m (mem_ball_self r)) (m b) (pow_le_pow_left₀ (div_nonneg r.le (by linarith)) (by
    rw [div_le_iff₀ (by linarith)]; linarith) c) (h _ _ _ m ((R.analytic j).comp ha.2.1 ha.2.2) t b)

theorem prod_pow_units : arc_relation_implication := fun u _ D => (unit_factor_two u D).imp fun c h g R k a ha => by
  refine ⟨?_, fun Γ A m γ hA ⟨L, hL, h_witness_60, hγ⟩ => ?_⟩
  · induction k with
    | zero => exact fun b hb => relation_base_case_iff_equality.1 hb ▸ ⟨ha, by rw [zero_add, mul_one]; exact h g R a ha⟩
    | succ k ih =>
      intro b' hb
      obtain ⟨b, hb, h1, h2, h3, -, h5⟩ := relation_path_successor_decomposition.1 hb
      have r := h1.1
      have reduction_coordinate_height_dichotomy : b'.c ∈ closedBall b.c (b.R / 2) := by
        rw [mem_closedBall_iff_norm, norm_sub_rev]
        linarith [min_le_left b.R b'.R]
      refine ⟨h2, fun t ht j => ?_⟩
      have := (ih b hb).2 _ reduction_coordinate_height_dichotomy j
      rw [h5 ⟨closedBall_subset_ball (half_lt_self r) reduction_coordinate_height_dichotomy, mem_ball_self h2.1⟩] at this
      rw [Nat.mul_succ, pow_add]
      exact equiv_trans_mul (by positivity) (by positivity) this (h g R b' h2 t ht j)
  have key : relation_path_of_length weight_split_data (L.length * (k + 1) + 1) a (a.map_submodule_by_linear L.prod.1) := by
    clear hL hγ
    induction L with
    | nil =>
      rw [List.length_nil, zero_mul, zero_add]
      exact relation_path_length_one_iff.2 (relation_eq_on_ball_implies ha rfl rfl fun t _ => (action_of_identity_is_identity _).symm)
    | cons δ L ih =>
      have h3 := ((hA δ (h_witness_60 δ List.mem_cons_self)).trans (relation_preserved_under_map_derivation_property_equivalence (ih fun x hx => h_witness_60 x (List.mem_cons_of_mem _ hx))
        δ.1)).trans (relation_path_length_one_iff.2 (relation_eq_on_ball_implies (b := a.map_submodule_by_linear (δ.1 * L.prod.1)) (property_preserved_under_action (property_preserved_under_action ha _) _) rfl rfl fun t ht =>
          (action_is_multiplicative_derivation_property_equivalence _ _ (ha.2.2 ht)).symm))
      rw [List.prod_cons, List.length_cons]
      convert h3 using 1
      ring
  subst hγ
  exact key.pad_prefix (by gcongr) (relation_eq_on_ball_implies (property_preserved_under_action ha _) rfl rfl fun _ _ => rfl)

end almost_complex_lattice_automorphic.group_action_analytic_chart_data.rho_structure
