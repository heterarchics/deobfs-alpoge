module
public import Proofs.rational_approximation_shadow
public import Proofs.eventually_approximation_bounds
import Proofs.cardinality_expectation_bound
import Proofs.projection_norm_bounds
import Proofs.good_point_mass_approximation
public import Proofs.schanuel_growth_parameters
public import Proofs.rational_approximation_data
public import Proofs.rational_lift_approximation
public import Proofs.dense_approximation_bounds
public import Proofs.energy_decrease_bounds

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
variable [bounded_height_framework_2.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space matrix_reduction_relation
variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ} (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.bounded_height_framework_2.schanuel_constants_2.approximation_bound_eventually (a c : ℕ) (ha : 1 ≤ a)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_growth_bound_2 : a + 1 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.al) (h_shift_bound : c + 1 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.be) : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s) (j : ℕ), j < n →
    ∀ (B : box_of_consecutive_weights s n C₀ j) (G : A.M.F), bounded_height_framework_2.schanuel_constants_2.rat_lift_offset_structure d 𝒮 B G ((bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a) (s.lam ^ c) → dist G (proj_onto_config_range B.Y G) ≤ 3 * (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.distance_lower_bound_projection hA h₀ 1 (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_X_satisfies_property n (le_trans (by norm_num) h₀),
    bounded_height_framework_2.schanuel_constants_2.eventually_lift_to_zmod,
    bounded_height_framework_2.schanuel_constants_2.eventually_positive h₀,
    bounded_height_framework_2.schanuel_constants_2.eventually_lam_one_le 1 a (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.seqs_positive_antitone,
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_t 4 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.lam_dominates_poly_in_t 2 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.J_dominates_poly_in_lam 1 c (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_J 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))] with s hd implies_sieve_eventually hat hP sc_inv_lam_pow_c scaled_lambda ht hl left_kernel_of_one_minus_eps hJ₁ 𝒮 j hj B G hG
  clear h_growth_bound_2 h_shift_bound
  have size : s.lift_to_extended_index n C₀ ≤ s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j) := (Nat.le_self_pow (by unfold ex; omega) _).trans (Nat.le_add_right _ _)
  have bool_generator : proper_analytic_action_data B.Y := (indep_pair_iff_probabilistic_independence_bounds_2.1 (B.bool_generator (s.sc_lower_bound_sc_parameter_definitions ..) (s.sc_lower_bound_sc_parameter_definitions ..))).2.1
  have unitary_approx_setup := implies_sieve_eventually _ B.Y size bool_generator
  refine dist_bound_via_group_action B.Y G fun g hg => ?_
  have lift := hG.lift.g (fun p => ((𝒮 p).T.S_G_is j hj.le).eqv) unitary_approx_setup.1 g
  rw [show loc_rename g (term_inv B.Y) = term_inv (loc_rename g B.Y) from rfl, hg] at lift
  have read := hd (g • G) G _ _ (hG.rat.g hA g) hG.rat (by linarith)
    (by linarith [le_self_pow₀ hJ₁ (by norm_num : 3 ≠ 0)])
  have linear_chaining_inequality : (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a ≤ 1 / 4 := (scaled_lambda.2.1 ha).trans (by rw [bounded_height_framework_2.schanuel_constants_2.scaled_lambda, pow_one, one_div]; gcongr)
  obtain ⟨p, ⟨h₁, h₂⟩, h₃⟩ := ((lift.holds_for_and hG.lift).holds_for_and read).almost_every_nonempty (by linarith) hP
  obtain ⟨E, hE⟩ := hat unitary_approx_setup p
  linarith [h₁ E hE, h₂ E hE, dist_triangle_right (A.fiber_map_x p.1 (g • G)) (A.fiber_map_x p.1 G) ((𝒮 p).map_2 ((𝒮 p).T.G j E))]
omit hA in
private theorem _root_.bounded_height_framework_2.schanuel_constants_2.injective_selection_with_error_bound_probabilistic_independence_bounds_4
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (r : ℕ) (z : Fin (s.sc_J_pow_floor C₀ + 1) → A.M.F)
    (err : divisibility_constraints_full C₀ s.J → (Fin (2 * r) → Fin (s.sc_J_pow_floor C₀ + 1)) → ℝ), (r : ℝ) * s.coefficient_true_branch 16 ≤ s.lam ^ 4 →
    (∀ i, step_function_periodic_bounded (z i) (s.coefficient_true_branch 16) (r * s.coefficient_true_branch 16)) → (∀ p σ, 0 ≤ err p σ) →
    (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.coefficient_true_branch 16 : ℝ) ^ 2) → ∃ σ, Function.Injective (fin_succ_cast_to_field ℚ ∘ σ) ∧
      hermitian_norm (scaled_frame_vector_probabilistic_independence_bounds_2 A.mass (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r z σ 0) ^ 2 -
        (𝔼 i, inner_product_def (z i) (scaled_frame_vector_probabilistic_independence_bounds_2 A.mass (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r z σ (fin_succ_cast_to_field ℚ i))) ≤ 1 ∧
      almost_every_def (s.sc_inv_lam_pow_c 1) fun p => err p σ ≤ 1 ∧ Function.Injective (fin_succ_cast_to_field (algebraic_closure_zmod p.1) ∘ σ) ∧
        ∀ v, fin_succ_cast_to_field (algebraic_closure_zmod p.1) (σ v) ≠ 0 := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.asymptotic_event_properties h₀,
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_lam 11 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.eventually_positive h₀,
    bounded_height_framework_2.schanuel_constants_2.seqs_positive_antitone] with s sizes hl hP anti r z err hr hz e₀ e₁
  obtain ⟨count, -, many, prime⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have pos : 0 < s.coefficient_true_branch 16 := by rw [← NNReal.coe_pos, eta_lam_product_formula l₀.le]; exact anti.2.2.1 16
  have inj : Function.Injective (fin_succ_cast_to_field ℚ : Fin (s.sc_J_pow_floor C₀ + 1) → ℚ) := fun i i' e =>
    Fin.ext (Nat.succ_injective (Nat.cast_injective e))
  have digit_weight : 5 * r * (s.coefficient_true_branch 16 : ℝ) ^ 2 ≤ 5 * s.sc_inv_lam_pow_c 12 :=
    calc 5 * r * (s.coefficient_true_branch 16 : ℝ) ^ 2 = 5 * (s.coefficient_true_branch 16 * (r * s.coefficient_true_branch 16)) := by ring
      _ ≤ 5 * (s.coefficient_true_branch 16 * s.lam ^ 4) := by gcongr
      _ = 5 * s.sc_inv_lam_pow_c 12 := by rw [eta_lam_product_formula l₀.le, sc_coefficient_shift l₀ 12 4]
  have depends_on_union_smul := (expected_error_bound_probabilistic_independence_bounds_2 A.mass pos (injective_map_is_quasirandom inj) (by
    rw [Fintype.card_fin, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast many) hz).trans digit_weight
  have low : ∀ σ, -s.lam ^ 8 ≤ hermitian_norm (scaled_frame_vector_probabilistic_independence_bounds_2 A.mass (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r z σ 0) ^ 2 -
      (𝔼 i, inner_product_def (z i) (scaled_frame_vector_probabilistic_independence_bounds_2 A.mass (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r z σ (fin_succ_cast_to_field ℚ i))) +
      scaled_frame_scalar A.mass (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r z σ := fun σ => by
    have : (𝔼 i, inner_product_def (z i) (scaled_frame_vector_probabilistic_independence_bounds_2 A.mass (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r z σ (fin_succ_cast_to_field ℚ i))) ≤ s.lam ^ 4 * s.lam ^ 4 :=
      Finset.expect_le Finset.univ_nonempty fun i _ => ((le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_2 _ _)).trans
        (mul_le_mul (((hz i).2.bounded_z_le_R A.mass).1.trans hr) (((approximation_in_ball A.mass σ _).bounded_z_le_R A.mass).1.trans hr)
          (sup_det_nonneg _) (by positivity))
    linarith [error_term_nonneg_probabilistic_independence_bounds_2 A.mass (ν := fin_succ_cast_to_field ℚ) (ϑ := s.coefficient_true_branch 16) (z := z) σ,
      sq_nonneg (hermitian_norm (scaled_frame_vector_probabilistic_independence_bounds_2 A.mass (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r z σ 0))]
  have mean : ∀ p : divisibility_constraints_full C₀ s.J, (𝔼 σ, (err p σ + 2 * bad_subset_indicator (fin_succ_cast_to_field (algebraic_closure_zmod p.1)) σ)) ≤ 6 * s.sc_inv_lam_pow_c 12 := fun p => by
    have p₀ : (0 : ℝ) < (p.1 : ℕ) := Nat.cast_pos.2 p.1.2.pos
    have h_bad_indicator_le : (𝔼 σ : Fin (2 * r) → Fin (s.sc_J_pow_floor C₀ + 1), bad_subset_indicator (fin_succ_cast_to_field (algebraic_closure_zmod p.1)) σ) ≤ _ :=
      expected_bad_subset_bound (linear_sequence_is_quasirandom (K := algebraic_closure_zmod p.1) p.1 p.1.2.pos (by have := (prime p).2; omega)) (2 * r)
    have nodes : (((2 * r : ℕ) : ℝ) ^ 2 / 2 + (2 * r : ℕ)) * (2 / (p.1 : ℕ)) ≤ s.sc_inv_lam_pow_c 12 / 2 := by
      have h₁ : (r : ℝ) ^ 2 ≤ s.lam ^ 40 := (pow_le_pow_left₀ r.cast_nonneg count 2).trans_eq (by ring)
      have h₂ : (r : ℝ) ≤ s.lam ^ 40 := count.trans (pow_le_pow_right₀ l₁ (by norm_num))
      have h₃ : s.sc_inv_lam_pow_c 12 * s.lam ^ 52 = s.lam ^ 40 := by unfold Sc.sc_inv_lam_pow_c; field_simp
      have h₄ := mul_le_mul_of_nonneg_left (prime p).1 (anti.2.2.1 12).le
      rw [← mul_div_assoc, div_le_iff₀ p₀]
      push_cast
      linarith
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    linarith [(e₁ p).trans digit_weight, h_bad_indicator_le.trans nodes]
  obtain ⟨σ, h₁, h₂⟩ := almost_every_def.simultaneous_bound_selection _ (fun σ p => err p σ + 2 * bad_subset_indicator (fin_succ_cast_to_field (algebraic_closure_zmod p.1)) σ) (τ := s.lam ^ 11) low
    (fun σ p => add_nonneg (e₀ p σ) (mul_nonneg two_pos.le (bad_subset_indicator_nonneg σ))) depends_on_union_smul (anti.2.2.1 1) (by positivity)
    (mul_nonneg (by norm_num) (anti.2.2.1 12).le) (almost_every_def.ramsey_of_always le_rfl mean)
  have t₁ : s.sc_inv_lam_pow_c 12 * s.lam ^ 11 = s.sc_inv_lam_pow_c 1 := sc_coefficient_shift l₀ 1 11
  have t₂ : s.sc_inv_lam_pow_c 1 * s.lam = 1 := by rw [Sc.sc_inv_lam_pow_c, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₃ : s.sc_inv_lam_pow_c 12 ≤ s.sc_inv_lam_pow_c 1 := anti.2.2.2 (by norm_num)
  have t₄ : 11 * s.sc_inv_lam_pow_c 1 ≤ 1 := by nlinarith [anti.2.2.1 1]
  have small : (6 * s.sc_inv_lam_pow_c 12 + (5 * s.sc_inv_lam_pow_c 12 + s.lam ^ 8) / s.lam ^ 11) / s.sc_inv_lam_pow_c 1 ≤ 1 := by
    have h₃ : s.lam ^ 8 * 11 ≤ s.lam ^ 10 := by
      rw [show s.lam ^ 10 = s.lam ^ 8 * s.lam ^ 2 by ring]
      gcongr
      nlinarith
    have h₄ : s.sc_inv_lam_pow_c 1 * s.lam ^ 11 = s.lam ^ 10 := by rw [pow_succ', ← mul_assoc, t₂, one_mul]
    have h₅ : 1 ≤ s.lam ^ 8 := one_le_pow₀ l₁
    rw [div_le_one (anti.2.2.1 1), ← le_sub_iff_add_le', div_le_iff₀ (by positivity), sub_mul, mul_assoc, t₁, h₄]
    linarith
  have good : almost_every_def (s.sc_inv_lam_pow_c 1) fun p => err p σ ≤ 1 ∧ Function.Injective (fin_succ_cast_to_field (algebraic_closure_zmod p.1) ∘ σ) ∧
      ∀ v, fin_succ_cast_to_field (algebraic_closure_zmod p.1) (σ v) ≠ 0 := h₂.mono (add_zero _).le fun p hp =>
    ⟨by linarith [bad_subset_indicator_nonneg (ν := fin_succ_cast_to_field (algebraic_closure_zmod p.1)) σ], good_subset_from_indicator_lt_one (by linarith [e₀ p σ])⟩
  obtain ⟨p, -, hp, -⟩ := good.almost_every_nonempty (by linarith) hP
  refine ⟨σ, inj.comp hp.of_comp, ?_, good⟩
  linarith [error_term_nonneg_probabilistic_independence_bounds_2 A.mass (ν := fin_succ_cast_to_field ℚ) (ϑ := s.coefficient_true_branch 16) (z := z) σ]
omit hA in
private theorem _root_.bounded_height_framework_2.schanuel_constants_2.approximation_existence_with_error (a' : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] (h_growth_bound_2 : 2 * a' + 3 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.al) : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s) (j : ℕ), j < n →
    ∀ (B : box_of_consecutive_weights s n C₀ j) (G y z₀ : A.M.F) (R D D' D'' ε ς : ℝ) (r : ℕ), bounded_height_framework_2.schanuel_constants_2.rat_lift_offset_structure d 𝒮 B G ς D' → bounded_height_framework_2.schanuel_constants_2.galois_descent_data_galois_descent_heights d 𝒮 B y R D ε →
    bounded_height_framework_2.schanuel_constants_2.rational_approximation_data d C₀ s y G R D'' r z₀ → ε ≤ 1 / 2 → hermitian_norm y ≤ 2 * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * s.lam → (r : ℝ) * s.coefficient_true_branch 16 ≤ s.lam ^ 4 →
    ∃ (u : ∀ p, (𝒮 p).W.M.F) (err : divisibility_constraints_full C₀ s.J → (Fin (2 * r) → Fin (s.sc_J_pow_floor C₀ + 1)) → ℝ), (∀ p σ, 0 ≤ err p σ) ∧
      (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.coefficient_true_branch 16 : ℝ) ^ 2) ∧ almost_every_def (ε + ς + s.sc_inv_lam_pow_c 16) fun p =>
        step_function_bounded_support_probabilistic_independence_bounds (u p) (R + 2 * s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) ∧
        approx_condition_A (𝒮 p).T j (ε * s.lam + (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a' * s.lam) (transport_point_along_coloring B.X (proj_onto_config_range B.X (u p))) ∧
        ∀ σ, Function.Injective (fin_succ_cast_to_field (algebraic_closure_zmod p.1) ∘ σ) →
          dist (scaled_frame_vector_probabilistic_independence_bounds_2 (A.res p.1).mass (fin_succ_cast_to_field _) (s.coefficient_true_branch 16) r (fun i => B.g (i + 1) • A.fiber_map_x p.1 z₀) σ 0)
            ((𝒮 p).map_2 (u p)) ≤ √(err p σ) + (ε * s.lam + epsilon_bound_v2 (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam * ς + 3 * s.sc_inv_lam_pow_c 16) + 1 := by
  classical
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventually_box_approximation n h₀ a' (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_t 3 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_lam 0 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))] with s loc ht hl 𝒮 j hj B G y z₀ R D D' D'' ε ς r
    hG hy hz hε hn hr
  clear h_growth_bound_2
  obtain ⟨option_condition, card, good⟩ := (hy.shadow.holds_for_and hG.lift).holds_for_and hz.red
  have one : ∀ p : divisibility_constraints_full C₀ s.J, ∃ (u : (𝒮 p).W.M.F) (err : (Fin (2 * r) → Fin (s.sc_J_pow_floor C₀ + 1)) → ℝ),
      (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (s.coefficient_true_branch 16 : ℝ) ^ 2 ∧ (p.1.1 ∉ option_condition →
        step_function_bounded_support_probabilistic_independence_bounds u (R + 2 * s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) ∧ approx_condition_A (𝒮 p).T j (ε * s.lam + (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a' * s.lam) (transport_point_along_coloring B.X (proj_onto_config_range B.X u)) ∧
        ∀ σ, Function.Injective (fin_succ_cast_to_field (algebraic_closure_zmod p.1) ∘ σ) →
          dist (scaled_frame_vector_probabilistic_independence_bounds_2 (A.res p.1).mass (fin_succ_cast_to_field _) (s.coefficient_true_branch 16) r (fun i => B.g (i + 1) • A.fiber_map_x p.1 z₀) σ 0)
            ((𝒮 p).map_2 u) ≤ √(err σ) + (ε * s.lam + epsilon_bound_v2 (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam * ς + 3 * s.sc_inv_lam_pow_c 16) + 1) := fun p => by
    by_cases hp : p.1.1 ∈ option_condition
    · exact ⟨0, 0, fun _ => le_rfl, by simpa using by positivity, fun h => absurd hp h⟩
    obtain ⟨⟨⟨yo, sh, range, of_target⟩, lift⟩, red⟩ := good p hp
    have size : hermitian_norm (yo B.X) ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 2 * s.lam := by
      have h₁ := norm_triangle_inequality_metric_norm_inequalities ((𝒮 p).map_2 (yo B.X)) (A.fiber_map_x p.1 y)
      rw [((𝒮 p).map_preserves_invariants _).2, (map_preserves_lattice_configuration_box_element_3 p.1 y).2, dist_comm] at h₁
      have h₂ : (2 * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) + ε) * s.lam ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 2 * s.lam := by gcongr; nlinarith
      linarith
    obtain ⟨u, err, e₀, e₁, e₂⟩ := loc p (A.res p.1) (𝒮 p) j hj B yo _ R
      (ε * s.lam + epsilon_bound_v2 (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam * ς + 3 * s.sc_inv_lam_pow_c 16) r (A.fiber_map_x p.1 z₀) sh range size hz.low hr
      ((projection_preserves_range_and_boundedness p.1).2 hz.digit_weight) fun E hE => by
        have box := shift_isometry (A.fiber_map_x p.1 y) (epsilon_bound_v2 (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam • A.fiber_map_x p.1 G) ((𝒮 p).map_2 (yo B.X))
          (epsilon_bound_v2 (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam • (𝒮 p).map_2 ((𝒮 p).T.G j E))
        rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure] at box
        rw [(𝒮 p).map_preserves_addition_core_morphism_isometry_2, (𝒮 p).map_preserves_nnneg_smul]
        refine (dist_triangle _ _ _).trans ((add_le_add red box).trans ?_)
        linarith [mul_le_mul_of_nonneg_left (lift E hE) (epsilon_bound_v2 (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam).coe_nonneg]
    exact ⟨u, err, e₀, e₁, fun _ => e₂⟩
  choose u err e₀ e₁ e₂ using one
  exact ⟨u, err, e₀, e₁, option_condition, card, e₂⟩
private theorem _root_.bounded_height_framework_2.schanuel_constants_2.mass_decrease_inequality (a c : ℕ) (ha : 1 ≤ a)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_growth_bound_2 : a + 1 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.al) (h_shift_bound : c + 1 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.be) : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s) (j : ℕ), j < n →
    ∀ (B : box_of_consecutive_weights s n C₀ j) (G y z₀ u y' : A.M.F) (R D D' ε Ψ : ℝ) (r : ℕ), bounded_height_framework_2.schanuel_constants_2.rat_lift_offset_structure d 𝒮 B G ((bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a) (s.lam ^ c) →
    bounded_height_framework_2.schanuel_constants_2.galois_descent_data_galois_descent_heights d 𝒮 B y R D ε → bounded_height_framework_2.schanuel_constants_2.rational_approximation_data d C₀ s y G R D' r z₀ → hermitian_norm y ≤ 2 * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * s.lam → hermitian_norm u ≤ s.lam ^ 4 →
    u.step_mean = z₀.step_mean → inner_product_def z₀ (proj_onto_config_range B.Y G) ≤ inner_product_def u (proj_onto_config_range B.Y G) → dist y' (proj_onto_config_range B.X u.shift_by_neg_mean) ≤ s.sc_inv_lam_pow_c 16 →
    Ψ ≤ hermitian_norm z₀ ^ 2 - hermitian_norm u ^ 2 + 2 → hermitian_norm y' ^ 2 ≤ hermitian_norm y ^ 2 - Ψ + 40 * (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a * s.lam ^ 2 := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.approximation_bound_eventually (n := n) hA h₀ a c ha (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_t 3 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.lam_dominates_poly_in_t 140 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_lam 10 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.seq1_times_lam_ge_one a (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.seqs_positive_antitone]
    with s gaussian_weighted_cutoff ht hl hl' one anti 𝒮 j hj B G y z₀ u y' R D D' ε Ψ r hG hy hz hn hu mean pos of_target hΨ
  clear h_growth_bound_2 h_shift_bound
  have l₀ : 0 < s.lam := by linarith
  have ϱ := bounded_height_framework_2.schanuel_constants_2.sc_bound l₀.le (by linarith)
  have t₁ : s.sc_inv_lam_pow_c 1 * s.lam = 1 := by rw [Sc.sc_inv_lam_pow_c, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₂ : s.sc_inv_lam_pow_c 2 * s.lam = s.sc_inv_lam_pow_c 1 := by simpa using sc_coefficient_shift l₀ 1 1
  have t₃ : s.sc_inv_lam_pow_c 3 * s.lam = s.sc_inv_lam_pow_c 2 := by simpa using sc_coefficient_shift l₀ 2 1
  have t₄ : s.sc_inv_lam_pow_c 16 ≤ s.sc_inv_lam_pow_c 3 := anti.2.2.2 (by norm_num)
  have t₅ : s.sc_inv_lam_pow_c 16 * s.lam ^ 4 ≤ s.sc_inv_lam_pow_c 1 := (sc_coefficient_shift l₀ 12 4).trans_le (anti.2.2.2 (by norm_num))
  have p₁ := anti.2.2.1 1
  have p₃ := anti.2.2.1 3
  have h_anti_apply := anti.2.2.1 16
  have sc_inv_lam_le : 10 * s.sc_inv_lam_pow_c 1 ≤ 1 := by nlinarith
  have digit_weight : 3 * s.sc_inv_lam_pow_c 16 ≤ s.sc_inv_lam_pow_c 2 := by nlinarith
  have norm_squared_bound : hermitian_norm G ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) + 1 := (hG.rat.range.bounded_z_le_R A.mass).1
  have total : hermitian_norm y + epsilon_bound_v2 (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam * hermitian_norm G + 1 ≤ 7 * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * s.lam := by
    have := mul_le_mul ϱ norm_squared_bound (sup_det_nonneg G) (by positivity)
    nlinarith
  have energy_functional := weighted_log_potential B (s.sc_lower_bound_sc_parameter_definitions ..) (s.sc_lower_bound_sc_parameter_definitions ..) hy.rat.mean hG.rat.mean hy.h_proj_dist_bound (gaussian_weighted_cutoff 𝒮 j hj B G hG)
    hG.off (hz.of_target.trans digit_weight) pos (by rw [mean]; linarith [hz.mean]) (anti.2.2.2 (Nat.zero_le 2)) total
  have e₁ : 20 * s.sc_inv_lam_pow_c 2 * (7 * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * s.lam) ≤ 1 :=
    calc 20 * s.sc_inv_lam_pow_c 2 * (7 * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * s.lam) = s.sc_inv_lam_pow_c 2 * s.lam * (140 * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 1) := by ring
      _ ≤ s.sc_inv_lam_pow_c 1 * s.lam := by rw [t₂]; gcongr
      _ = 1 := t₁
  have e₂ : (epsilon_bound_v2 (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam : ℝ) ^ 2 * (3 * (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a) ^ 2 ≤ 36 * (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a * s.lam ^ 2 :=
    have := anti.1 a
    calc _ = (epsilon_bound_v2 (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam : ℝ) ^ 2 * (9 * (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a * (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a) := by ring
      _ ≤ (2 * s.lam) ^ 2 * (9 * (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a * 1) := by gcongr; exact anti.2.1 (Nat.zero_le a)
      _ = 36 * (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a * s.lam ^ 2 := by ring
  have e₃ : 1 ≤ (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a * s.lam ^ 2 := by nlinarith
  have close : hermitian_norm y' ≤ hermitian_norm (proj_onto_config_range B.X u) + 3 * s.sc_inv_lam_pow_c 16 := by
    have h₁ := (map_lipschitz B.X u.shift_by_neg_mean u).trans_eq (dist_self_eq_abs u)
    rw [mean] at h₁
    linarith [norm_triangle_inequality_metric_norm_inequalities y' (proj_onto_config_range B.X u.shift_by_neg_mean), norm_triangle_inequality_metric_norm_inequalities (proj_onto_config_range B.X u.shift_by_neg_mean) (proj_onto_config_range B.X u), hz.mean]
  have short : hermitian_norm (proj_onto_config_range B.X u) ≤ s.lam ^ 4 := (projection_norm_leq (config_range_nonempty_closed B.X).1 (config_range_nonempty_closed B.X).2 u).trans hu
  have e₄ := pow_le_pow_left₀ (sup_det_nonneg _) close 2
  have e₅ := mul_le_mul_of_nonneg_left short h_anti_apply.le
  have e₆ : s.sc_inv_lam_pow_c 16 * s.sc_inv_lam_pow_c 16 ≤ s.sc_inv_lam_pow_c 1 * s.sc_inv_lam_pow_c 1 :=
    mul_self_le_mul_self h_anti_apply.le (anti.2.2.2 (by norm_num))
  have e₇ : s.sc_inv_lam_pow_c 1 * (10 * s.sc_inv_lam_pow_c 1) ≤ s.sc_inv_lam_pow_c 1 * 1 := by gcongr
  linarith
theorem _root_.bounded_height_framework_2.schanuel_constants_2.iterative_step_existence (a' : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_growth_bound_2 : 2 * a' + 3 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.al) : ∃ a : ℕ, a = a' + 1 ∧ (∀ c : ℕ, c + 95 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.be → ∃ C' : ℕ, C' = c + 622 ∧ (∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s) (j : ℕ), j < n →
    ∀ (B : box_of_consecutive_weights s n C₀ j) (G y : A.M.F) (R D ε : ℝ), bounded_height_framework_2.schanuel_constants_2.rat_lift_offset_structure d 𝒮 B G ((bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a) (s.lam ^ c) → bounded_height_framework_2.schanuel_constants_2.galois_descent_data_galois_descent_heights d 𝒮 B y R D ε →
    R ≤ s.lam ^ 3 → D ≤ s.J → ε ≤ 1 / 2 → hermitian_norm y ≤ 2 * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * s.lam →
    ∃ (y' : A.M.F) (Ψ : ℝ), 0 ≤ Ψ ∧ bounded_height_framework_2.schanuel_constants_2.galois_descent_data_galois_descent_heights d 𝒮 B y' (R + 4 * s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) (D + s.lam ^ C') (ε + (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a') ∧
      hermitian_norm y' ^ 2 ≤ hermitian_norm y ^ 2 - Ψ + (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a' * s.lam ^ 2 ∧ bounded_height_framework_2.schanuel_constants_2.row_op_closed_property B y G ((bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a') (3 * √Ψ + 1))) := by
  refine ⟨a' + 1, by omega, fun c h_shift_bound => ?_⟩
  obtain ⟨C₁, normalized_approx, label⟩ := bounded_height_framework_2.schanuel_constants_2.rat_approx_existence hA h₀ c (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  obtain ⟨C₂, h_m, proj⟩ := bounded_height_framework_2.schanuel_constants_2.existence_approximate_solution (n := n) hA h₀ 16 (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 43, by omega, ?_⟩
  filter_upwards [label,
    proj,
    bounded_height_framework_2.schanuel_constants_2.approximation_existence_with_error (d := d) (n := n) h₀ a' (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.injective_selection_with_error_bound_probabilistic_independence_bounds_4 (A := A) h₀,
    bounded_height_framework_2.schanuel_constants_2.massed_sum_reduction hA h₀,
    bounded_height_framework_2.schanuel_constants_2.mass_decrease_inequality (n := n) hA h₀ (a' + 1) c (by omega) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.asymptotic_event_properties h₀,
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_t 2 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.lam_dominates_poly_in_t 4 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_lam 10 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.J_dominates_poly_in_lam 3 (C₁ + 42) (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_J 2 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.seqs_positive_antitone,
    bounded_height_framework_2.schanuel_constants_2.t_power_times_seq_decay 40 0 a' (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.seq1_times_lam_ge_one (a' + 1) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_lam_one_le 4 (a' + 1) (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))]
    with s label proj h_shadow_bound nodes fiber_cardinality_bound_weierstrass_curve_lattice_embedding drop sizes ht hl hl' left_kernel_of_one_minus_eps hJ' anti scaled_lambda one sc_inv_lam_pow_c
      𝒮 j hj B G y R D ε hG hy hR hD hε hn
  clear h_growth_bound_2 h_shift_bound normalized_approx h_m
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have power_sum_product_bound : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have pos : 0 < s.coefficient_true_branch 16 := by rw [← NNReal.coe_pos, eta_lam_product_formula l₀.le]; exact anti.2.2.1 16
  have sc_inv_lam_le : ∀ k, 1 ≤ k → s.sc_inv_lam_pow_c k ≤ 1 / 10 := fun k hk =>
    (anti.2.2.2 hk).trans (by rw [Sc.sc_inv_lam_pow_c, pow_one, one_div]; gcongr)
  have norm_num_16 := sc_inv_lam_le 16 (by norm_num)
  have lt : 20 ≤ s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := by nlinarith
  simp only [pow_zero, mul_one, add_zero, pow_one] at scaled_lambda hl
  have h_anti_bound := anti.1 (a' + 1)
  obtain ⟨r, z₀, hz⟩ := label y G R D hy.rat hG.rat hR hD
  have hr : (r : ℝ) * s.coefficient_true_branch 16 + 1 ≤ s.lam ^ 4 := by
    have h₁ : s.lam * (4 * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) ≤ s.lam ^ 2 := by rw [sq]; gcongr
    have h₂ : s.lam ^ 3 * 10 ≤ s.lam ^ 4 := by rw [pow_succ _ 3]; gcongr
    linarith [hz.high, power_sum_product_bound (show 2 ≤ 3 by norm_num), pow_nonneg l₀.le 3]
  have hr' : (r : ℝ) * s.coefficient_true_branch 16 ≤ s.lam ^ 4 := by linarith
  obtain ⟨uo, err, e₀, e₁, shadow⟩ := h_shadow_bound 𝒮 j hj B G y z₀ R D _ _ ε _ r hG hy hz hε hn hr'
  obtain ⟨σ, inj, Q₁, good⟩ := nodes r (fun i => B.g (i + 1) • z₀) err hr'
    (fun i => (group_action_preserves_conditions _).2 hz.digit_weight) e₀ e₁
  have c₁ := power_sum_product_bound (show C₁ ≤ C₁ + 42 by omega)
  have c₂ := power_sum_product_bound (show 42 ≤ C₁ + 42 by omega)
  have J₂ : s.J * 2 ≤ s.J ^ 2 := by rw [sq]; gcongr
  obtain ⟨fin, height, red⟩ := fiber_cardinality_bound_weierstrass_curve_lattice_embedding r z₀ (fun i => B.g (i + 1)) σ hz.fin hz.digit_weight hr'
    (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)]) inj
  have psi := truncated_statement_field_lemma (W := A.toadmissible_structure_entropy_decomposition_determinant) (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r (fun i => B.g (i + 1)) z₀ σ
  set ξ := scaled_frame_vector_probabilistic_independence_bounds_2 A.mass (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r (fun i => B.g (i + 1) • z₀) σ
  have mean : (ξ 0).step_mean = z₀.step_mean := valuation_equality_probabilistic_independence_bounds A.mass pos inj z₀ hz.digit_weight (fun i a => A.log_bound_invariant _ _ _) 0
  have small : |(ξ 0).step_mean| ≤ 2 * s.sc_inv_lam_pow_c 16 := mean ▸ hz.mean
  have range : step_function_bounded_support_probabilistic_independence_bounds (ξ 0) (r * s.coefficient_true_branch 16) := approximation_in_ball A.mass σ 0
  obtain ⟨y', rat, of_target, lift⟩ := proj 𝒮 B.X (ξ 0).shift_by_neg_mean _ _ uo ⟨_, depends_on_singleton_modular_update_probability_2 _ _⟩ (IsRat.shift_by_neg_mean hA fin range)
    (by linarith [power_sum_product_bound (show 4 ≤ 16 by norm_num)]) (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)])
  refine ⟨y', 𝔼 i : Fin (s.sc_J_pow_floor C₀ + 1), dist (B.g (i + 1) • z₀) (ξ (fin_succ_cast_to_field ℚ i)) ^ 2,
    Finset.expect_nonneg fun _ _ => sq_nonneg _, ⟨rat.mono (by linarith [hz.high]) ?_, ?_, ?_⟩, ?_, ?_⟩
  · have h₁ : s.lam ^ (C₁ + C₂ + 42) * 10 ≤ s.lam ^ (C₁ + C₂ + 43) := by rw [pow_succ _ (C₁ + C₂ + 42)]; gcongr
    linarith [hz.ht, power_sum_product_bound (show C₁ + 42 ≤ C₁ + C₂ + 42 by omega), power_sum_product_bound (show C₂ ≤ C₁ + C₂ + 42 by omega),
      pow_nonneg l₀.le C₂]
  · exact (katet_metric_space.proj_le_any_point_in_set ((config_range_nonempty_closed B.X).1.cone_is_star_convex (config_range_nonempty_closed B.X).2) y' (projection_is_fixed_point B.X _)).trans
      (of_target.trans (anti.2.2.2 (by norm_num)))
  ·
    have bool_generator : proper_analytic_action_data B.X := (indep_pair_iff_probabilistic_independence_bounds_2.1 (B.bool_generator (s.sc_lower_bound_sc_parameter_definitions ..) (s.sc_lower_bound_sc_parameter_definitions ..))).1
    refine (((shadow.holds_for_and good).holds_for_and red).holds_for_and lift).mono ?_ fun p ⟨⟨⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩, h₇⟩, h₈⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num)]
    have read := (equiv_and_proj_fixed_point bool_generator (projection_is_fixed_point B.X (uo p))).2
    refine ⟨_, h₂.mono (add_mul _ _ _).ge, ?_, ?_⟩ <;> rw [read]
    · exact (h₁.proj_onto_config_range B.X).mono (by linarith)
    have d₁ := (map_is_lipschitz_one_lattice_configuration_box_element p.1 (ξ 0).shift_by_neg_mean (ξ 0)).trans_eq (dist_self_eq_abs _)
    have d₂ := h₇ h₅ 0 fun v => Nat.cast_zero.trans_ne (h₆ v).symm
    have d₃ := h₃ σ h₅
    have h_dvd_trans : √(err p σ) ≤ 1 := Real.sqrt_le_one.2 h₄
    have eta_l_sq_nonneg := mul_le_mul_of_nonneg_right (bounded_height_framework_2.schanuel_constants_2.sc_bound l₀.le (by linarith)) h_anti_bound.le
    have scaled_lambda_le := mul_le_mul_of_nonneg_right scaled_lambda l₀.le
    rw [Nat.cast_zero, Nat.cast_zero] at d₂
    have chain := (dist_triangle4 _ _ _ _).trans (add_le_add_three (d₁.trans small) d₂ d₃)
    refine (h₈.trans (add_le_add_left chain _)).trans ?_
    linarith [sc_inv_lam_le 21 (by norm_num)]
  ·
    have product : inner_product_def z₀ (proj_onto_config_range B.Y G) ≤ inner_product_def (ξ 0) (proj_onto_config_range B.Y G) :=
      valuation_lower_bound_probabilistic_independence_bounds A.mass pos inj z₀ _ hz.digit_weight (fun i a => by
        rw [step_commutes_with_smul, ← smul_invariant_pairing (B.g (i + 1)) (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (z₀.step a)), projection_is_fixed_point B.Y G _ (B.seq_j_invariant_toM _)]) 0
    refine (drop 𝒮 j hj B G y z₀ (ξ 0) y' R D _ ε _ r hG hy hz hn ((range.bounded_z_le_R A.mass).1.trans hr') mean product
      of_target (psi.trans_le (by linarith))).trans ?_
    linarith [mul_le_mul_of_nonneg_right scaled_lambda (sq_nonneg s.lam)]
  ·
    obtain ⟨count, -, -, prime⟩ := sizes r hr'
    refine ((good.holds_for_and red).holds_for_and hz.red).mono ?_ fun p ⟨⟨⟨_, h₁, _⟩, h₂⟩, h₃⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num), anti.2.2.1 1]
    have n_lt_T_bound : 8 * (2 * r) ≤ (p.1 : ℕ) := by
      have : ((8 * (2 * r) : ℕ) : ℝ) ≤ (p.1 : ℕ) := by
        push_cast
        linarith [(prime p).1, power_sum_product_bound (show 20 ≤ 52 by norm_num)]
      exact_mod_cast this
    have move := multiplicative_g_dist_bound p.1 n_lt_T_bound (prime p).2 B.g_add z₀ ξ _ _ (h₂ h₁)
    refine (dist_triangle4 _ (B.g p.1 • A.fiber_map_x p.1 z₀) (A.fiber_map_x p.1 z₀) _).trans ?_
    rw [_root_.dist_smul, dist_comm _ (A.fiber_map_x p.1 z₀)]
    linarith [sc_inv_lam_le 21 (by norm_num)]
end entropy_decomposition_determinant.probabilistic_independence_bounds
