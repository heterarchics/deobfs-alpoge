module

public import Proofs.rational_approximation_shadow
public import Proofs.eventually_approximation_bounds
import Proofs.cardinality_expectation_bound
import Proofs.projection_norm_bounds
import Proofs.good_point_mass_approximation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space field_lifting_and_implicit_function

theorem almost_every_def.simultaneous_bound_selection {C₀ : ℕ} {J ε ε' : ℝ} {Θ : Type} [Fintype Θ] [Nonempty Θ] (f₀ : Θ → ℝ) (f : Θ → divisibility_constraints_full C₀ J → ℝ)
    {m B₀ B τ : ℝ} (h₀ : ∀ θ, -m ≤ f₀ θ) (h : ∀ θ p, 0 ≤ f θ p) (hB₀ : (𝔼 θ, f₀ θ) ≤ B₀) (hε : 0 < ε) (hτ : 0 < τ)
    (hB0 : 0 ≤ B) (hB : almost_every_def ε' fun p => (𝔼 θ, f θ p) ≤ B) :
    ∃ θ, f₀ θ ≤ B₀ + τ * B ∧ almost_every_def (ε + ε') fun p => f θ p ≤ (B + (B₀ + m) / τ) / ε := by
  classical
  have := Fintype.ofFinite (divisibility_constraints_full C₀ J)
  set good : Finset (divisibility_constraints_full C₀ J) := Finset.univ.filter fun p => (𝔼 θ, f θ p) ≤ B
  let F : Θ → ℝ := fun θ => 𝔼 p ∈ good, f θ p
  have F₀ : ∀ θ, 0 ≤ F θ := fun θ => Finset.expect_nonneg fun p _ => h θ p
  have mean : (𝔼 θ, F θ) ≤ B := by
    rw [Finset.expect_comm]
    rcases good.eq_empty_or_nonempty with hg | hg
    · simpa [hg] using hB0
    · exact Finset.expect_le hg fun p hp => (Finset.mem_filter.1 hp).2
  have both : (𝔼 θ, (f₀ θ + τ * F θ)) ≤ B₀ + τ * B := by
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    gcongr
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty both
  refine ⟨θ, by linarith [mul_nonneg hτ.le (F₀ θ)], ?_⟩
  have small : F θ ≤ B + (B₀ + m) / τ := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hτ]
    linarith [h₀ θ]
  have card : ((good.filter fun p => (B + (B₀ + m) / τ) / ε < f θ p).card : ℝ) ≤ ε * good.card := by
    refine ultrafilter_data.card_filter_above_bounded_by_M _ _ (fun p _ => h θ p) (div_nonneg ((F₀ θ).trans small) hε.le) (by positivity) ?_
    rw [← mul_assoc, div_mul_cancel₀ _ hε.ne', ← Finset.card_mul_expect, mul_comm]
    exact mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _)
  have weighted_slice_bound : almost_every_def ε fun p => p ∈ good → f θ p ≤ (B + (B₀ + m) / τ) / ε := by
    refine almost_every_of_finset_complement _ (card.trans ?_) fun p hp hg => not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hg, hlt⟩)
    gcongr
    exact divisibility_constraints_full.plus_two_bounded_by_l good
  exact (weighted_slice_bound.ramsey_and hB).mono le_rfl fun p hp => hp.1 (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp.2⟩)

variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ} (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem approximation_bound_eventually (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ s : Sc in good_filter, ∀ (𝒮 : good_tuple_structure_truncated_gauge_approximation A n C₀ s) (j : ℕ), j < n →
    ∀ (B : box_of_consecutive_weights s n C₀ j) (G : A.M.F), rat_lift_offset_structure d 𝒮 B G (s.scaled_lambda a) (s.lam ^ c) → dist G (proj_onto_config_range B.Y G) ≤ 3 * s.scaled_lambda a := by
  filter_upwards [distance_lower_bound_projection hA h₀ 1, eventually_X_satisfies_property n (le_trans (by norm_num) h₀), parameter_size_constraints_complexity_degree_bounds.hat, eventually_positive h₀, eventually_lam_one_le 1 a,
    seqs_positive_antitone, eventually_c_le_t 4, lam_dominates_poly_in_t 2 1, J_dominates_poly_in_lam 1 c, eventually_c_le_J 1] with s hd implies_sieve_eventually hat hP sc_inv_lam_pow_c scaled_lambda ht hl left_kernel_of_one_minus_eps hJ₁ 𝒮 j hj B G hG
  have size : s.lift_to_extended_index n C₀ ≤ s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j) := (Nat.le_self_pow (by unfold ex; omega) _).trans (Nat.le_add_right _ _)
  have pair_AD_satisfies : uniform_random_variable B.Y := (indep_pair_iff_probabilistic_independence_bounds_2.1 (B.pair_AD_satisfies (s.sc_lower_bound_sc_parameter_definitions ..) (s.sc_lower_bound_sc_parameter_definitions ..))).2.1
  have unitary_approx_setup := implies_sieve_eventually _ B.Y size pair_AD_satisfies
  refine dist_bound_via_group_action B.Y G fun g hg => ?_
  have lift := hG.lift.g (fun p => ((𝒮 p).T.S_G_is j hj.le).eqv) unitary_approx_setup.1 g
  rw [show loc_rename g (zmod_to_int_lift B.Y) = zmod_to_int_lift (loc_rename g B.Y) from rfl, hg] at lift
  have read := hd (g • G) G _ _ (hG.rat.g hA g) hG.rat (by linarith)
    (by linarith [le_self_pow₀ hJ₁ (by norm_num : 3 ≠ 0)])
  have linear_chaining_inequality : s.scaled_lambda a ≤ 1 / 4 := (scaled_lambda.2.1 ha).trans (by rw [Sc.scaled_lambda, pow_one, one_div]; gcongr)
  obtain ⟨p, ⟨h₁, h₂⟩, h₃⟩ := ((lift.ramsey_and hG.lift).ramsey_and read).dual_main_dichotomy (by linarith) hP
  obtain ⟨E, hE⟩ := hat unitary_approx_setup p
  linarith [h₁ E hE, h₂ E hE, dist_triangle_right (A.fiber_map_x p.1 (g • G)) (A.fiber_map_x p.1 G) ((𝒮 p).map_2 ((𝒮 p).T.G j E))]
omit hA h₀ in
set_option linter.unusedVariables false in
theorem quadratic_energy_inequality_probabilistic_independence_bounds_2 {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (hq : 2 ≤ q) (hq' : 2 ≤ q') {y G z₀ u : A.M.F}
    {ϱ : ℝ≥0} {κ ε m : ℝ} (hy : y.step_mean = 0) (hG : G.step_mean = 0) (h_dist : dist y (proj_onto_config_range B.X y) ≤ κ)
    (h_nat_degree_lt : dist G (proj_onto_config_range B.Y G) ≤ ε) (off : ∃ I, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I G ∧ index_shift_fn q B.box_dim ∉ I) (hz : dist z₀ (y ⊞₂ ϱ • G) ≤ κ)
    (pos : inner_product_form z₀ (proj_onto_config_range B.Y G) ≤ inner_product_form u (proj_onto_config_range B.Y G)) (hu : |u.step_mean| ≤ κ) (hκ : κ ≤ 1) (hm : poly_resultant y + ϱ * poly_resultant G + 1 ≤ m) :
    poly_resultant (proj_onto_config_range B.X u) ^ 2 ≤ poly_resultant y ^ 2 - (poly_resultant z₀ ^ 2 - poly_resultant u ^ 2) + ϱ ^ 2 * ε ^ 2 + 20 * κ * m := by
  have indep : Indep B.X B.Y := (indep_pair_iff_probabilistic_independence_bounds_2.1 (B.pair_AD_satisfies hq hq')).2.2
  have infinite_place_coefficient_data : 0 ≤ κ := dist_nonneg.trans hz
  have j_lower_bound : (0 : ℝ) ≤ ϱ := ϱ.2
  obtain ⟨variable_in_iterated_poly_has_degree_one, h_config_range_nonempty⟩ := config_range_nonempty_closed (X := A.M.F) B.X
  obtain ⟨discriminant_coeff, h_discriminant_coeff⟩ := config_range_nonempty_closed (X := A.M.F) B.Y
  have greedy_orthogonal_outside : ∀ x : A.M.F, inner_product_form x (proj_onto_config_range B.X y) = 0 → |inner_product_form x y| ≤ poly_resultant x * κ := fun x hx => by
    simpa [hx] using (bregman_abs_lipschitz x y (proj_onto_config_range B.X y)).trans (mul_le_mul_of_nonneg_left h_dist (norm_nonneg_normed_cone_structure_2 x))
  have h_y_property_2 : |inner_product_form G y| ≤ poly_resultant G * κ := by
    obtain ⟨I, hI, hX⟩ := off
    exact greedy_orthogonal_outside G (inner_prod_disjoint_supports (Finset.disjoint_singleton_right.2 hX) (mean_zero_implies hG) hI
      (cond_exp_is_measurable (depends_on_singleton_modular_update_probability_2 q B.box_dim) y))
  have greedy_orthogonal := greedy_orthogonal_outside _ (inner_prod_independent_families indep.symm (mean_zero_implies (zero_coordinate_preserved B.Y hG)) (projection_is_fixed_point _ _) (projection_is_fixed_point _ _))
  have pythagorean_distance_on_disjoint_supports_module_cover_support_d : poly_resultant (proj_onto_config_range B.Y G) ^ 2 = poly_resultant G ^ 2 - dist G (proj_onto_config_range B.Y G) ^ 2 := pythagorean_projection_identity_projection_norm_quasirandom_bounds discriminant_coeff h_discriminant_coeff G
  have short : poly_resultant (proj_onto_config_range B.Y G) ≤ poly_resultant G := projection_norm_leq discriminant_coeff h_discriminant_coeff G
  have low : ϱ * poly_resultant (proj_onto_config_range B.Y G) ^ 2 - 2 * κ * poly_resultant (proj_onto_config_range B.Y G) ≤ inner_product_form u (proj_onto_config_range B.Y G) := by
    have self : inner_product_form G (proj_onto_config_range B.Y G) = poly_resultant (proj_onto_config_range B.Y G) ^ 2 := (projection_properties_probabilistic_independence_bounds_2 discriminant_coeff h_discriminant_coeff G).2.1
    have box := inner_add_le_right (proj_onto_config_range B.Y G) y (ϱ • G)
    have realized_L_lipschitz := (bregman_one_sided_lipschitz (proj_onto_config_range B.Y G) (y ⊞₂ ϱ • G) z₀).trans
      (mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le hz) (norm_nonneg_normed_cone_structure_2 _))
    rw [bregman_smul_right, dist_symm_normed_cone_structure _ G, self] at box
    rw [dist_symm_normed_cone_structure _ z₀] at realized_L_lipschitz
    linarith [(abs_le.1 greedy_orthogonal).1]
  have conditional_operator : _ ≤ poly_resultant (proj_onto_config_range B.Y u) ^ 2 := projection_lower_bound discriminant_coeff h_discriminant_coeff (projection_is_fixed_point B.Y G) j_lower_bound (by positivity) low
  have split : poly_resultant (proj_onto_config_range B.X u) ^ 2 + poly_resultant (proj_onto_config_range B.Y u) ^ 2 ≤ poly_resultant u ^ 2 + poly_resultant (proj_onto_special_set u) ^ 2 :=
    pair_satisfies special_set_nonempty_closed_probabilistic_independence_bounds_2.1 special_set_nonempty_closed_probabilistic_independence_bounds_2.2 variable_in_iterated_poly_has_degree_one h_config_range_nonempty discriminant_coeff h_discriminant_coeff (fun x hx => by
      rw [show katet_metric_space.proj _ x = proj_onto_special_set x from cond_exp_independent_is_unconditional indep hx]
      exact (projection_properties_probabilistic_independence_bounds_2 special_set_nonempty_closed_probabilistic_independence_bounds_2.1 special_set_nonempty_closed_probabilistic_independence_bounds_2.2 x).1) u
  have inv : poly_resultant (proj_onto_special_set u) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) ((norm_of_map_bounded u).trans hu) 2
  have h_norm_add_sq := norm_add_sq_x y (ϱ • G)
  have norm_subadditive := norm_subadditive_sieve_projection_bounds y (ϱ • G)
  rw [norm_smul_normed_cone_structure] at h_norm_add_sq norm_subadditive
  rw [bregman_smul_right, dist_symm_normed_cone_structure y] at h_norm_add_sq
  have up : poly_resultant z₀ ^ 2 ≤ (poly_resultant (y ⊞₂ ϱ • G) + κ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) ((norm_triangle_inequality_metric_norm_inequalities _ _).trans (add_le_add_right hz _)) 2
  have hε : dist G (proj_onto_config_range B.Y G) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ dist_nonneg h_nat_degree_lt 2
  have y₀ := norm_nonneg_normed_cone_structure_2 y
  have G₀ : 0 ≤ ϱ * poly_resultant G := mul_nonneg j_lower_bound (norm_nonneg_normed_cone_structure_2 G)
  have e₁ : κ * (ϱ * poly_resultant (proj_onto_config_range B.Y G)) ≤ κ * m := by gcongr; nlinarith
  have e₂ : κ * poly_resultant (y ⊞₂ ϱ • G) ≤ κ * m := by gcongr; linarith
  have e₃ : ϱ * inner_product_form G y ≤ κ * m := by
    have := mul_le_mul_of_nonneg_left (abs_le.1 h_y_property_2).2 j_lower_bound
    have : κ * (ϱ * poly_resultant G) ≤ κ * m := by gcongr; linarith
    linarith
  have e₄ : κ * κ ≤ κ * m := by gcongr; linarith
  have e₅ := mul_le_mul_of_nonneg_left hε (sq_nonneg (ϱ : ℝ))
  have e₆ : 0 ≤ κ * m := le_trans (mul_self_nonneg κ) e₄
  rw [pythagorean_distance_on_disjoint_supports_module_cover_support_d] at conditional_operator
  linarith
omit hA in
private theorem injective_selection_with_error_bound_probabilistic_independence_bounds_4 : ∀ᶠ s : Sc in good_filter, ∀ (r : ℕ) (z : Fin (s.sc_J_pow_floor C₀ + 1) → A.M.F)
    (err : divisibility_constraints_full C₀ s.J → (Fin (2 * r) → Fin (s.sc_J_pow_floor C₀ + 1)) → ℝ), (r : ℝ) * s.coefficient_true_branch 16 ≤ s.lam ^ 4 →
    (∀ i, step_function_periodic_bounded (z i) (s.coefficient_true_branch 16) (r * s.coefficient_true_branch 16)) → (∀ p σ, 0 ≤ err p σ) →
    (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.coefficient_true_branch 16 : ℝ) ^ 2) → ∃ σ, Function.Injective (fin_succ_cast_to_field ℚ ∘ σ) ∧
      poly_resultant (scaled_frame_vector_probabilistic_independence_bounds_2 A.mass (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r z σ 0) ^ 2 -
        (𝔼 i, inner_product_form (z i) (scaled_frame_vector_probabilistic_independence_bounds_2 A.mass (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r z σ (fin_succ_cast_to_field ℚ i))) ≤ 1 ∧
      almost_every_def (s.sc_inv_lam_pow_c 1) fun p => err p σ ≤ 1 ∧ Function.Injective (fin_succ_cast_to_field (algebraic_closure_zmod p.1) ∘ σ) ∧
        ∀ v, fin_succ_cast_to_field (algebraic_closure_zmod p.1) (σ v) ≠ 0 := by
  filter_upwards [sc_eventual_bounds h₀, eventually_c_le_lam 11, eventually_positive h₀, seqs_positive_antitone] with s sizes hl hP anti r z err hr hz e₀ e₁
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
  have low : ∀ σ, -s.lam ^ 8 ≤ poly_resultant (scaled_frame_vector_probabilistic_independence_bounds_2 A.mass (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r z σ 0) ^ 2 -
      (𝔼 i, inner_product_form (z i) (scaled_frame_vector_probabilistic_independence_bounds_2 A.mass (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r z σ (fin_succ_cast_to_field ℚ i))) +
      scaled_frame_scalar A.mass (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r z σ := fun σ => by
    have : (𝔼 i, inner_product_form (z i) (scaled_frame_vector_probabilistic_independence_bounds_2 A.mass (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r z σ (fin_succ_cast_to_field ℚ i))) ≤ s.lam ^ 4 * s.lam ^ 4 :=
      Finset.expect_le Finset.univ_nonempty fun i _ => ((le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_2 _ _)).trans
        (mul_le_mul (((hz i).2.bounded_z_le_R A.mass).1.trans hr) (((approximation_in_ball A.mass σ _).bounded_z_le_R A.mass).1.trans hr)
          (norm_nonneg_normed_cone_structure_2 _) (by positivity))
    linarith [error_term_nonneg_probabilistic_independence_bounds_2 A.mass (ν := fin_succ_cast_to_field ℚ) (ϑ := s.coefficient_true_branch 16) (z := z) σ,
      sq_nonneg (poly_resultant (scaled_frame_vector_probabilistic_independence_bounds_2 A.mass (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r z σ 0))]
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
  obtain ⟨p, -, hp, -⟩ := good.dual_main_dichotomy (by linarith) hP
  refine ⟨σ, inj.comp hp.of_comp, ?_, good⟩
  linarith [error_term_nonneg_probabilistic_independence_bounds_2 A.mass (ν := fin_succ_cast_to_field ℚ) (ϑ := s.coefficient_true_branch 16) (z := z) σ]
omit hA in
private theorem approximation_existence_with_error (a' : ℕ) : ∀ᶠ s : Sc in good_filter, ∀ (𝒮 : good_tuple_structure_truncated_gauge_approximation A n C₀ s) (j : ℕ), j < n →
    ∀ (B : box_of_consecutive_weights s n C₀ j) (G y z₀ : A.M.F) (R D D' D'' ε ς : ℝ) (r : ℕ), rat_lift_offset_structure d 𝒮 B G ς D' → galois_descent_data_galois_descent_heights d 𝒮 B y R D ε →
    rational_approximation_data d C₀ s y G R D'' r z₀ → ε ≤ 1 / 2 → poly_resultant y ≤ 2 * s.t * s.lam → (r : ℝ) * s.coefficient_true_branch 16 ≤ s.lam ^ 4 →
    ∃ (u : ∀ p, (𝒮 p).W.M.F) (err : divisibility_constraints_full C₀ s.J → (Fin (2 * r) → Fin (s.sc_J_pow_floor C₀ + 1)) → ℝ), (∀ p σ, 0 ≤ err p σ) ∧
      (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.coefficient_true_branch 16 : ℝ) ^ 2) ∧ almost_every_def (ε + ς + s.sc_inv_lam_pow_c 16) fun p =>
        step_function_bounded_support_probabilistic_independence_bounds (u p) (R + 2 * s.lam * s.t) ∧
        approx_condition_A (𝒮 p).T j (ε * s.lam + s.scaled_lambda a' * s.lam) (transport_point_along_coloring B.X (proj_onto_config_range B.X (u p))) ∧
        ∀ σ, Function.Injective (fin_succ_cast_to_field (algebraic_closure_zmod p.1) ∘ σ) →
          dist (scaled_frame_vector_probabilistic_independence_bounds_2 (A.res p.1).mass (fin_succ_cast_to_field _) (s.coefficient_true_branch 16) r (fun i => B.g (i + 1) • A.fiber_map_x p.1 z₀) σ 0)
            ((𝒮 p).map_2 (u p)) ≤ √(err p σ) + (ε * s.lam + epsilon_bound_v2 s.inv_sq s.lam * ς + 3 * s.sc_inv_lam_pow_c 16) + 1 := by
  classical
  filter_upwards [eventually_box_approximation n h₀ a', eventually_c_le_t 3, eventually_c_le_lam 0] with s loc ht hl 𝒮 j hj B G y z₀ R D D' D'' ε ς r
    hG hy hz hε hn hr
  obtain ⟨option_condition, card, good⟩ := (hy.shadow.ramsey_and hG.lift).ramsey_and hz.red
  have one : ∀ p : divisibility_constraints_full C₀ s.J, ∃ (u : (𝒮 p).W.M.F) (err : (Fin (2 * r) → Fin (s.sc_J_pow_floor C₀ + 1)) → ℝ),
      (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (s.coefficient_true_branch 16 : ℝ) ^ 2 ∧ (p.1.1 ∉ option_condition →
        step_function_bounded_support_probabilistic_independence_bounds u (R + 2 * s.lam * s.t) ∧ approx_condition_A (𝒮 p).T j (ε * s.lam + s.scaled_lambda a' * s.lam) (transport_point_along_coloring B.X (proj_onto_config_range B.X u)) ∧
        ∀ σ, Function.Injective (fin_succ_cast_to_field (algebraic_closure_zmod p.1) ∘ σ) →
          dist (scaled_frame_vector_probabilistic_independence_bounds_2 (A.res p.1).mass (fin_succ_cast_to_field _) (s.coefficient_true_branch 16) r (fun i => B.g (i + 1) • A.fiber_map_x p.1 z₀) σ 0)
            ((𝒮 p).map_2 u) ≤ √(err σ) + (ε * s.lam + epsilon_bound_v2 s.inv_sq s.lam * ς + 3 * s.sc_inv_lam_pow_c 16) + 1) := fun p => by
    by_cases hp : p.1.1 ∈ option_condition
    · exact ⟨0, 0, fun _ => le_rfl, by simpa using by positivity, fun h => absurd hp h⟩
    obtain ⟨⟨⟨yo, sh, range, of_target⟩, lift⟩, red⟩ := good p hp
    have size : poly_resultant (yo B.X) ≤ s.t ^ 2 * s.lam := by
      have h₁ := norm_triangle_inequality_metric_norm_inequalities ((𝒮 p).map_2 (yo B.X)) (A.fiber_map_x p.1 y)
      rw [((𝒮 p).map_preserves_invariants _).2, (map_preserves_lattice_configuration_box_element_3 p.1 y).2, dist_comm] at h₁
      have h₂ : (2 * s.t + ε) * s.lam ≤ s.t ^ 2 * s.lam := by gcongr; nlinarith
      linarith
    obtain ⟨u, err, e₀, e₁, e₂⟩ := loc p (A.res p.1) (𝒮 p) j hj B yo _ R
      (ε * s.lam + epsilon_bound_v2 s.inv_sq s.lam * ς + 3 * s.sc_inv_lam_pow_c 16) r (A.fiber_map_x p.1 z₀) sh range size hz.low hr
      ((projection_preserves_range_and_boundedness p.1).2 hz.digit_weight) fun E hE => by
        have box := shift_isometry (A.fiber_map_x p.1 y) (epsilon_bound_v2 s.inv_sq s.lam • A.fiber_map_x p.1 G) ((𝒮 p).map_2 (yo B.X))
          (epsilon_bound_v2 s.inv_sq s.lam • (𝒮 p).map_2 ((𝒮 p).T.G j E))
        rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure] at box
        rw [(𝒮 p).map_preserves_addition_core_morphism_isometry_2, (𝒮 p).map_preserves_nnneg_smul]
        refine (dist_triangle _ _ _).trans ((add_le_add red box).trans ?_)
        linarith [mul_le_mul_of_nonneg_left (lift E hE) (epsilon_bound_v2 s.inv_sq s.lam).coe_nonneg]
    exact ⟨u, err, e₀, e₁, fun _ => e₂⟩
  choose u err e₀ e₁ e₂ using one
  exact ⟨u, err, e₀, e₁, option_condition, card, e₂⟩
private theorem mass_decrease_inequality (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ s : Sc in good_filter, ∀ (𝒮 : good_tuple_structure_truncated_gauge_approximation A n C₀ s) (j : ℕ), j < n →
    ∀ (B : box_of_consecutive_weights s n C₀ j) (G y z₀ u y' : A.M.F) (R D D' ε Ψ : ℝ) (r : ℕ), rat_lift_offset_structure d 𝒮 B G (s.scaled_lambda a) (s.lam ^ c) →
    galois_descent_data_galois_descent_heights d 𝒮 B y R D ε → rational_approximation_data d C₀ s y G R D' r z₀ → poly_resultant y ≤ 2 * s.t * s.lam → poly_resultant u ≤ s.lam ^ 4 →
    u.step_mean = z₀.step_mean → inner_product_form z₀ (proj_onto_config_range B.Y G) ≤ inner_product_form u (proj_onto_config_range B.Y G) → dist y' (proj_onto_config_range B.X u.shift_by_neg_mean) ≤ s.sc_inv_lam_pow_c 16 →
    Ψ ≤ poly_resultant z₀ ^ 2 - poly_resultant u ^ 2 + 2 → poly_resultant y' ^ 2 ≤ poly_resultant y ^ 2 - Ψ + 40 * s.scaled_lambda a * s.lam ^ 2 := by
  filter_upwards [approximation_bound_eventually hA h₀ a c ha, eventually_c_le_t 3, lam_dominates_poly_in_t 140 1, eventually_c_le_lam 10, seq1_times_lam_ge_one a, seqs_positive_antitone]
    with s eventually_exists_box_and_function ht hl hl' one anti 𝒮 j hj B G y z₀ u y' R D D' ε Ψ r hG hy hz hn hu mean pos of_target hΨ
  have l₀ : 0 < s.lam := by linarith
  have ϱ := sc_bound l₀.le (by linarith)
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
  have norm_squared_bound : poly_resultant G ≤ s.t + 1 := (hG.rat.range.bounded_z_le_R A.mass).1
  have total : poly_resultant y + epsilon_bound_v2 s.inv_sq s.lam * poly_resultant G + 1 ≤ 7 * s.t * s.lam := by
    have := mul_le_mul ϱ norm_squared_bound (norm_nonneg_normed_cone_structure_2 G) (by positivity)
    nlinarith
  have energy_functional := quadratic_energy_inequality_probabilistic_independence_bounds_2 B (s.sc_lower_bound_sc_parameter_definitions ..) (s.sc_lower_bound_sc_parameter_definitions ..) hy.rat.mean hG.rat.mean hy.h_proj_dist_bound (eventually_exists_box_and_function 𝒮 j hj B G hG)
    hG.off (hz.of_target.trans digit_weight) pos (by rw [mean]; linarith [hz.mean]) (anti.2.2.2 (Nat.zero_le 2)) total
  have e₁ : 20 * s.sc_inv_lam_pow_c 2 * (7 * s.t * s.lam) ≤ 1 :=
    calc 20 * s.sc_inv_lam_pow_c 2 * (7 * s.t * s.lam) = s.sc_inv_lam_pow_c 2 * s.lam * (140 * s.t ^ 1) := by ring
      _ ≤ s.sc_inv_lam_pow_c 1 * s.lam := by rw [t₂]; gcongr
      _ = 1 := t₁
  have e₂ : (epsilon_bound_v2 s.inv_sq s.lam : ℝ) ^ 2 * (3 * s.scaled_lambda a) ^ 2 ≤ 36 * s.scaled_lambda a * s.lam ^ 2 :=
    have := anti.1 a
    calc _ = (epsilon_bound_v2 s.inv_sq s.lam : ℝ) ^ 2 * (9 * s.scaled_lambda a * s.scaled_lambda a) := by ring
      _ ≤ (2 * s.lam) ^ 2 * (9 * s.scaled_lambda a * 1) := by gcongr; exact anti.2.1          (Nat.zero_le a)
      _ = 36 * s.scaled_lambda a * s.lam ^ 2 := by ring
  have e₃ : 1 ≤ s.scaled_lambda a * s.lam ^ 2 := by nlinarith
  have close : poly_resultant y' ≤ poly_resultant (proj_onto_config_range B.X u) + 3 * s.sc_inv_lam_pow_c 16 := by
    have h₁ := (map_lipschitz B.X u.shift_by_neg_mean u).trans_eq (dist_self_eq_abs u)
    rw [mean] at h₁
    linarith [norm_triangle_inequality_metric_norm_inequalities y' (proj_onto_config_range B.X u.shift_by_neg_mean), norm_triangle_inequality_metric_norm_inequalities (proj_onto_config_range B.X u.shift_by_neg_mean) (proj_onto_config_range B.X u), hz.mean]
  have short : poly_resultant (proj_onto_config_range B.X u) ≤ s.lam ^ 4 := (projection_norm_leq (config_range_nonempty_closed B.X).1 (config_range_nonempty_closed B.X).2 u).trans hu
  have e₄ := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) close 2
  have e₅ := mul_le_mul_of_nonneg_left short h_anti_apply.le
  have e₆ : s.sc_inv_lam_pow_c 16 * s.sc_inv_lam_pow_c 16 ≤ s.sc_inv_lam_pow_c 1 * s.sc_inv_lam_pow_c 1 :=
    mul_self_le_mul_self h_anti_apply.le (anti.2.2.2 (by norm_num))
  have e₇ : s.sc_inv_lam_pow_c 1 * (10 * s.sc_inv_lam_pow_c 1) ≤ s.sc_inv_lam_pow_c 1 * 1 := by gcongr
  linarith
theorem iterative_step_existence (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in good_filter, ∀ (𝒮 : good_tuple_structure_truncated_gauge_approximation A n C₀ s) (j : ℕ), j < n →
    ∀ (B : box_of_consecutive_weights s n C₀ j) (G y : A.M.F) (R D ε : ℝ), rat_lift_offset_structure d 𝒮 B G (s.scaled_lambda a) (s.lam ^ c) → galois_descent_data_galois_descent_heights d 𝒮 B y R D ε →
    R ≤ s.lam ^ 3 → D ≤ s.J → ε ≤ 1 / 2 → poly_resultant y ≤ 2 * s.t * s.lam →
    ∃ (y' : A.M.F) (Ψ : ℝ), 0 ≤ Ψ ∧ galois_descent_data_galois_descent_heights d 𝒮 B y' (R + 4 * s.lam * s.t) (D + s.lam ^ C') (ε + s.scaled_lambda a') ∧
      poly_resultant y' ^ 2 ≤ poly_resultant y ^ 2 - Ψ + s.scaled_lambda a' * s.lam ^ 2 ∧ row_op_closed_property B y G (s.scaled_lambda a') (3 * √Ψ + 1) := by
  refine ⟨a' + 1, fun c => ?_⟩
  obtain ⟨C₁, label⟩ := exists_large_exponent_bound hA h₀ c
  obtain ⟨C₂, proj⟩ := existence_approximate_solution (n := n) hA h₀ 16
  refine ⟨C₁ + C₂ + 43, ?_⟩
  filter_upwards [label, proj, approximation_existence_with_error (d := d) (n := n) h₀ a', injective_selection_with_error_bound_probabilistic_independence_bounds_4 (A := A) h₀, massed_sum_reduction hA h₀,
    mass_decrease_inequality (n := n) hA h₀ (a' + 1) c (by omega), sc_eventual_bounds h₀, eventually_c_le_t 2, lam_dominates_poly_in_t 4 1, eventually_c_le_lam 10, J_dominates_poly_in_lam 3 (C₁ + 42),
    eventually_c_le_J 2, seqs_positive_antitone, t_power_times_seq_decay 40 0 a', seq1_times_lam_ge_one (a' + 1), eventually_lam_one_le 4 (a' + 1)]
    with s label proj h_shadow_bound nodes fiber_cardinality_bound_weierstrass_curve_lattice_embedding drop sizes ht hl hl' left_kernel_of_one_minus_eps hJ' anti scaled_lambda one sc_inv_lam_pow_c
      𝒮 j hj B G y R D ε hG hy hR hD hε hn
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have power_2 : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have pos : 0 < s.coefficient_true_branch 16 := by rw [← NNReal.coe_pos, eta_lam_product_formula l₀.le]; exact anti.2.2.1 16
  have sc_inv_lam_le : ∀ k, 1 ≤ k → s.sc_inv_lam_pow_c k ≤ 1 / 10 := fun k hk =>
    (anti.2.2.2 hk).trans (by rw [Sc.sc_inv_lam_pow_c, pow_one, one_div]; gcongr)
  have norm_num_16 := sc_inv_lam_le 16 (by norm_num)
  have lt : 20 ≤ s.lam * s.t := by nlinarith
  simp only [pow_zero, mul_one, add_zero, pow_one] at scaled_lambda hl
  have h_anti_bound := anti.1 (a' + 1)
  obtain ⟨r, z₀, hz⟩ := label y G R D hy.rat hG.rat hR hD
  have hr : (r : ℝ) * s.coefficient_true_branch 16 + 1 ≤ s.lam ^ 4 := by
    have h₁ : s.lam * (4 * s.t) ≤ s.lam ^ 2 := by rw [sq]; gcongr
    have h₂ : s.lam ^ 3 * 10 ≤ s.lam ^ 4 := by rw [pow_succ _ 3]; gcongr
    linarith [hz.high, power_2 (show 2 ≤ 3 by norm_num), pow_nonneg l₀.le 3]
  have hr' : (r : ℝ) * s.coefficient_true_branch 16 ≤ s.lam ^ 4 := by linarith
  obtain ⟨uo, err, e₀, e₁, shadow⟩ := h_shadow_bound 𝒮 j hj B G y z₀ R D _ _ ε _ r hG hy hz hε hn hr'
  obtain ⟨σ, inj, Q₁, good⟩ := nodes r (fun i => B.g (i + 1) • z₀) err hr'
    (fun i => (group_action_preserves_conditions _).2 hz.digit_weight) e₀ e₁
  have c₁ := power_2 (show C₁ ≤ C₁ + 42 by omega)
  have c₂ := power_2 (show 42 ≤ C₁ + 42 by omega)
  have J₂ : s.J * 2 ≤ s.J ^ 2 := by rw [sq]; gcongr
  obtain ⟨fin, height, red⟩ := fiber_cardinality_bound_weierstrass_curve_lattice_embedding r z₀ (fun i => B.g (i + 1)) σ hz.fin hz.digit_weight hr'
    (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)]) inj
  have psi := truncated_statement_field_lemma (W := A.toadmissible_structure_entropy_decomposition_determinant) (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r (fun i => B.g (i + 1)) z₀ σ
  set ξ := scaled_frame_vector_probabilistic_independence_bounds_2 A.mass (fin_succ_cast_to_field ℚ) (s.coefficient_true_branch 16) r (fun i => B.g (i + 1) • z₀) σ
  have mean : (ξ 0).step_mean = z₀.step_mean := valuation_equality_probabilistic_independence_bounds A.mass pos inj z₀ hz.digit_weight (fun i a => A.log_bound_invariant _ _ _) 0
  have small : |(ξ 0).step_mean| ≤ 2 * s.sc_inv_lam_pow_c 16 := mean ▸ hz.mean
  have range : step_function_bounded_support_probabilistic_independence_bounds (ξ 0) (r * s.coefficient_true_branch 16) := approximation_in_ball A.mass σ 0
  obtain ⟨y', rat, of_target, lift⟩ := proj 𝒮 B.X (ξ 0).shift_by_neg_mean _ _ uo ⟨_, depends_on_singleton_modular_update_probability_2 _ _⟩ (IsRat.shift_by_neg_mean hA fin range)
    (by linarith [power_2 (show 4 ≤ 16 by norm_num)]) (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)])
  refine ⟨y', 𝔼 i : Fin (s.sc_J_pow_floor C₀ + 1), dist (B.g (i + 1) • z₀) (ξ (fin_succ_cast_to_field ℚ i)) ^ 2,
    Finset.expect_nonneg fun _ _ => sq_nonneg _, ⟨rat.mono (by linarith [hz.high]) ?_, ?_, ?_⟩, ?_, ?_⟩
  · have h₁ : s.lam ^ (C₁ + C₂ + 42) * 10 ≤ s.lam ^ (C₁ + C₂ + 43) := by rw [pow_succ _ (C₁ + C₂ + 42)]; gcongr
    linarith [hz.ht, power_2 (show C₁ + 42 ≤ C₁ + C₂ + 42 by omega), power_2 (show C₂ ≤ C₁ + C₂ + 42 by omega),
      pow_nonneg l₀.le C₂]
  · exact (katet_metric_space.proj_le_any_point_in_set ((config_range_nonempty_closed B.X).1.cone_is_star_convex (config_range_nonempty_closed B.X).2) y' (projection_is_fixed_point B.X _)).trans
      (of_target.trans (anti.2.2.2 (by norm_num)))
  ·
    have pair_AD_satisfies : uniform_random_variable B.X := (indep_pair_iff_probabilistic_independence_bounds_2.1 (B.pair_AD_satisfies (s.sc_lower_bound_sc_parameter_definitions ..) (s.sc_lower_bound_sc_parameter_definitions ..))).1
    refine (((shadow.ramsey_and good).ramsey_and red).ramsey_and lift).mono ?_ fun p ⟨⟨⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩, h₇⟩, h₈⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num)]
    have read := (equiv_and_proj_fixed_point pair_AD_satisfies (projection_is_fixed_point B.X (uo p))).2
    refine ⟨_, h₂.mono (add_mul _ _ _).ge, ?_, ?_⟩ <;> rw [read]
    · exact (h₁.proj_onto_config_range B.X).mono (by linarith)
    have d₁ := (map_is_lipschitz_one_lattice_configuration_box_element p.1 (ξ 0).shift_by_neg_mean (ξ 0)).trans_eq (dist_self_eq_abs _)
    have d₂ := h₇ h₅ 0 fun v => Nat.cast_zero.trans_ne (h₆ v).symm
    have d₃ := h₃ σ h₅
    have h_dvd_trans : √(err p σ) ≤ 1 := Real.sqrt_le_one.2 h₄
    have eta_l_sq_nonneg := mul_le_mul_of_nonneg_right (sc_bound l₀.le (by linarith)) h_anti_bound.le
    have scaled_lambda_le := mul_le_mul_of_nonneg_right scaled_lambda l₀.le
    rw [Nat.cast_zero, Nat.cast_zero] at d₂
    have chain := (dist_triangle4 _ _ _ _).trans (add_le_add_three (d₁.trans small) d₂ d₃)
    refine (h₈.trans (add_le_add_left chain _)).trans ?_
    linarith [sc_inv_lam_le 21 (by norm_num)]
  ·
    have product : inner_product_form z₀ (proj_onto_config_range B.Y G) ≤ inner_product_form (ξ 0) (proj_onto_config_range B.Y G) :=
      valuation_lower_bound_probabilistic_independence_bounds A.mass pos inj z₀ _ hz.digit_weight (fun i a => by
        rw [step_commutes_with_smul, ← smul_invariant_pairing (B.g (i + 1)) (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (z₀.step a)), projection_is_fixed_point B.Y G _ (B.variable_inl_shifted _)]) 0
    refine (drop 𝒮 j hj B G y z₀ (ξ 0) y' R D _ ε _ r hG hy hz hn ((range.bounded_z_le_R A.mass).1.trans hr') mean product
      of_target (psi.trans_le (by linarith))).trans ?_
    linarith [mul_le_mul_of_nonneg_right scaled_lambda (sq_nonneg s.lam)]
  ·
    obtain ⟨count, -, -, prime⟩ := sizes r hr'
    refine ((good.ramsey_and red).ramsey_and hz.red).mono ?_ fun p ⟨⟨⟨_, h₁, _⟩, h₂⟩, h₃⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num), anti.2.2.1 1]
    have lower_bound_on_true_count : 8 * (2 * r) ≤ (p.1 : ℕ) := by
      have : ((8 * (2 * r) : ℕ) : ℝ) ≤ (p.1 : ℕ) := by
        push_cast
        linarith [(prime p).1, power_2 (show 20 ≤ 52 by norm_num)]
      exact_mod_cast this
    have move := multiplicative_g_dist_bound p.1 lower_bound_on_true_count (prime p).2 B.g_add z₀ ξ _ _ (h₂ h₁)
    refine (dist_triangle4 _ (B.g p.1 • A.fiber_map_x p.1 z₀) (A.fiber_map_x p.1 z₀) _).trans ?_
    rw [_root_.dist_smul, dist_comm _ (A.fiber_map_x p.1 z₀)]
    linarith [sc_inv_lam_le 21 (by norm_num)]

end entropy_decomposition_determinant.probabilistic_independence_bounds
