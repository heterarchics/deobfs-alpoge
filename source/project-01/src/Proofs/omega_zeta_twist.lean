module

public import Proofs.twist_valuation_approx
public import Proofs.bernstein_basis_nonneg
public import Proofs.teichmuller_lift_span

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.teichmuller_bernstein_twists
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (alg_closure p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {a b : ℕ} (h : a ≠ b)

abbrev matrix_to_pair_linear_map (a b : ℕ) : filtration_pair Ω := X.power_bound_by_tower (a1_2 a b)
abbrev local_height (a b : ℕ) (s : ZMod (p ^ (m + 1))) : Ω.F := X.ζ (weighted_root_sum 0 a b s)
abbrev digit_as_fin (a b : ℕ) (s : OnePoint (alg_closure p)) : Ω.F := twist_map_composition (X.coordinate_cell a) (local_height X a b 1) s
abbrev subfield_bounded_by_D_w (a b : ℕ) (s : OnePoint (alg_closure p)) : Ω.F := one_point_to_matrix_teichmuller_bernstein_twists (X.ζ (card_product_bound_T (single_finsupp_probabilistic_independence_bounds a))) (local_height X a b 1) (X.ζ (card_product_bound_T (single_finsupp_probabilistic_independence_bounds b))) s

omit [Fact p.Prime] in
theorem dual_map_satisfies_property (v : localization_at_prime_derivation_existence_localization p m) : fg_or_eventually (card_product_bound_T v) := .inl (Submodule.fg_span_singleton v)
theorem up_vanishes_on_singleton_set (a : ℕ) (c : ℝ) : (X.coordinate_cell a).up.ad_equiv_t_scalar_action {c} = 0 := by
  rw [X.coordinate_cell_up_is_zeta, X.trivial_at_zero (a := a) Finsupp.single_eq_same, X.vanishes_on_reals]

include h
theorem omega_up_equals_zeta_span : (matrix_to_pair_linear_map X a b).up = X.ζ (.span _ {single_finsupp_probabilistic_independence_bounds a, single_finsupp_probabilistic_independence_bounds b}) := by rw [(X.indicator_up_down_via _ (finsupp_pair_indicator_eval h)).1, span_of_indicator_pair h]
theorem omega_element_evaluates_at_zeta_s (s : ZMod (p ^ (m + 1))) : (matrix_to_pair_linear_map X a b).good_matrix_predicate (local_height X a b s) :=
  X.single_index_compatible_with_zeta (.inl (witt_poly_step_fg 0 s)) (ghost_component_bound_of_le ((f_le_span_of_two 0 s).trans (span_of_indicator_pair h).ge))
theorem omega_element_evaluates_at_one_point (s : OnePoint (alg_closure p)) : (matrix_to_pair_linear_map X a b).good_matrix_predicate (digit_as_fin X a b s) :=
  bernstein_basis_nonneg (X.single_index_up_down_compatible _ _).1 (omega_element_evaluates_at_zeta_s X h 1) (X.single_index_up_down_compatible _ _).2 s

theorem shifted_map_adds_upward_component : (X.coordinate_cell a).eval_composed_with_w_nonzero ⊞₂ (matrix_to_pair_linear_map X a b).up = X.ζ (card_product_bound_T (single_finsupp_probabilistic_independence_bounds b)) := by
  rw [X.single_index_downward_eq_zeta, omega_up_equals_zeta_span X h, X.f_is_additive.mod _ _ (.inr (hyp_preserves_fg 1 a)) (.inl (span_two_elements_fg _ _)), hyp_one_sup_span_eq_top, hyp_one_inf_span_eq_line h,
    X.f_is_additive.top, add2_comm, infop_zero_right]

theorem decomposition_teichmuller_bernstein_twists_2 (s : OnePoint (alg_closure p)) : subfield_bounded_by_D_w X a b s = digit_as_fin X a b s ⊞₂ (matrix_to_pair_linear_map X a b).up := by
  rw [subfield_bounded_by_D_w, ← shifted_map_adds_upward_component X h, ← X.coordinate_cell_up_is_zeta]
  exact bernstein_shift_add (X.single_index_up_down_compatible _ _).1 (omega_element_evaluates_at_zeta_s X h 1) (X.single_index_up_down_compatible _ _).2 s

theorem at_one_decomposition : subfield_bounded_by_D_w X a b (1 : alg_closure p) = local_height X a b 1 ⊞₂ (matrix_to_pair_linear_map X a b).up := by
  obtain ⟨g, h₀, h₁⟩ := swap_exists_automorphism (p := p) (m := m) h
  have fib := X.f_is_additive.zeta_flatness g 1
  rw [eval_eq_zero h₀ h₁, eval_eq_zero h₀ h₁, h₀, h₁, ZMod.val_one, Nat.cast_one, add2_comm, ← omega_up_equals_zeta_span X h] at fib
  have one : ratio_in_field (K := alg_closure p) p ((1 : ZMod p) : OnePoint (ZMod p)) = (1 : alg_closure p) :=
    congrArg OnePoint.some (map_one (algebraMap (ZMod p) (alg_closure p)))
  rwa [one] at fib

theorem at_one_equals : digit_as_fin X a b (1 : alg_closure p) = local_height X a b 1 :=
  (matrix_to_pair_linear_map X a b).H_dominates_image.map_gl_mul_inv (omega_element_evaluates_at_one_point X h _) (omega_element_evaluates_at_zeta_s X h 1) ((decomposition_teichmuller_bernstein_twists_2 X h _).symm.trans (at_one_decomposition X h))

theorem symmetry_under_complement_teichmuller_bernstein_twists_2 (s : alg_closure p) : X.a (def_g_ab p m a b) • subfield_bounded_by_D_w X a b s = subfield_bounded_by_D_w X a b (1 - s : alg_closure p) := by
  obtain ⟨g, h₀, h₁⟩ := swap_exists_automorphism (p := p) (m := m) h
  have base := congrArg (matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.ef · ((1 - s : alg_closure p) : OnePoint (alg_closure p))) (X.f_is_additive.base g)
  simp only [eval_at_point_probabilistic_independence_bounds, eval_eq_zero h₀ h₁, h₀, h₁] at base
  rw [subfield_bounded_by_D_w, bernstein_smul_equivariance, X.action_on_zeta_equiv _ (dual_map_satisfies_property _), X.action_on_zeta_equiv _ (dual_map_satisfies_property _), X.action_on_zeta_equiv _ (.inl (witt_poly_step_fg 0 1)), equiv_map_commute, equiv_map_commute,
    g_ab_one h, g_ab_maps_a h, g_ab_maps_b h, teichmuller_negation_invariance, ← bernstein_symmetry_complement]
  exact base.symm

theorem symmetry_under_complement_teichmuller_bernstein_twists_3 (s : alg_closure p) : X.a (def_g_ab p m a b) • digit_as_fin X a b s = digit_as_fin X a b (1 - s : alg_closure p) := by
  have fix := X.action_maps_single_index (g_ab (p := p) (m := m) h)
  have up : X.a (def_g_ab p m a b) • (matrix_to_pair_linear_map X a b).up = (matrix_to_pair_linear_map X a b).up := congrArg filtration_pair.up fix
  have eval_composed_with_w_nonzero : X.a (def_g_ab p m a b) • (matrix_to_pair_linear_map X a b).eval_composed_with_w_nonzero = (matrix_to_pair_linear_map X a b).eval_composed_with_w_nonzero := congrArg filtration_pair.eval_composed_with_w_nonzero fix
  have lift_preserves := val_preserving_equiv_subgroup.lift_preserves (X.a (def_g_ab p m a b)) (omega_element_evaluates_at_one_point X h s)
  rw [up, eval_composed_with_w_nonzero] at lift_preserves
  refine (matrix_to_pair_linear_map X a b).H_dominates_image.map_gl_mul_inv lift_preserves (omega_element_evaluates_at_one_point X h _) ?_
  rw [← decomposition_teichmuller_bernstein_twists_2 X h, ← symmetry_under_complement_teichmuller_bernstein_twists_2 X h, decomposition_teichmuller_bernstein_twists_2 X h, val_preserving_equiv_subgroup.smul_sup_2, up]

theorem torsion_inverse_scaling_identity (D : ℕ) (t : (alg_closure p)ˣ) : X.a (def_g_ab p m a b) • units_to_order_iso ((X.coordinate_cell a).tor p D t)⁻¹ • local_height X a b 1 =
    X.a (elementary_row_equiv a (single_finsupp_probabilistic_independence_bounds b)) • units_to_order_iso ((X.coordinate_cell a).tor p D t)⁻¹ • local_height X a b (-1) := by
  have fix : X.busemann_linf_action (modify_at_index b (-1)) (X.coordinate_cell a) = X.coordinate_cell a := X.action_maps_single_index (modify_at_index_weight _ b _)
  rw [def_g_ab, map_mul, mul_smul, ← map_inv, ← mul_smul (X.a (modify_at_index b (-1))), X.tor_action_commute, fix, mul_smul,
    X.action_on_zeta_equiv _ (.inl (witt_poly_step_fg 0 1)), mul_unit_scalar h, one_mul, Units.val_neg, Units.val_one]

theorem pairing_bound_with_torsion (D : ℕ) {σ τ : (alg_closure p)ˣ} (e : (σ : alg_closure p) + τ = 1) :
    witt_congruence_pair (X.a (elementary_row_equiv a (single_finsupp_probabilistic_independence_bounds b)) • units_to_order_iso ((X.coordinate_cell a).tor p D σ)⁻¹ • local_height X a b (-1))
      (units_to_order_iso ((X.coordinate_cell a).tor p D τ)⁻¹ • local_height X a b 1) (6 / (p : ℝ) ^ D) := by
  have pow : 1 - (σ : alg_closure p) ^ p ^ D = (τ : alg_closure p) ^ p ^ D := by
    rw [sub_eq_iff_eq_add', ← add_pow_char_pow, e, one_pow]
  have left := (valuation_approximation_general_torsion (up_vanishes_on_singleton_set X a) (at_one_equals X h) D σ).smul (X.a (def_g_ab p m a b))
  rw [symmetry_under_complement_teichmuller_bernstein_twists_3 X h, torsion_inverse_scaling_identity X h, pow] at left
  have both := left.symm.trans (valuation_approximation_general_torsion (up_vanishes_on_singleton_set X a) (at_one_equals X h) D τ)
  rwa [← add_div, show (3 : ℝ) + 3 = 6 by norm_num] at both

theorem holds_at_one_teichmuller_bernstein_twists_2 (D : ℕ) : (X.coordinate_cell a).proper_valuation_subring p D 1 (local_height X a b 1) :=
  binomial_coefficient_bound_module_map_teichmuller p (local_contribution (up_vanishes_on_singleton_set X a) (at_one_equals X h)) D

end entropy_decomposition_determinant.module_map_teichmuller.teichmuller_bernstein_twists
