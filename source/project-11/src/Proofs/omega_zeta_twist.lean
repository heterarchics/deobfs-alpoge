module

public import Proofs.twist_valuation_approx
public import Proofs.bernstein_basis_nonneg
public import Proofs.teichmuller_lift_span

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.teichmuller_bernstein_twists
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {a b : ℕ} (h : a ≠ b)

abbrev omega_element_up_component (a b : ℕ) : filtration_pair Ω := X.cell_as_element_of_omega (a1_2 a b)
abbrev product_over_j (a b : ℕ) (s : ZMod (p ^ (m + 1))) : Ω.F := X.ζ (lattice_elem_from_scalars 0 a b s)
abbrev digit_as_fin (a b : ℕ) (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : Ω.F := twist_map_composition (X.coordinate_cell a) (product_over_j X a b 1) s
abbrev twist_map_second_argument (a b : ℕ) (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : Ω.F := one_point_to_matrix_teichmuller_bernstein_twists (X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds a))) (product_over_j X a b 1) (X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds b))) s

omit [Fact p.Prime] in
theorem dual_map_satisfies_property (v : finsupp_zmod_p_pow p m) : fg_or_eventually (to_subspace_family v) := .inl (Submodule.fg_span_singleton v)
theorem up_vanishes_on_singleton_set (a : ℕ) (c : ℝ) : (X.coordinate_cell a).up.C_measure_equals {c} = 0 := by
  rw [X.coordinate_cell_up_is_zeta, X.trivial_at_zero (a := a) Finsupp.single_eq_same, X.vanishes_on_reals]

include h
theorem omega_up_equals_zeta_span : (omega_element_up_component X a b).up = X.ζ (.span _ {single_finsupp_probabilistic_independence_bounds a, single_finsupp_probabilistic_independence_bounds b}) := by rw [(X.indicator_up_down_via _ (finsupp_pair_indicator_eval h)).1, span_of_indicator_pair h]
theorem omega_element_evaluates_at_zeta_s (s : ZMod (p ^ (m + 1))) : (omega_element_up_component X a b).is_orthogonal_all_levels (product_over_j X a b s) :=
  X.single_index_compatible_with_zeta (.inl (witt_poly_step_fg 0 s)) (ghost_component_bound_of_le ((f_le_span_of_two 0 s).trans (span_of_indicator_pair h).ge))
theorem omega_element_evaluates_at_one_point (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : (omega_element_up_component X a b).is_orthogonal_all_levels (digit_as_fin X a b s) :=
  bernstein_basis_nonneg (X.single_index_up_down_compatible _ _).1 (omega_element_evaluates_at_zeta_s X h 1) (X.single_index_up_down_compatible _ _).2 s

theorem shifted_map_adds_upward_component : (X.coordinate_cell a).eval_composed_with_w_nonzero ⊞₂ (omega_element_up_component X a b).up = X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds b)) := by
  rw [X.single_index_downward_eq_zeta, omega_up_equals_zeta_span X h, X.f_is_additive.mod _ _ (.inr (hyp_preserves_fg 1 a)) (.inl (span_two_elements_fg _ _)), hyp_one_sup_span_eq_top, hyp_one_inf_span_eq_line h,
    X.f_is_additive.top, add2_comm, infop_zero_right]

theorem decomposition_teichmuller_bernstein_twists_2 (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : twist_map_second_argument X a b s = digit_as_fin X a b s ⊞₂ (omega_element_up_component X a b).up := by
  rw [twist_map_second_argument, ← shifted_map_adds_upward_component X h, ← X.coordinate_cell_up_is_zeta]
  exact bernstein_shift_add (X.single_index_up_down_compatible _ _).1 (omega_element_evaluates_at_zeta_s X h 1) (X.single_index_up_down_compatible _ _).2 s

theorem at_one_decomposition : twist_map_second_argument X a b (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = product_over_j X a b 1 ⊞₂ (omega_element_up_component X a b).up := by
  obtain ⟨g, h₀, h₁⟩ := swap_exists_automorphism (p := p) (m := m) h
  have fib := X.f_is_additive.zeta_flatness g 1
  rw [eval_eq_zero h₀ h₁, eval_eq_zero h₀ h₁, h₀, h₁, ZMod.val_one, Nat.cast_one, add2_comm, ← omega_up_equals_zeta_span X h] at fib
  have one : onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p ((1 : ZMod p) : OnePoint (ZMod p)) = (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
    congrArg OnePoint.some (map_one (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
  rwa [one] at fib

theorem at_one_equals : digit_as_fin X a b (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = product_over_j X a b 1 :=
  (omega_element_up_component X a b).H_dominates_image.relation_descend (omega_element_evaluates_at_one_point X h _) (omega_element_evaluates_at_zeta_s X h 1) ((decomposition_teichmuller_bernstein_twists_2 X h _).symm.trans (at_one_decomposition X h))

theorem symmetry_under_complement_teichmuller_bernstein_twists_2 (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : X.a (def_g_ab p m a b) • twist_map_second_argument X a b s = twist_map_second_argument X a b (1 - s : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := by
  obtain ⟨g, h₀, h₁⟩ := swap_exists_automorphism (p := p) (m := m) h
  have base := congrArg (matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.support_pair · ((1 - s : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (X.f_is_additive.base g)
  simp only [eval_at_point_probabilistic_independence_bounds, eval_eq_zero h₀ h₁, h₀, h₁] at base
  rw [twist_map_second_argument, bernstein_smul_equivariance, X.action_on_zeta_equiv _ (dual_map_satisfies_property _), X.action_on_zeta_equiv _ (dual_map_satisfies_property _), X.action_on_zeta_equiv _ (.inl (witt_poly_step_fg 0 1)), equiv_map_commute, equiv_map_commute,
    g_ab_one h, g_ab_maps_a h, g_ab_maps_b h, teichmuller_negation_invariance, ← bernstein_symmetry_complement]
  exact base.symm

theorem symmetry_under_complement_teichmuller_bernstein_twists_3 (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : X.a (def_g_ab p m a b) • digit_as_fin X a b s = digit_as_fin X a b (1 - s : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := by
  have fix := X.action_maps_single_index (g_ab (p := p) (m := m) h)
  have up : X.a (def_g_ab p m a b) • (omega_element_up_component X a b).up = (omega_element_up_component X a b).up := congrArg filtration_pair.up fix
  have eval_composed_with_w_nonzero : X.a (def_g_ab p m a b) • (omega_element_up_component X a b).eval_composed_with_w_nonzero = (omega_element_up_component X a b).eval_composed_with_w_nonzero := congrArg filtration_pair.eval_composed_with_w_nonzero fix
  have step_bound_transfer := val_preserving_equiv_subgroup.step_bound_transfer (X.a (def_g_ab p m a b)) (omega_element_evaluates_at_one_point X h s)
  rw [up, eval_composed_with_w_nonzero] at step_bound_transfer
  refine (omega_element_up_component X a b).H_dominates_image.relation_descend step_bound_transfer (omega_element_evaluates_at_one_point X h _) ?_
  rw [← decomposition_teichmuller_bernstein_twists_2 X h, ← symmetry_under_complement_teichmuller_bernstein_twists_2 X h, decomposition_teichmuller_bernstein_twists_2 X h, val_preserving_equiv_subgroup.smul_sup_x, up]

theorem torsion_inverse_scaling_identity (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : X.a (def_g_ab p m a b) • units_to_order_iso ((X.coordinate_cell a).tor p D t)⁻¹ • product_over_j X a b 1 =
    X.a (elementary_row_equiv a (single_finsupp_probabilistic_independence_bounds b)) • units_to_order_iso ((X.coordinate_cell a).tor p D t)⁻¹ • product_over_j X a b (-1) := by
  have fix : X.busemann_linf_action (modify_at_index b (-1)) (X.coordinate_cell a) = X.coordinate_cell a := X.action_maps_single_index (modify_at_index_weight _ b _)
  rw [def_g_ab, map_mul, mul_smul, ← map_inv, ← mul_smul (X.a (modify_at_index b (-1))), X.tor_action_commute, fix, mul_smul,
    X.action_on_zeta_equiv _ (.inl (witt_poly_step_fg 0 1)), mul_unit_scalar h, one_mul, Units.val_neg, Units.val_one]

theorem pairing_bound_with_torsion (D : ℕ) {σ τ : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ} (e : (σ : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) + τ = 1) :
    witt_congruence_pair (X.a (elementary_row_equiv a (single_finsupp_probabilistic_independence_bounds b)) • units_to_order_iso ((X.coordinate_cell a).tor p D σ)⁻¹ • product_over_j X a b (-1))
      (units_to_order_iso ((X.coordinate_cell a).tor p D τ)⁻¹ • product_over_j X a b 1) (6 / (p : ℝ) ^ D) := by
  have pow : 1 - (σ : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ^ p ^ D = (τ : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ^ p ^ D := by
    rw [sub_eq_iff_eq_add', ← add_pow_char_pow, e, one_pow]
  have left := (valuation_approximation_general_torsion (up_vanishes_on_singleton_set X a) (at_one_equals X h) D σ).smul (X.a (def_g_ab p m a b))
  rw [symmetry_under_complement_teichmuller_bernstein_twists_3 X h, torsion_inverse_scaling_identity X h, pow] at left
  have both := left.symm.trans (valuation_approximation_general_torsion (up_vanishes_on_singleton_set X a) (at_one_equals X h) D τ)
  rwa [← add_div, show (3 : ℝ) + 3 = 6 by norm_num] at both

theorem holds_at_one_teichmuller_bernstein_twists_2 (D : ℕ) : (X.coordinate_cell a).bounded_lattice_approximation p D 1 (product_over_j X a b 1) :=
  binomial_coefficient_bound_module_map_teichmuller p (local_contribution (up_vanishes_on_singleton_set X a) (at_one_equals X h)) D

end entropy_decomposition_determinant.module_map_teichmuller.teichmuller_bernstein_twists
