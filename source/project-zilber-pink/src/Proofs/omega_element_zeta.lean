module

public import Proofs.torsion_torque_bound
public import Proofs.moebius_transformation_eval
public import Proofs.finsupp_pair_indicator

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.teichmuller_bernstein_twists
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ)
  {a b : ℕ} (h : a ≠ b)

abbrev matrix_to_pair_linear_map (a b : ℕ) : filtration_pair Ω := X.linear_map_from_multiset (a1_2 a b)
abbrev epsilon_lift (a b : ℕ) (s : ZMod (p ^ (m + 1))) : Ω.F := X.ζ (real_to_complex 0 a b s)
abbrev digit_as_fin (a b : ℕ) (s : OnePoint (positive_valuation_set p)) : Ω.F := twist_map_composition (X.coordinate_cell a) (epsilon_lift X a b 1) s
abbrev unit_factor_of_two (a b : ℕ) (s : OnePoint (positive_valuation_set p)) : Ω.F :=
  dimension_decomposition_step (X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds a))) (epsilon_lift X a b 1) (X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds b))) s

omit [Fact p.Prime] in
theorem satisfies_torus_zeta_congruence (v : localization_at_prime_derivation_existence_localization p m) : fg_or_eventually (closure_transfer_across_spans v) := .inl (Submodule.fg_span_singleton v)
theorem up_singleton_zero (a : ℕ) (c : ℝ) : (X.coordinate_cell a).up.measure_m_equals_opaque_constant {c} = 0 := by
  rw [X.coordinate_cell_up_is_zeta, X.zeta_trivial_at_zero (a := a) (by simp), X.zeta_vanishes_on_singleton]
include h
theorem up_equals_zeta_span : (matrix_to_pair_linear_map X a b).up = X.ζ (.span _ {single_finsupp_probabilistic_independence_bounds a, single_finsupp_probabilistic_independence_bounds b}) :=
  (X.indicator_via _ (indicator_pair_eq h)).1.trans (congrArg X.ζ (span_of_pair_from_indicator h))
theorem omega_element_evaluates_at_zeta_s (s : ZMod (p ^ (m + 1))) : (matrix_to_pair_linear_map X a b).good_matrix_predicate (epsilon_lift X a b s) :=
  X.unnamed_witt_ring_over_predicate (.inl (witt_poly_step_fg 0 s)) (bounded_by_delta_implies_property ((le_span_pair 0 s).trans (span_of_pair_from_indicator h).ge))
theorem omega_element_eval_at_one_point (s : OnePoint (positive_valuation_set p)) : (matrix_to_pair_linear_map X a b).good_matrix_predicate (digit_as_fin X a b s) :=
  moeb_value_in_neighborhood (X.single_index_up_down_compatible _ _).1 (omega_element_evaluates_at_zeta_s X h 1) (X.single_index_up_down_compatible _ _).2 s
theorem sup_add_up_equals_zeta : (X.coordinate_cell a).bounded_of_succ ⊞₂ (matrix_to_pair_linear_map X a b).up = X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds b)) := by
  rw [X.single_index_downward_eq_zeta, up_equals_zeta_span X h, X.f_prime_additive.mod _ _ (.inr (hyp_satisfies_property 1 a)) (.inl (span_pair_fg _ _)), hyp_one_join_span_eq_top,
    hyp_one_meet_span_eq h, X.f_prime_additive.top, midpoint_zero_left]
theorem decomposition_teichmuller_bernstein_twists_3 (s : OnePoint (positive_valuation_set p)) : unit_factor_of_two X a b s = digit_as_fin X a b s ⊞₂ (matrix_to_pair_linear_map X a b).up := by
  rw [unit_factor_of_two, ← sup_add_up_equals_zeta X h, ← X.coordinate_cell_up_is_zeta a]
  exact moeb_commutes_with_add (X.single_index_up_down_compatible _ _).1 (omega_element_evaluates_at_zeta_s X h 1) (X.single_index_up_down_compatible _ _).2 s
theorem at_one_teichmuller_bernstein_twists_2 : unit_factor_of_two X a b (1 : positive_valuation_set p) = epsilon_lift X a b 1 ⊞₂ (matrix_to_pair_linear_map X a b).up := by
  obtain ⟨g, h₀, h₁⟩ := exists_swap_pair (p := p) (m := m) h
  rw [op_commutativity, up_equals_zeta_span X h]
  convert X.f_prime_additive.zeta_flatness g 1 using 2 <;> simp [h₀, h₁, eq_at_zero_one h₀ h₁, ZMod.val_one, proportional_entries_from]
theorem at_one_teichmuller_bernstein_twists_3 : digit_as_fin X a b (1 : positive_valuation_set p) = epsilon_lift X a b 1 := by
  have e := congrArg (· ⊞₂ (matrix_to_pair_linear_map X a b).bounded_of_succ) ((decomposition_teichmuller_bernstein_twists_3 X h _).symm.trans (at_one_teichmuller_bernstein_twists_2 X h))
  simpa only [(matrix_to_pair_linear_map X a b).weight_inverse_exists.between_add_n_identity (omega_element_eval_at_one_point X h _),
    (matrix_to_pair_linear_map X a b).weight_inverse_exists.between_add_n_identity (omega_element_evaluates_at_zeta_s X h 1)] using e
theorem scalar_action_symmetry_teichmuller_bernstein_twists_2 (s : positive_valuation_set p) : X.a (def_g_ab p m a b) • unit_factor_of_two X a b s = unit_factor_of_two X a b (1 - s : positive_valuation_set p) := by
  obtain ⟨g, h₀, h₁⟩ := exists_swap_pair (p := p) (m := m) h
  have e := X.f_prime_additive.base g
  simp only [h₀, h₁, eq_at_zero_one h₀ h₁] at e
  rw [moeb_smul_compat, epsilon_lift, X.zeta_mul_action _ (satisfies_torus_zeta_congruence _), X.zeta_mul_action _ (.inl (witt_poly_step_fg 0 1)),
    X.zeta_mul_action _ (satisfies_torus_zeta_congruence _), equivariant_torus_zeta_congruence, equivariant_torus_zeta_congruence, g_ab_maps_a h, negation_property_of_map h, neg_invariant_teichmuller_bernstein_twists, zero_index_action h,
    ← moeb_symmetry, dimension_decomposition_step, ← limit_component_identity, ← e, limit_component_identity]
theorem scalar_action_symmetry_teichmuller_bernstein_twists_3 (s : positive_valuation_set p) : X.a (def_g_ab p m a b) • digit_as_fin X a b s = digit_as_fin X a b (1 - s : positive_valuation_set p) := by
  set g := X.a (def_g_ab p m a b)
  have M := X.equivariance_of_witt_ring_over_predicate_2 (relation_holds_for_map h)
  have up : g • (matrix_to_pair_linear_map X a b).up = _ := congrArg filtration_pair.up M
  have k := val_preserving_equiv_subgroup.transitive_via g (omega_element_eval_at_one_point X h s)
  rw [up, show g • (matrix_to_pair_linear_map X a b).bounded_of_succ = _ from congrArg filtration_pair.bounded_of_succ M] at k
  have e := congrArg (g • ·) (decomposition_teichmuller_bernstein_twists_3 X h s)
  rw [scalar_action_symmetry_teichmuller_bernstein_twists_2 X h, decomposition_teichmuller_bernstein_twists_3 X h, val_preserving_equiv_subgroup.box_equivariant, up] at e
  simpa only [(matrix_to_pair_linear_map X a b).weight_inverse_exists.between_add_n_identity k, (matrix_to_pair_linear_map X a b).weight_inverse_exists.between_add_n_identity (omega_element_eval_at_one_point X h _)] using
    congrArg (· ⊞₂ (matrix_to_pair_linear_map X a b).bounded_of_succ) e.symm
theorem scalar_action_torsion_identity (D : ℕ) (t : (positive_valuation_set p)ˣ) : X.a (def_g_ab p m a b) • units_to_order_iso_sub ((X.coordinate_cell a).tor p D t)⁻¹ •
    epsilon_lift X a b 1 =
    X.a (unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b)) • units_to_order_iso_sub ((X.coordinate_cell a).tor p D t)⁻¹ • epsilon_lift X a b (-1) := by
  rw [def_g_ab, map_mul, mul_smul, ← map_inv ((X.coordinate_cell a).tor p D), ← mul_smul (X.a (main_result_S b (-1))),
    X.tor_commute_a, mul_smul, epsilon_lift, X.zeta_mul_action _ (.inl (witt_poly_step_fg 0 1)), unit_scaling_equivariance h, equivariant_zeta_structure.coordinate_cell,
    X.equivariance_of_witt_ring_over_predicate_2 (scale_relation _ b _), one_mul, Units.val_neg, Units.val_one]
theorem closeness_bound_sigma_tau (D : ℕ) {σ τ : (positive_valuation_set p)ˣ} (e : (σ : positive_valuation_set p) + τ = 1) :
    witt_congruence_pair (X.a (unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b)) • units_to_order_iso_sub ((X.coordinate_cell a).tor p D σ)⁻¹ • epsilon_lift X a b (-1))
      (units_to_order_iso_sub ((X.coordinate_cell a).tor p D τ)⁻¹ • epsilon_lift X a b 1) (6 / (p : ℝ) ^ D) := by
  have fr : (1 - (σ : positive_valuation_set p) ^ p ^ D : positive_valuation_set p) = (τ : positive_valuation_set p) ^ p ^ D := by
    rw [sub_eq_iff_eq_add', ← add_pow_char_pow, e, one_pow]
  have n := torque_bound_general_torsion (up_singleton_zero X a) (at_one_teichmuller_bernstein_twists_3 X h) D
  have hs := ((n σ).smul (X.a (def_g_ab p m a b))).symm
  rw [scalar_action_torsion_identity X h, scalar_action_symmetry_teichmuller_bernstein_twists_3 X h, fr] at hs
  exact (hs.trans (n τ)).mono (by ring_nf; rfl)
theorem holds_at_one_teichmuller_bernstein_twists_3 (D : ℕ) : (X.coordinate_cell a).bounded_lattice_approximation p D 1 (epsilon_lift X a b 1) :=
  derivative_approximation_implies_bound p (local_contribution (up_singleton_zero X a) (at_one_teichmuller_bernstein_twists_3 X h)) D
end entropy_decomposition_determinant.module_map_teichmuller.teichmuller_bernstein_twists
