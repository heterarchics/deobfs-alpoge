module

public import Proofs.torsion_torque_bound
public import Proofs.moebius_transformation_eval
public import Proofs.finsupp_pair_indicator

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.teichmuller_bernstein_twists
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ)
  {a b : ℕ} (h : a ≠ b)

abbrev omega_element_up_component (a b : ℕ) : filtration_pair Ω := X.sum_inr_zero_extension (a1_2 a b)
abbrev product_over_j (a b : ℕ) (s : ZMod (p ^ (m + 1))) : Ω.F := X.ζ (build_lattice_element 0 a b s)
abbrev digit_as_fin (a b : ℕ) (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : Ω.F := twist_map_composition (X.coordinate_cell a) (product_over_j X a b 1) s
abbrev omega_F_construction (a b : ℕ) (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : Ω.F :=
  one_point_to_matrix_teichmuller_bernstein_twists (X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds a))) (product_over_j X a b 1) (X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds b))) s

omit [Fact p.Prime] in
theorem satisfies_torus_zeta_congruence (v : finsupp_zmod_p_pow p m) : fg_or_eventually (q0_pow_2b_minus_1 v) := .inl (Submodule.fg_span_singleton v)
theorem up_singleton_zero (a : ℕ) (c : ℝ) : (X.coordinate_cell a).up.pushforward_measure {c} = 0 := by
  rw [X.coordinate_cell_up_is_zeta, X.zeta_trivial_at_zero (a := a) (by simp), X.zeta_vanishes_on_singleton]
include h
theorem up_equals_zeta_span : (omega_element_up_component X a b).up = X.ζ (.span _ {single_finsupp_probabilistic_independence_bounds a, single_finsupp_probabilistic_independence_bounds b}) :=
  (X.indicator_via _ (indicator_pair_eq h)).1.trans (congrArg X.ζ (span_of_pair_from_indicator h))
theorem omega_element_evaluates_at_zeta_s (s : ZMod (p ^ (m + 1))) : (omega_element_up_component X a b).good_matrix_predicate (product_over_j X a b s) :=
  X.unnamed_witt_ring_over_predicate (.inl (witt_poly_step_fg 0 s)) (bounded_by_delta_implies_property ((le_span_pair 0 s).trans (span_of_pair_from_indicator h).ge))
theorem omega_element_eval_at_one_point (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : (omega_element_up_component X a b).good_matrix_predicate (digit_as_fin X a b s) :=
  moeb_value_in_neighborhood (X.single_index_up_down_compatible _ _).1 (omega_element_evaluates_at_zeta_s X h 1) (X.single_index_up_down_compatible _ _).2 s
theorem sup_add_up_equals_zeta : (X.coordinate_cell a).eval_composed_with_w_nonzero ⊞₂ (omega_element_up_component X a b).up = X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds b)) := by
  rw [X.single_index_downward_eq_zeta, up_equals_zeta_span X h, X.f_prime_additive.mod _ _ (.inr (hyp_satisfies_property 1 a)) (.inl (span_pair_fg _ _)), hyp_one_join_span_eq_top,
    hyp_one_meet_span_eq h, X.f_prime_additive.top, midpoint_zero_left]
theorem decomposition_teichmuller_bernstein_twists_3 (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : omega_F_construction X a b s = digit_as_fin X a b s ⊞₂ (omega_element_up_component X a b).up := by
  rw [omega_F_construction, ← sup_add_up_equals_zeta X h, ← X.coordinate_cell_up_is_zeta a]
  exact moeb_commutes_with_add (X.single_index_up_down_compatible _ _).1 (omega_element_evaluates_at_zeta_s X h 1) (X.single_index_up_down_compatible _ _).2 s
theorem at_one_teichmuller_bernstein_twists_2 : omega_F_construction X a b (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) = product_over_j X a b 1 ⊞₂ (omega_element_up_component X a b).up := by
  obtain ⟨g, h₀, h₁⟩ := exists_swap_pair (p := p) (m := m) h
  rw [op_commutativity, up_equals_zeta_span X h]
  convert X.f_prime_additive.zeta_flatness g 1 using 2 <;> simp [h₀, h₁, eq_at_zero_one h₀ h₁, ZMod.val_one, onepoint_embedding_zmodp_to_k]
theorem at_one_teichmuller_bernstein_twists_3 : digit_as_fin X a b (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) = product_over_j X a b 1 := by
  have e := congrArg (· ⊞₂ (omega_element_up_component X a b).eval_composed_with_w_nonzero) ((decomposition_teichmuller_bernstein_twists_3 X h _).symm.trans (at_one_teichmuller_bernstein_twists_2 X h))
  simpa only [(omega_element_up_component X a b).top_relation.between_add_n_identity (omega_element_eval_at_one_point X h _),
    (omega_element_up_component X a b).top_relation.between_add_n_identity (omega_element_evaluates_at_zeta_s X h 1)] using e
theorem scalar_action_symmetry_teichmuller_bernstein_twists_2 (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : X.a (def_g_ab p m a b) • omega_F_construction X a b s = omega_F_construction X a b (1 - s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) := by
  obtain ⟨g, h₀, h₁⟩ := exists_swap_pair (p := p) (m := m) h
  have e := X.f_prime_additive.base g
  simp only [h₀, h₁, eq_at_zero_one h₀ h₁] at e
  rw [moeb_smul_compat, product_over_j, X.zeta_mul_action _ (satisfies_torus_zeta_congruence _), X.zeta_mul_action _ (.inl (witt_poly_step_fg 0 1)),
    X.zeta_mul_action _ (satisfies_torus_zeta_congruence _), equivariant_torus_zeta_congruence, equivariant_torus_zeta_congruence, g_ab_maps_a h, negation_property_of_map h, neg_invariant_teichmuller_bernstein_twists, zero_index_action h,
    ← moeb_symmetry, one_point_to_matrix_teichmuller_bernstein_twists, ← limit_component_identity, ← e, limit_component_identity]
theorem scalar_action_symmetry_teichmuller_bernstein_twists_3 (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : X.a (def_g_ab p m a b) • digit_as_fin X a b s = digit_as_fin X a b (1 - s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) := by
  set g := X.a (def_g_ab p m a b)
  have M := X.equivariance_of_witt_ring_over_predicate_2 (relation_holds_for_map h)
  have up : g • (omega_element_up_component X a b).up = _ := congrArg filtration_pair.up M
  have k := val_preserving_equiv_subgroup.transitive_via g (omega_element_eval_at_one_point X h s)
  rw [up, show g • (omega_element_up_component X a b).eval_composed_with_w_nonzero = _ from congrArg filtration_pair.eval_composed_with_w_nonzero M] at k
  have e := congrArg (g • ·) (decomposition_teichmuller_bernstein_twists_3 X h s)
  rw [scalar_action_symmetry_teichmuller_bernstein_twists_2 X h, decomposition_teichmuller_bernstein_twists_3 X h, val_preserving_equiv_subgroup.smul_dist_add, up] at e
  simpa only [(omega_element_up_component X a b).top_relation.between_add_n_identity k, (omega_element_up_component X a b).top_relation.between_add_n_identity (omega_element_eval_at_one_point X h _)] using
    congrArg (· ⊞₂ (omega_element_up_component X a b).eval_composed_with_w_nonzero) e.symm
theorem scalar_action_torsion_identity (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) : X.a (def_g_ab p m a b) • units_to_order_iso_sub ((X.coordinate_cell a).tor p D t)⁻¹ •
    product_over_j X a b 1 =
    X.a (unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b)) • units_to_order_iso_sub ((X.coordinate_cell a).tor p D t)⁻¹ • product_over_j X a b (-1) := by
  rw [def_g_ab, map_mul, mul_smul, ← map_inv ((X.coordinate_cell a).tor p D), ← mul_smul (X.a (modify_at_index b (-1))),
    X.tor_commute_a, mul_smul, product_over_j, X.zeta_mul_action _ (.inl (witt_poly_step_fg 0 1)), unit_scaling_equivariance h, equivariant_zeta_structure.coordinate_cell,
    X.equivariance_of_witt_ring_over_predicate_2 (scale_relation _ b _), one_mul, Units.val_neg, Units.val_one]
theorem closeness_bound_sigma_tau (D : ℕ) {σ τ : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ} (e : (σ : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) + τ = 1) :
    corner_distance_structure (X.a (unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b)) • units_to_order_iso_sub ((X.coordinate_cell a).tor p D σ)⁻¹ • product_over_j X a b (-1))
      (units_to_order_iso_sub ((X.coordinate_cell a).tor p D τ)⁻¹ • product_over_j X a b 1) (6 / (p : ℝ) ^ D) := by
  have fr : (1 - (σ : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ^ p ^ D : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) = (τ : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ^ p ^ D := by
    rw [sub_eq_iff_eq_add', ← add_pow_char_pow, e, one_pow]
  have n := torque_bound_general_torsion (up_singleton_zero X a) (at_one_teichmuller_bernstein_twists_3 X h) D
  have hs := ((n σ).smul (X.a (def_g_ab p m a b))).symm
  rw [scalar_action_torsion_identity X h, scalar_action_symmetry_teichmuller_bernstein_twists_3 X h, fr] at hs
  exact (hs.trans (n τ)).mono (by ring_nf; rfl)
theorem holds_at_one_teichmuller_bernstein_twists_3 (D : ℕ) : (X.coordinate_cell a).bounded_lattice_approximation p D 1 (product_over_j X a b 1) :=
  derivative_approximation_implies_bound p (local_contribution (up_singleton_zero X a) (at_one_teichmuller_bernstein_twists_3 X h)) D
end entropy_decomposition_determinant.module_map_teichmuller.teichmuller_bernstein_twists
