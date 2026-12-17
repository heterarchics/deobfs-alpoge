import Proofs.witt_vector_point_relation
import Proofs.torus_level_action

open Filter
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} {X : equivariant_zeta_structure m Ω κ}

private theorem scalar_update_commute (c s : witt_vector_over_Zp p) (v : witt_vector_finsupp p) (a : ℕ) :
    (c • v).update a (s * (c • v) a) = c • v.update a (s * v a) := by
  ext l
  rcases eq_or_ne l a with rfl | h
  · simp [mul_left_comm]
  · simp [Finsupp.update_apply, h]

private theorem zeta_of_fg_module {a : ℕ} (ha : a ≠ 0) {N : cost_structure p m} (hN : N.FG) (h : N ≤ to_subspace_family (single_finsupp_probabilistic_independence_bounds 0)) :
    (X.coordinate_cell a).good_matrix_predicate (X.ζ N) := by
  have scaled_polynomial := lattice_absorption_coefficients.finsupp_single_bound (N := N) (N' := ⊥) (a := a)
    (h.trans (lattice_absorption_coefficients.cross_coefficient_bound 1 (Ne.symm ha))) bot_le 1
  rw [sup_bot_eq] at scaled_polynomial
  exact X.single_index_compatible_with_zeta (.inl hN) scaled_polynomial

private theorem tor_scalar_preserves_over {a : ℕ} (ha : a ≠ 0) (D : ℕ) (r : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) {y : Ω.F} (hy : X.Over {N | condition_at_index 1 0 N} y) :
    X.Over {N | condition_at_index 1 0 N} (units_to_order_iso ((X.coordinate_cell a).tor p D r) • y) := by
  refine equivariant_zeta_structure.Over.stdBasis_x ?_ hy
  rw [filtration_pair.tor_coe]
  refine equivariant_zeta_structure.unit_over_predicate.over_of_apply ?_ ?_ _
  · rw [X.coordinate_cell_up_is_zeta]
    exact equivariant_zeta_structure.Over.zeta (lattice_absorption_coefficients.orthogonality_condition_lattice_absorption_coefficients ha).1
  · rw [X.single_index_downward_eq_zeta]
    exact equivariant_zeta_structure.Over.zeta (lattice_absorption_coefficients.orthogonality_condition_lattice_absorption_coefficients ha).2

theorem teichmuller_update_preserves_relation_public : teichmuller_update_preserves_relation := by
  intro lim cancel h_cancel p _ m Ω κ X O a t v j y ha cons_le_sum_pairs hj ⟨hy, infimum_related_value⟩
  have hk : m + 1 - j ≤ m + 1 := Nat.sub_le _ _
  have h_units_action_eq : ∀ D, units_to_order_iso ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t)) • X.ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) (m + 1 - j)) =
      X.ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) (m + 1 - j)) := fun D =>
    torus_twist_zeta.tor_scalar_acts_trivially (zeta_of_fg_module ha (component_is_fg _ _) (lattice_absorption_coefficients.coeff_bounded_by_max _ _)) D _
  have fixing_group : ∀ D, units_to_order_iso ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t)) • X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0)) = X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0)) := fun D =>
    torus_twist_zeta.tor_scalar_acts_trivially (zeta_of_fg_module ha (Submodule.fg_span_singleton _) le_rfl) D _
  have indicator_weighted_sum_circuit_complexity_encoding : ∀ D, (units_to_order_iso ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t)) • y ⊞₂ X.ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) (m + 1 - j))) ⊞₂ X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0)) =
      units_to_order_iso ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t)) • O.pt ((p : witt_vector_over_Zp p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0)) := by
    intro D
    calc _ = units_to_order_iso ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t)) •
          ((y ⊞₂ X.ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) (m + 1 - j))) ⊞₂ X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0))) := by
          rw [val_preserving_equiv_subgroup.smul_sup_2, val_preserving_equiv_subgroup.smul_sup_2, h_units_action_eq, fixing_group]
      _ = _ := by rw [infimum_related_value, val_preserving_equiv_subgroup.smul_sup_2, fixing_group]
  have h0 : ((p : witt_vector_over_Zp p) ^ (m + 1 - j) • v) 0 = 0 := by simp [cons_le_sum_pairs]
  obtain ⟨c, hc⟩ := O.normalized_weyl_element a t _ ha h0
  rw [scalar_update_commute] at hc
  have eventual_property_implies_finite_dim_extension : ∀ᶠ D in atTop, witt_congruence_pair ((units_to_order_iso ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t)) • y ⊞₂ X.ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) (m + 1 - j))) ⊞₂
      X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0))) (O.pt ((p : witt_vector_over_Zp p) ^ (m + 1 - j) • v.update a (WittVector.teichmuller p (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * v a)) ⊞₂
      X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0))) (|c| / (p : ℝ) ^ D) := hc.mono fun D hD => by
    rw [indicator_weighted_sum_circuit_complexity_encoding]
    refine (hD.box (witt_congruence_pair.Le_refl _ le_rfl)).mono ?_
    rw [add_zero]
    exact div_le_div_of_nonneg_right (le_abs_self c) (pow_nonneg (Nat.cast_nonneg p) D)
  obtain ⟨D₀, h_eventually_2⟩ := eventually_atTop.1 eventual_property_implies_finite_dim_extension
  have cauchy_schwarz_pos_def : ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D, witt_congruence_pair (units_to_order_iso ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t)) • y)
      (units_to_order_iso ((X.coordinate_cell a).tor p D' (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D' t)) • y) (c / (p : ℝ) ^ D) := by
    refine ⟨2 * |c|, eventually_atTop.2 ⟨D₀, fun D hD D' hD' => ?_⟩⟩
    refine cancel p m Ω κ X _ _ (m + 1 - j) _ hk (tor_scalar_preserves_over ha D _ hy) (tor_scalar_preserves_over ha D' _ hy) ?_
    refine ((h_eventually_2 D hD).trans (h_eventually_2 D' (hD.trans hD')).symm).mono ?_
    have one : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have le : |c| / (p : ℝ) ^ D' ≤ |c| / (p : ℝ) ^ D :=
      div_le_div_of_nonneg_left (abs_nonneg c) (pow_pos (by linarith) D) (pow_le_pow_right₀ one hD')
    rw [mul_div_assoc]
    linarith
  obtain ⟨y', hy'⟩ := (lim p Ω _).1 cauchy_schwarz_pos_def
  refine ⟨y', ⟨h_cancel p m Ω κ X _ _ y' (fun D => tor_scalar_preserves_over ha D _ hy) hy', ?_⟩, hy'⟩
  obtain ⟨c', hc'⟩ := hy'
  refine (lim p Ω _).2.1 _ _ ⟨c', hc'.mono fun D hD => ?_⟩ ⟨|c|, eventual_property_implies_finite_dim_extension⟩
  simpa using (hD.box (witt_congruence_pair.Le_refl (X.ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) (m + 1 - j))) le_rfl)).box (witt_congruence_pair.Le_refl (X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0))) le_rfl)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
