import Mathlib
import Proofs.weierstrass_curve_parametrization
import Proofs.period_pair_lattice_structure
import Proofs.weierstrass_p_analytic
import Proofs.rational_function_derivative

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure

open Polynomial WeierstrassCurve.Affine elliptic_torsion_conjecture.weierstrass_period_bounds.U elliptic_torsion_conjecture.V.ratfunc_eval_subgroup

noncomputable section

theorem weierstrass_sigma_additive_surjective (l : ℂ) (L : PeriodPair) (hf : trace_nilpotency_bound L (a_le_t_minus_invR_times_J_t_eq_one l) = f l) :
    (∀ a b : ℂ, weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) (a + b) = weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) a + weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) b) ∧
      (∀ z : ℂ, weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z = 0 ↔ z ∈ L.lattice) ∧
      Function.Surjective (weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l)) := by
  have h := elliptic_torsion_conjecture.weierstrass_period_bounds.matrix_inverse_and_det_derivative_formula_holds L (a_le_t_minus_invR_times_J_t_eq_one l)
  rw [period_pair_determines_lattice L l hf] at h
  exact h

section Sums

variable (l : ℂ) (L L' : PeriodPair)

theorem weierstrass_p_sublattice_formula (bound_add_diophantine_approximation_bounds_7 : ∀ a b : ℂ, weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) (a + b) =
      weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) a + weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) b)
    (existence_of_differentiable_determinant_function : ∀ z : ℂ, weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z = 0 ↔ z ∈ L.lattice) (h_reg_cond : L.lattice ≤ L'.lattice)
    [Finite (point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l))] (z : ℂ) (hz : z ∉ L'.lattice) :
    PeriodPair.weierstrassP L' z - a_le_t_minus_invR_times_J_t_eq_one l / 3 =
      witt_index_inr_inr_inr_inl (weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z) + ∑ T ∈ (nonzero_points_finite l (point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l))).toFinset,
        (witt_index_inr_inr_inr_inl (weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z + T) - witt_index_inr_inr_inr_inl T) := by
  set C := point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) with hC
  set S := weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z with hS
  have hfin : (C : Set (augmented_label l).toAffine.Point).Finite := Set.toFinite _
  have ps_eq_z : z ∉ L.lattice := fun h => hz (h_reg_cond h)
  have key := sum_decomposition_over_cosets l L L' bound_add_diophantine_approximation_bounds_7 existence_of_differentiable_determinant_function h_reg_cond hfin (fun w => 1 / (z - w) ^ 2 - 1 / w ^ 2) _
    (L'.hasSum_weierstrassP z)
  simp only [wp_difference_series_identity L] at key
  rw [← finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_subgroup_decomp l C] at key
  obtain ⟨period_pair_lattice, h_period_pair_2⟩ := rep_spec_period_pair_lattice_structure l L L' bound_add_diophantine_approximation_bounds_7 0 C.zero_mem
  have rep_in_lattice : rep l L L' 0 ∈ L.lattice := (existence_of_differentiable_determinant_function _).mp h_period_pair_2
  rw [PeriodPair.weierstrassP_sub_coe L z ⟨_, rep_in_lattice⟩,
    PeriodPair.weierstrassP_coe L ⟨_, rep_in_lattice⟩, sub_zero] at key
  have log_height_bound_2 : ∀ T ∈ (nonzero_points_finite l C).toFinset,
      PeriodPair.weierstrassP L (z - rep l L L' T) - PeriodPair.weierstrassP L (rep l L L' T) =
        witt_index_inr_inr_inr_inl (S - T) - witt_index_inr_inr_inr_inl T := by
    intro T hT
    rw [mem_nonzero_finset_iff] at hT
    obtain ⟨hm, hψ⟩ := rep_spec_period_pair_lattice_structure l L L' bound_add_diophantine_approximation_bounds_7 T hT.1
    have scaled_bound_lower : rep l L L' T ∉ L.lattice := fun h => hT.2 (hψ ▸ (existence_of_differentiable_determinant_function _).mpr h)
    have h_z_eq_neg_sum : z - rep l L L' T ∉ L.lattice := fun h =>
      hz (by have := L'.lattice.add_mem (h_reg_cond h) hm; rwa [sub_add_cancel] at this)
    have e1 := (wp_x_and_y_coordinates l L existence_of_differentiable_determinant_function _ h_z_eq_neg_sum).1
    have e2 := (wp_x_and_y_coordinates l L existence_of_differentiable_determinant_function _ scaled_bound_lower).1
    rw [equal_weierstrass_implies_lattice_difference l L bound_add_diophantine_approximation_bounds_7, hψ] at e1
    rw [hψ] at e2
    rw [e1, e2]
    simp only [shifted_weierstrass_p_weierstrass_curve_parametrization]
    ring
  rw [Finset.sum_congr rfl log_height_bound_2] at key
  have hS' := (wp_x_and_y_coordinates l L existence_of_differentiable_determinant_function z ps_eq_z).1
  have hr := sum_negation_invariant_ratfunc_eval_subgroup l C (fun T => witt_index_inr_inr_inr_inl (S + T) - witt_index_inr_inr_inr_inl T)
  simp only [x_coord_neg_eq, ← sub_eq_add_neg] at hr
  rw [← hr, key, hS']
  simp only [shifted_weierstrass_p_weierstrass_curve_parametrization]
  ring

theorem weierstrass_p_finsupp_sum_formula (bound_add_diophantine_approximation_bounds_7 : ∀ a b : ℂ, weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) (a + b) =
      weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) a + weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) b)
    (existence_of_differentiable_determinant_function : ∀ z : ℂ, weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z = 0 ↔ z ∈ L.lattice) (h_reg_cond : L.lattice ≤ L'.lattice)
    [Finite (point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l))] (z : ℂ) (hz : z ∉ L'.lattice) :
    half_deriv_weierstrass_p_weierstrass_curve_parametrization L' z = ∑ᶠ T ∈ (point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) : Set (augmented_label l).toAffine.Point),
      elliptic_torsion_conjecture.V.point_y_coordinate (weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z + T) := by
  set C := point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) with hC
  set S := weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z with hS
  have hfin : (C : Set (augmented_label l).toAffine.Point).Finite := Set.toFinite _
  have key := sum_decomposition_over_cosets l L L' bound_add_diophantine_approximation_bounds_7 existence_of_differentiable_determinant_function h_reg_cond hfin (fun w => -2 / (z - w) ^ 3) _
    (L'.hasSum_derivWeierstrassP z)
  simp only [deriv_wp_series_identity L] at key
  have log_height_bound_2 : ∀ T ∈ hfin.toFinset,
      PeriodPair.derivWeierstrassP L (z - rep l L L' T) / 2 = elliptic_torsion_conjecture.V.point_y_coordinate (S + -T) := by
    intro T hT
    rw [Set.Finite.mem_toFinset] at hT
    obtain ⟨hm, hψ⟩ := rep_spec_period_pair_lattice_structure l L L' bound_add_diophantine_approximation_bounds_7 T hT
    have h_z_eq_neg_sum : z - rep l L L' T ∉ L.lattice := fun h =>
      hz (by have := L'.lattice.add_mem (h_reg_cond h) hm; rwa [sub_add_cancel] at this)
    have e1 := (wp_x_and_y_coordinates l L existence_of_differentiable_determinant_function _ h_z_eq_neg_sum).2
    rw [equal_weierstrass_implies_lattice_difference l L bound_add_diophantine_approximation_bounds_7, hψ, sub_eq_add_neg] at e1
    rw [e1]; rfl
  have hneg : ∑ T ∈ hfin.toFinset, elliptic_torsion_conjecture.V.point_y_coordinate (S + -T) = ∑ T ∈ hfin.toFinset, elliptic_torsion_conjecture.V.point_y_coordinate (S + T) := by
    apply Finset.sum_nbij' (fun T => -T) (fun T => -T)
    · intro T hT; simp only [Set.Finite.mem_toFinset] at hT ⊢; exact C.neg_mem hT
    · intro T hT; simp only [Set.Finite.mem_toFinset] at hT ⊢; exact C.neg_mem hT
    · intro T _; simp
    · intro T _; simp
    · intro T _; rfl
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← hneg, ← Finset.sum_congr rfl log_height_bound_2,
    ← Finset.sum_div, ← key]
  rfl

end Sums

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

open Polynomial WeierstrassCurve.Affine elliptic_torsion_conjecture.weierstrass_period_bounds.U elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure

theorem utility_lemma_3 : elliptic_torsion_conjecture.weierstrass_period_bounds.U.isogeny_p_function_rational_expression := by
  intro l L L' hf h_reg_cond
  obtain ⟨bound_add_diophantine_approximation_bounds_7, existence_of_differentiable_determinant_function, -⟩ := weierstrass_sigma_additive_surjective l L hf
  obtain ⟨h_last_bound_4, l_ne_one⟩ := l_ne_zero_one l L bound_add_diophantine_approximation_bounds_7 existence_of_differentiable_determinant_function
  have := quotient_finite_when_sublattice l L L' bound_add_diophantine_approximation_bounds_7 existence_of_differentiable_determinant_function h_reg_cond
  refine ⟨inferInstance, fun z hz => ?_⟩
  have ps_eq_z : z ∉ L.lattice := fun h => hz (h_reg_cond h)
  have hSC : ∀ T ∈ point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l), weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z ≠ elliptic_torsion_conjecture.V.quarter_min l ℂ T := by
    intro T hT he
    rw [affine_point_invariance_under_operation] at he
    obtain ⟨w, hw, rfl⟩ := (mem_image_iff_lattice_preimage l L L' bound_add_diophantine_approximation_bounds_7 T).mp hT
    have := (wp_eq_iff_diff_in_lattice l L bound_add_diophantine_approximation_bounds_7 existence_of_differentiable_determinant_function z w).mp he
    exact hz (by have h2 := L'.lattice.add_mem (h_reg_cond this) hw; rwa [sub_add_cancel] at h2)
  have h1 := elliptic_torsion_conjecture.V.rational_function_summation_identity_main ℂ l h_last_bound_4 l_ne_one (point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l)) ℂ
    (weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z) hSC
  simp only [affine_point_invariance_under_operation, Algebra.algebraMap_self, RingHom.id_apply] at h1
  rw [finsum_mem_eq_finite_toFinset_sum _ (elliptic_torsion_conjecture.V.ratfunc_eval_subgroup.nonzero_points_finite l _)] at h1
  rw [weierstrass_p_sublattice_formula l L L' bound_add_diophantine_approximation_bounds_7 existence_of_differentiable_determinant_function h_reg_cond z hz, ← (wp_x_and_y_coordinates l L existence_of_differentiable_determinant_function z ps_eq_z).1]
  exact h1.symm

theorem utility_lemma : elliptic_torsion_conjecture.weierstrass_period_bounds.U.isogeny_deriv_p_rational_expression := by
  intro l L L' hf h_reg_cond z hz
  obtain ⟨bound_add_diophantine_approximation_bounds_7, existence_of_differentiable_determinant_function, -⟩ := weierstrass_sigma_additive_surjective l L hf
  obtain ⟨h_last_bound_4, l_ne_one⟩ := l_ne_zero_one l L bound_add_diophantine_approximation_bounds_7 existence_of_differentiable_determinant_function
  have := quotient_finite_when_sublattice l L L' bound_add_diophantine_approximation_bounds_7 existence_of_differentiable_determinant_function h_reg_cond
  have ps_eq_z : z ∉ L.lattice := fun h => hz (h_reg_cond h)
  have hSC : ∀ T ∈ point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l), weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z ≠ elliptic_torsion_conjecture.V.quarter_min l ℂ T := by
    intro T hT he
    rw [affine_point_invariance_under_operation] at he
    obtain ⟨w, hw, rfl⟩ := (mem_image_iff_lattice_preimage l L L' bound_add_diophantine_approximation_bounds_7 T).mp hT
    have := (wp_eq_iff_diff_in_lattice l L bound_add_diophantine_approximation_bounds_7 existence_of_differentiable_determinant_function z w).mp he
    exact hz (by have h2 := L'.lattice.add_mem (h_reg_cond this) hw; rwa [sub_add_cancel] at h2)
  have h1 := elliptic_torsion_conjecture.V.derivative_summation_identity_main ℂ l h_last_bound_4 l_ne_one (point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l)) ℂ
    (weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z) hSC
  simp only [affine_point_invariance_under_operation, Algebra.algebraMap_self] at h1
  rw [weierstrass_p_finsupp_sum_formula l L L' bound_add_diophantine_approximation_bounds_7 existence_of_differentiable_determinant_function h_reg_cond z hz, ← (wp_x_and_y_coordinates l L existence_of_differentiable_determinant_function z ps_eq_z).1,
    ← (wp_x_and_y_coordinates l L existence_of_differentiable_determinant_function z ps_eq_z).2]
  exact h1.symm

end elliptic_torsion_conjecture.weierstrass_period_bounds

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure

open Polynomial WeierstrassCurve.Affine elliptic_torsion_conjecture.weierstrass_period_bounds.U elliptic_torsion_conjecture.V.ratfunc_eval_subgroup

noncomputable section

theorem weierstrass_polynomial_eval_identity (L : PeriodPair) (c z : ℂ) (hz : z ∉ L.lattice) :
    half_deriv_weierstrass_p_weierstrass_curve_parametrization L z ^ 2 = (trace_nilpotency_bound L c).eval (shifted_weierstrass_p_weierstrass_curve_parametrization L c z) := by
  have h := L.derivWeierstrassP_sq z hz
  simp only [half_deriv_weierstrass_p_weierstrass_curve_parametrization, shifted_weierstrass_p_weierstrass_curve_parametrization, trace_nilpotency_bound, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  linear_combination h / 4

theorem division_polynomial_relation (l : ℂ) (h_last_bound_4 : l ≠ 0) (l_ne_one : l ≠ 1) (congruent_mod_n : AddSubgroup (augmented_label l).toAffine.Point)
    [Finite congruent_mod_n] (a v w : ℂ) (h : ratfunc_eval_and_deriv_pair (RingHom.id ℂ) a (elliptic_torsion_conjecture.V.def_height_bounds_and_constructions_4 l congruent_mod_n) v w) :
    (f l).eval a * w ^ 2 = (g l congruent_mod_n).eval v := by
  obtain ⟨p, q, hq, hz, boolean_component_weight, hw⟩ := h
  have zero_character_bounded_denominator : q ≠ 0 := by rintro rfl; simp at hq
  have H := elliptic_torsion_conjecture.V.main_result_72 ℂ l h_last_bound_4 l_ne_one congruent_mod_n
  rw [hz, quotient_rule_via_map p q zero_character_bounded_denominator] at H
  have hqa := algebra_map_polys_to_ratfunc_nonzero zero_character_bounded_denominator
  simp only [g, map_add, map_mul, map_pow, aeval_X, aeval_C] at H
  generalize hP : derivative p * q - p * derivative q = P at H hw
  have H2 : algebraMap ℂ[X] (RatFunc ℂ) (f l * P ^ 2) =
      algebraMap ℂ[X] (RatFunc ℂ) ((p ^ 3 + C (a_le_t_minus_invR_times_J_t_eq_one l) * p ^ 2 * q + C (l - 5 * sum_deriv_f_eval l congruent_mod_n) * p * q ^ 2 +
        C (-4 * a_le_t_minus_invR_times_J_t_eq_one l * sum_deriv_f_eval l congruent_mod_n - 7 * auxiliary_main l congruent_mod_n) * q ^ 3) * q) := by
    simp only [map_mul, map_pow, map_add, map_sub, map_neg, RatFunc.algebraMap_C,
      RatFunc.algebraMap_eq_C] at H ⊢
    field_simp at H
    linear_combination H
  have E := congrArg (Polynomial.eval a) (algebra_map_polys_to_ratfunc_injective H2)
  simp only [eval_mul, eval_pow, eval_add, eval_C] at E
  simp only [Polynomial.eval₂_id] at hq boolean_component_weight hw
  rw [boolean_component_weight, hw]
  simp only [g, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  field_simp
  linear_combination E

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

open Polynomial WeierstrassCurve.Affine elliptic_torsion_conjecture.weierstrass_period_bounds.U elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure elliptic_torsion_conjecture.V.ratfunc_eval_subgroup

theorem utility_lemma_2 : elliptic_torsion_conjecture.weierstrass_period_bounds.U.lattice_inclusion_period_transfer := by
  intro l L L' hf h_reg_cond
  obtain ⟨bound_add_diophantine_approximation_bounds_7, existence_of_differentiable_determinant_function, -⟩ := weierstrass_sigma_additive_surjective l L hf
  obtain ⟨h_last_bound_4, l_ne_one⟩ := l_ne_zero_one l L bound_add_diophantine_approximation_bounds_7 existence_of_differentiable_determinant_function
  have := quotient_finite_when_sublattice l L L' bound_add_diophantine_approximation_bounds_7 existence_of_differentiable_determinant_function h_reg_cond
  have key : ∀ z : ℂ, z ∉ L'.lattice →
      (trace_nilpotency_bound L' (a_le_t_minus_invR_times_J_t_eq_one l)).eval (shifted_weierstrass_p_weierstrass_curve_parametrization L' (a_le_t_minus_invR_times_J_t_eq_one l) z) = (g l (point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l))).eval (shifted_weierstrass_p_weierstrass_curve_parametrization L' (a_le_t_minus_invR_times_J_t_eq_one l) z) := by
    intro z hz
    have ps_eq_z : z ∉ L.lattice := fun h => hz (h_reg_cond h)
    have hSC : ∀ T ∈ point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l), weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z ≠ elliptic_torsion_conjecture.V.quarter_min l ℂ T := by
      intro T hT he
      rw [affine_point_invariance_under_operation] at he
      obtain ⟨w, hw, rfl⟩ := (mem_image_iff_lattice_preimage l L L' bound_add_diophantine_approximation_bounds_7 T).mp hT
      have := (wp_eq_iff_diff_in_lattice l L bound_add_diophantine_approximation_bounds_7 existence_of_differentiable_determinant_function z w).mp he
      exact hz (by have h2 := L'.lattice.add_mem (h_reg_cond this) hw; rwa [sub_add_cancel] at h2)
    obtain ⟨-, v_le_bound_expr⟩ := point_sum_identities l (point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l)) (weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z) hSC
    have hrep := partial_fraction_expansion l (point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l)) (witt_index_inr_inr_inr_inl (weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z))
      (fun T hT => (v_le_bound_expr T hT).1)
    simp only [Algebra.algebraMap_self] at hrep
    have boolean_component_weight := division_polynomial_relation l h_last_bound_4 l_ne_one _ _ _ _ hrep
    have ev := hrep.ratfunc_eval_pair_correct
    have ha := (utility_lemma_3 l L L' hf h_reg_cond).2 z hz
    have hb := utility_lemma l L L' hf h_reg_cond z hz
    rw [← (wp_x_and_y_coordinates l L existence_of_differentiable_determinant_function z ps_eq_z).1, ev.1] at ha
    rw [← (wp_x_and_y_coordinates l L existence_of_differentiable_determinant_function z ps_eq_z).1, ev.2] at hb
    have hy := weierstrass_polynomial_eval_identity L (a_le_t_minus_invR_times_J_t_eq_one l) z ps_eq_z
    rw [hf, ← (wp_x_and_y_coordinates l L existence_of_differentiable_determinant_function z ps_eq_z).1] at hy
    rw [← weierstrass_polynomial_eval_identity L' (a_le_t_minus_invR_times_J_t_eq_one l) z hz, show shifted_weierstrass_p_weierstrass_curve_parametrization L' (a_le_t_minus_invR_times_J_t_eq_one l) z = PeriodPair.weierstrassP L' z - a_le_t_minus_invR_times_J_t_eq_one l / 3 from rfl,
      ha, hb, mul_pow, hy, boolean_component_weight]
  apply Polynomial.funext
  intro t
  obtain ⟨z, hz, hzt⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_sigma_theorem_4 L' (t + a_le_t_minus_invR_times_J_t_eq_one l / 3)
  have e : shifted_weierstrass_p_weierstrass_curve_parametrization L' (a_le_t_minus_invR_times_J_t_eq_one l) z = t := by simp only [shifted_weierstrass_p_weierstrass_curve_parametrization, hzt]; ring
  rw [← e]
  exact key z hz

end elliptic_torsion_conjecture.weierstrass_period_bounds

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure

open Polynomial WeierstrassCurve.Affine elliptic_torsion_conjecture.weierstrass_period_bounds.U

noncomputable section

def lattice_basis_fin_two (L : PeriodPair) : Module.Basis (Fin 2) ℤ L.lattice.toAddSubgroup.toIntSubmodule :=
  L.latticeBasis.map (LinearEquiv.ofEq _ _ (by ext; rfl))

theorem lattice_basis_coeq (L : PeriodPair) (i : Fin 2) : ((lattice_basis_fin_two L i : L.lattice.toAddSubgroup.toIntSubmodule) : ℂ) =
    ![L.ω₁, L.ω₂] i := by
  change ((L.latticeBasis i : L.lattice) : ℂ) = _
  fin_cases i <;> simp

theorem lattice_repr_linear_combination (L : PeriodPair) (a b : ℤ)
    (h : (a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂ ∈ L.lattice.toAddSubgroup.toIntSubmodule) :
    (lattice_basis_fin_two L).repr ⟨(a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂, h⟩ = Finsupp.single 0 a + Finsupp.single 1 b := by
  have e : (⟨(a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂, h⟩ : L.lattice.toAddSubgroup.toIntSubmodule) =
      a • lattice_basis_fin_two L 0 + b • lattice_basis_fin_two L 1 := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_smul, lattice_basis_coeq, zsmul_eq_mul]
    simp
  rw [e, map_add, map_zsmul, map_zsmul, Module.Basis.repr_self, Module.Basis.repr_self]
  simp [Finsupp.smul_single]

theorem basis_change_determinant (l : ℂ) (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ) (hf : trace_nilpotency_bound L (a_le_t_minus_invR_times_J_t_eq_one l) = f l)
    (h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂)
    (h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂) :
    elliptic_torsion_conjecture.prime_exponent_existence l (point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l)) = M.det.natAbs := by
  obtain ⟨bound_add_diophantine_approximation_bounds_7, existence_of_differentiable_determinant_function, -⟩ := weierstrass_sigma_additive_surjective l L hf
  have hm0 : L.ω₁ ∈ L'.lattice := by rw [h0]; exact PeriodPair.mem_lattice.mpr ⟨M 0 0, M 0 1, rfl⟩
  have hm1 : L.ω₂ ∈ L'.lattice := by rw [h1]; exact PeriodPair.mem_lattice.mpr ⟨M 1 0, M 1 1, rfl⟩
  have h_reg_cond : L.lattice ≤ L'.lattice := by
    show Submodule.span ℤ {L.ω₁, L.ω₂} ≤ L'.lattice
    rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hm0
    · exact hm1
  set φ : L'.lattice.toAddSubgroup →+ (augmented_label l).toAffine.Point :=
    (wp_add_monoid_hom l L bound_add_diophantine_approximation_bounds_7).comp L'.lattice.toAddSubgroup.subtype with hφ
  have hrange : point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) = φ.range := by
    rw [image_eq_lattice_map l L L' bound_add_diophantine_approximation_bounds_7, hφ, AddMonoidHom.range_comp, AddSubgroup.range_subtype]
  have additive_surjective_kernel_lattice : φ.ker = L.lattice.toAddSubgroup.addSubgroupOf L'.lattice.toAddSubgroup := by
    ext x
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, hφ, AddMonoidHom.comp_apply,
      AddSubgroup.coe_subtype, wp_add_monoid_hom, AddMonoidHom.mk'_apply, existence_of_differentiable_determinant_function]
    rfl
  show Nat.card (point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l)) = _
  rw [hrange, ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv, additive_surjective_kernel_lattice]
  have H := AddSubgroup.relIndex_eq_natAbs_det L.lattice.toAddSubgroup L'.lattice.toAddSubgroup
    (fun x hx => h_reg_cond hx) (lattice_basis_fin_two L) (lattice_basis_fin_two L')
  rw [AddSubgroup.relIndex, AddSubgroup.index] at H
  rw [H]
  congr 1
  have v0 : (⟨((lattice_basis_fin_two L 0 : L.lattice.toAddSubgroup.toIntSubmodule) : ℂ), h_reg_cond (lattice_basis_fin_two L 0).2⟩ :
      L'.lattice.toAddSubgroup.toIntSubmodule) =
      ⟨(M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂, by rw [← h0]; exact hm0⟩ :=
    Subtype.ext (by rw [lattice_basis_coeq]; simp [h0])
  have v1 : (⟨((lattice_basis_fin_two L 1 : L.lattice.toAddSubgroup.toIntSubmodule) : ℂ), h_reg_cond (lattice_basis_fin_two L 1).2⟩ :
      L'.lattice.toAddSubgroup.toIntSubmodule) =
      ⟨(M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂, by rw [← h1]; exact hm1⟩ :=
    Subtype.ext (by rw [lattice_basis_coeq]; simp [h1])
  rw [Module.Basis.det_apply, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply]
  erw [v0, v1]
  rw [lattice_repr_linear_combination, lattice_repr_linear_combination]
  simp
  ring

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

theorem universe_satisfies_determinant_period_ratio : elliptic_torsion_conjecture.weierstrass_period_bounds.U.determinant_period_ratio := by
  intro l L L' M hf h0 h1
  exact period_pair_lattice_structure.basis_change_determinant l L L' M hf h0 h1

theorem universe_satisfies_unified_hypotheses_bundle : elliptic_torsion_conjecture.weierstrass_period_bounds.U.submonoid_of_integrality :=
  ⟨utility_lemma_3, utility_lemma, utility_lemma_2, universe_satisfies_determinant_period_ratio, primitive_period_matrix_property⟩

end elliptic_torsion_conjecture.weierstrass_period_bounds
