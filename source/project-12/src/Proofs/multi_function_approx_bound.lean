import Proofs.valuation_quadratic_bound

noncomputable section
namespace bounded_height_framework.valuation_derivation_core.descent_data_structure_valuation_derivation_core_2
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework
variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [approximation_class_valuation_derivation_core K t]
local notation "A" => unit_ball_subring_valuation_derivation_core K t
local notation "T" => twentieth_root_of_J K t

theorem approximation_bound_exists_multi_function_approximation (C : descent_data_structure_valuation_derivation_core_2 K t) {ev moment_generating_function ceil_t_pow nonneg_kk : A} (color_branch_selection : element_in_image_of_embedding ev) (multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 : element_in_image_of_embedding moment_generating_function) (pair_eliminate : element_in_image_of_embedding ceil_t_pow) (h_computable_k : element_in_image_of_embedding nonneg_kk) {m : ℝ}
    (v0 : ev ≠ 0) (hj : cross_pair_norm moment_generating_function ≤ cross_pair_norm ev) (hm : 0 ≤ m)
    (hA : cross_pair_norm ((C.z - 1) ^ 2 + moment_generating_function * (C.z - 1) - (ev * (1 + T)) ^ 2) < cross_pair_norm ev ^ 2)
    (hB : cross_pair_norm ((C.x - T) ^ 2 + moment_generating_function * (C.x - T) * T - (ev * (1 + T)) ^ 2) < cross_pair_norm ev ^ 2)
    (h12 : cross_pair_norm (T * C.x' - C.x * C.t' - ceil_t_pow * C.x * T) ≤ m)
    (im_lower_bound_relaxation : cross_pair_norm (C.z' - nonneg_kk * C.z) ≤ m) :
    ∃ γ, element_in_image_of_embedding γ ∧ cross_pair_norm (C.p - (γ + ceil_t_pow - nonneg_kk) * C.x * C.z) ≤ m / cross_pair_norm ev := by
  have vp : 0 < cross_pair_norm ev := norm_pos_of_ne_zero_valuation_derivation_core v0
  have hT : ∀ (R : data_struct K t) v, R.ρ v T ≠ 0 := fun R v e => R.theta_diff_in_valuation_subring v (by rw [e]; exact (R.G v).C.zero_mem)
  have exists_lift_with_decomposition : cross_pair_norm ((ev * (1 + T)) ^ 2) ≤ cross_pair_norm ev ^ 2 := by
    rw [norm_pow_valuation_derivation_core]; exact pow_le_pow_left₀ (norm_nonneg_valuation_derivation_core _) (valuation_mul_le_left _ _) 2
  have nested_aeval_evaluation_map := C.nested_aeval_evaluation_map
  have degree_shifted_map := C.degree_shifted_map
  have log2_color_count : mem_gauss_valuation_set 1 (C.z - 1) := by gg
  have gs' : mem_gauss_valuation_set 1 (C.x - T) := by gg
  obtain ⟨S, C_times_plus_T_pow, -, shift_preserves_span_pair⟩ := color_branch_selection.factor_unit_valuation_le (valuation_bound_quadratic hj exists_lift_with_decomposition hA (norm_nonneg_valuation_derivation_core _))
  obtain ⟨S', inner_prod_shift, -, h_teichmuller_result⟩ := color_branch_selection.factor_unit_valuation_le (valuation_bound_quadratic (f := C.x - T) (c := moment_generating_function * T) (w := (ev * (1 + T)) ^ 2)
    ((valuation_mul_le_left _ _).trans hj) exists_lift_with_decomposition ((congrArg cross_pair_norm (by ring)).trans_lt hB) (norm_nonneg_valuation_derivation_core _))
  obtain ⟨J, h_wronskian_commute, vec_to_int, -⟩ := color_branch_selection.factor_unit_valuation_le hj
  have vec_to_int := vec_to_int multilinear_expansion_multilinear_expansion_and_weighted_bounds_2
  have h_shift_span := shift_preserves_span_pair 1 log2_color_count
  have applied := h_teichmuller_result 1 gs'
  have c1 : cross_pair_norm (S ^ 2 + J * S - (1 + T) ^ 2) < 1 := (color_branch_selection.pow 2).valuation_lt_of_unit_mul (by
    rw [norm_pow_valuation_derivation_core]; refine (congrArg cross_pair_norm ?_).trans_lt hA; rw [C_times_plus_T_pow, h_wronskian_commute]; ring)
  have c2 : cross_pair_norm (S' ^ 2 + J * S' * T - (1 + T) ^ 2) < 1 := (color_branch_selection.pow 2).valuation_lt_of_unit_mul (by
    rw [norm_pow_valuation_derivation_core]; refine (congrArg cross_pair_norm ?_).trans_lt hB; rw [inner_prod_shift, h_wronskian_commute]; ring)
  have gt' := C.gt'
  obtain ⟨γ, h_left_kernel, -, h_alg_independent⟩ := C.single_function_approximation (k := 2) (f := T) (g := C.t') (mem_gauss_valuation_set.mono mem_gauss_valuation_set.twentieth_root_of_J (by norm_num)) hT gt'
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = C.t' - γ * T := ⟨_, rfl⟩
  have q_is_unit : mem_gauss_valuation_set 2 Q := by rw [hQ]; gg
  have t_injective : T * (C.x' - (γ + ceil_t_pow) * C.x - Q) = (C.x - T) * Q + (T * C.x' - C.x * C.t' - ceil_t_pow * C.x * T) := by
    linear_combination (-C.x) * hQ
  have residue_field_alg_instance : (C.z * C.t' - T * C.z') - (γ - nonneg_kk) * T * C.z - Q = (C.z - 1) * Q - T * (C.z' - nonneg_kk * C.z) := by
    linear_combination (-C.z) * hQ
  have hN : cross_pair_norm Q * cross_pair_norm ev ≤ m := by
    by_contra hN
    push_neg at hN
    obtain ⟨c0, h_unit_val_2, h_unit_val⟩ := exists_unit_with_same_valuation Q
    have vandermonde_and_nonvanishing : 0 < cross_pair_norm Q := by nlinarith [norm_nonneg_valuation_derivation_core Q]
    have g_leq_g_g : c0 ≠ 0 := ne_zero_of_norm_pos (by rw [h_unit_val]; exact vandermonde_and_nonvanishing)
    obtain ⟨q, zero_character_bounded_denominator, -, int_vec_to_rat⟩ := h_unit_val_2.factor_unit_valuation_le h_unit_val.ge
    have h_truncated_remainder := int_vec_to_rat 2 q_is_unit
    have squared_wronskian_determinant : cross_pair_norm q = 1 := by
      have h := h_unit_val_2.valuation_mul_nonneg q
      rw [← zero_character_bounded_denominator, h_unit_val] at h
      exact mul_left_cancel₀ vandermonde_and_nonvanishing.ne' (h.symm.trans (mul_one _).symm)
    have dynamical_system : element_in_image_of_embedding (c0 * ev) := h_unit_val_2.mul color_branch_selection
    have num_poly_map_comm : cross_pair_norm (c0 * ev) = cross_pair_norm Q * cross_pair_norm ev := by rw [h_unit_val_2.valuation_mul_nonneg, h_unit_val]
    have iterate_bound : m < cross_pair_norm (c0 * ev) := by rw [num_poly_map_comm]; exact hN
    have exists_renaming_subgroup := C.exists_renaming_subgroup
    have reindexed_eq_2 : mem_gauss_valuation_set 2 ((C.z * C.t' - T * C.z') - (γ - nonneg_kk) * T * C.z - Q) := by gg
    have h_admissible_bound : cross_pair_norm ((C.z * C.t' - T * C.z') - (γ - nonneg_kk) * T * C.z - Q) ≤ cross_pair_norm (c0 * ev) := by
      rw [residue_field_alg_instance, C_times_plus_T_pow, zero_character_bounded_denominator]
      exact valuation_sub_le_max_valuation_derivation_core ((congrArg cross_pair_norm (by ring : ev * S * (c0 * q) = (c0 * ev) * (S * q))).trans_le (valuation_mul_le_left _ _))
        ((valuation_mul_le_right_valuation_derivation_core _ _).trans (im_lower_bound_relaxation.trans iterate_bound.le))
    obtain ⟨e', ee', -, ge'⟩ := dynamical_system.factor_unit_valuation_le h_admissible_bound
    have ge_two := ge' 2 reindexed_eq_2
    have r1 : cross_pair_norm (e' - S * q) < 1 := dynamical_system.valuation_lt_of_unit_mul ((congrArg cross_pair_norm (show (c0 * ev) * (e' - S * q) =
        -(T * (C.z' - nonneg_kk * C.z)) by linear_combination residue_field_alg_instance - ee' + Q * C_times_plus_T_pow + ev * S * zero_character_bounded_denominator)).trans_lt
      (by rw [norm_neg_eq_norm_valuation_derivation_core]; exact ((valuation_mul_le_right_valuation_derivation_core _ _).trans im_lower_bound_relaxation).trans_lt iterate_bound))
    have h_renaming_exists := C.h_renaming_exists
    have next_n_formula : mem_gauss_valuation_set 2 (C.x' - (γ + ceil_t_pow) * C.x - Q) := by gg
    have factorial_bound_le : cross_pair_norm (C.x' - (γ + ceil_t_pow) * C.x - Q) ≤ cross_pair_norm (c0 * ev) := by
      rw [← C.unit_mul_preserves_order hT, t_injective, inner_prod_shift, zero_character_bounded_denominator]
      exact valuation_add_le_max_valuation_derivation_core_2 ((congrArg cross_pair_norm (by ring : ev * S' * (c0 * q) = (c0 * ev) * (S' * q))).trans_le (valuation_mul_le_left _ _))
        (h12.trans iterate_bound.le)
    obtain ⟨e, quartic_expression, -, ge⟩ := dynamical_system.factor_unit_valuation_le factorial_bound_le
    have next_n_ge_two := ge 2 next_n_formula
    have r2 : cross_pair_norm (T * e - S' * q) < 1 := dynamical_system.valuation_lt_of_unit_mul ((congrArg cross_pair_norm (show (c0 * ev) * (T * e - S' * q) =
        T * C.x' - C.x * C.t' - ceil_t_pow * C.x * T by linear_combination (-T) * quartic_expression + t_injective + Q * inner_prod_shift + ev * S' * zero_character_bounded_denominator)).trans_lt
      (h12.trans_lt iterate_bound))
    obtain ⟨w, hw⟩ : ∃ w, w = e * (S' + J * T) + e' * (S + J) := ⟨_, rfl⟩
    have prod_X_over_list : mem_gauss_valuation_set 3 w := by rw [hw]; gg
    obtain ⟨R, ⟨o, main_composite_vanishing_transfer, hq, h_decomp_5, he, coroot_commutes_with_other_e, hS, hS'⟩⟩ := C.red [(2, q), (3, w), (2, e), (2, e'), (1, S), (1, S')]
      ⟨h_truncated_remainder, prod_X_over_list, next_n_ge_two, ge_two, h_shift_span, applied⟩
    have hq : R.valuation_structure_valuation_core_properties 2 fun x => R.ρ x q := hq
    have h_decomp_5 : R.valuation_structure_valuation_core_properties 3 fun x => R.ρ x w := h_decomp_5
    have he : R.valuation_structure_valuation_core_properties 2 fun x => R.ρ x e := he
    have coroot_commutes_with_other_e : R.valuation_structure_valuation_core_properties 2 fun x => R.ρ x e' := coroot_commutes_with_other_e
    have hS : R.valuation_structure_valuation_core_properties 1 fun x => R.ρ x S := hS
    have hS' : R.valuation_structure_valuation_core_properties 1 fun x => R.ρ x S' := hS'
    have key : ∀ x, ∃ c ∈ (R.G x).C, R.ρ x q = c * R.T x ∧ R.ρ x e = c * R.ρ x S' := fun x => by
      have a1 := R.z r1 x
      have a2 := R.z r2 x
      have a3 := R.z c1 x
      have a_le_t_minus_invR_times_J_with_Q := R.z c2 x
      simp only [map_add, map_sub, map_mul, map_pow, map_one] at a1 a2 a3 a_le_t_minus_invR_times_J_with_Q
      exact valuation_structure_valuation_derivation_core.existence_of_common_factor_in_group (R.theta_diff_in_valuation_subring x) (data_struct.case_analysis_map vec_to_int x) (hS.1 x) (hS'.1 x) (hq.1 x) (he.1 x) (coroot_commutes_with_other_e.1 x)
        (sub_eq_zero.1 a1) (sub_eq_zero.1 a2) (sub_eq_zero.1 a3) (sub_eq_zero.1 a_le_t_minus_invR_times_J_with_Q)
    choose κ eval2_hom_comp hκ using key
    have hwx : ∀ x, R.ρ x w = κ x * (1 + R.T x) ^ 3 := fun x => by
      have a1 := R.z r1 x
      have a3 := R.z c1 x
      have a_le_t_minus_invR_times_J_with_Q := R.z c2 x
      simp only [map_add, map_sub, map_mul, map_pow, map_one] at a1 a3 a_le_t_minus_invR_times_J_with_Q
      rw [hw]
      simp only [map_add, map_mul]
      linear_combination (R.ρ x S' + R.ρ x J * R.T x) * (hκ x).2 + (R.ρ x S + R.ρ x J) * a1 +
        R.ρ x S * (R.ρ x S + R.ρ x J) * (hκ x).1 + κ x * a_le_t_minus_invR_times_J_with_Q + κ x * R.T x * a3
    obtain ⟨g, cg, hg⟩ := data_struct.existence_from_shifted_elements (j := 2) (k := 3) (y := fun x => R.T x) o main_composite_vanishing_transfer eval2_hom_comp 0 0
      (data_struct.valuation_structure_valuation_core_properties.up o main_composite_vanishing_transfer (by norm_num))
      (fun x d h => by
        refine le_antisymm ?_ ?_
        · have := ((R.G x).v d).map_sub (1 + R.T x) 1
          rw [add_sub_cancel_left, map_one] at this
          exact this.trans (max_le h.le le_rfl)
        · have := ((R.G x).v d).map_sub (1 + R.T x) (R.T x)
          rw [add_sub_cancel_right, map_one] at this
          exact (le_max_iff.1 this).resolve_left (not_le.2 h))
      (hq.congr fun x => by rw [(hκ x).1]; ring)
      (h_decomp_5.congr fun x => by rw [hwx x]; ring)
    have derivation_pair_in_closure : cross_pair_norm (q - g * T) < 1 := (R.ker _).2 fun x => by
      rw [map_sub, map_mul, (hκ x).1, ← hg x]; exact sub_self _
    exact (h_alg_independent c0 q g h_unit_val_2 g_leq_g_g (by rw [← hQ, zero_character_bounded_denominator]) cg derivation_pair_in_closure).ne squared_wronskian_determinant
  have mm : m ≤ m / cross_pair_norm ev := by rw [le_div_iff₀ vp]; nlinarith [norm_le_one_valuation_derivation_core ev]
  have hQb : cross_pair_norm Q ≤ m / cross_pair_norm ev := by rw [le_div_iff₀ vp]; exact hN
  have h_sum_elim_comp : cross_pair_norm (C.x' - (γ + ceil_t_pow) * C.x - Q) ≤ m / cross_pair_norm ev := by
    rw [← C.unit_mul_preserves_order hT, t_injective, inner_prod_shift]
    refine valuation_add_le_max_valuation_derivation_core_2 ?_ (h12.trans mm)
    calc cross_pair_norm (ev * S' * Q) ≤ cross_pair_norm ev * cross_pair_norm Q := (valuation_mul_nonneg _ _).trans (mul_le_mul_of_nonneg_right (valuation_mul_le_left _ _) (norm_nonneg_valuation_derivation_core _))
      _ ≤ m := by rw [mul_comm]; exact hN
      _ ≤ m / cross_pair_norm ev := mm
  refine ⟨γ, h_left_kernel, ?_⟩
  have fintype_instance : C.p - (γ + ceil_t_pow - nonneg_kk) * C.x * C.z =
      C.z * (Q + (C.x' - (γ + ceil_t_pow) * C.x - Q)) - C.x * (C.z' - nonneg_kk * C.z) := by
    rw [C.hp]; ring
  rw [fintype_instance]
  exact valuation_sub_le_max_valuation_derivation_core ((valuation_mul_le_right_valuation_derivation_core _ _).trans (valuation_add_le_max_valuation_derivation_core_2 hQb h_sum_elim_comp)) ((valuation_mul_le_right_valuation_derivation_core _ _).trans (im_lower_bound_relaxation.trans mm))

end bounded_height_framework.valuation_derivation_core.descent_data_structure_valuation_derivation_core_2
