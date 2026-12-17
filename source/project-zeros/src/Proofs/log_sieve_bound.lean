module

public import Proofs.node_poly_submodule_lift
public import Proofs.taylor_companion_matrix_2
public import Proofs.node_polynomial_taylor
public import Proofs.submodule_map_preimage
public import Proofs.submodule_coloring_predicate
public import Proofs.entropy_degree_bounds
public import Proofs.pi_map_submodule_rank
public import Proofs.submodule_relation_props
public import Proofs.submodule_lattice_operations_2
public import Proofs.matrix_vector_submodule_actions

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

namespace pullback_submodule_and_distance_bounds

theorem log_four_H_le_two_log_two_H {H : ℕ} (hH : 1 ≤ H) :
    Real.log (4 * H) ≤ 2 * Real.log (2 * H) := by
  have h_apply_3 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  rw [← Real.log_rpow (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  push_cast
  nlinarith

theorem log_four_H_pow_n_bound {H : ℕ} (hH : 1 ≤ H) (n : ℕ) :
    Real.log (((4 * H) ^ n : ℕ) : ℝ) ≤ n * (2 * Real.log (2 * H)) := by
  rw [Nat.cast_pow, Real.log_pow]
  push_cast
  exact mul_le_mul_of_nonneg_left (log_four_H_le_two_log_two_H hH) (Nat.cast_nonneg n)

theorem difference_lipschitz : ∃ C : ℝ, ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (d : entropy_structure A) (k : ℕ) (node : Fin k → ℤ) (H b : ℕ)
    (U u_sub : Fin k → Fin (2 * b) → A.M.Sub Unit),
    Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → 1 ≤ b →
    (∀ v, Monotone (U v)) → (∀ v, Monotone (u_sub v)) → (∀ v m, u_sub v m ≤ U v m) →
    (∀ v m, A.sub_module_closure_inductive (U v m)) → (∀ v m, A.sub_module_closure_inductive (u_sub v m)) →
      |degree_drop node d b (sub_module_lift U) - degree_drop node d b (sub_module_lift u_sub)| ≤
        (finite_strict_complete_distance.is_pow_of_succ (sub_module_lift U) - finite_strict_complete_distance.is_pow_of_succ (sub_module_lift u_sub)) * (C * k * b * Real.log (2 * H)) +
          C * entropy_bound_m (6 * k * b) := by
  refine ⟨40, ?_⟩
  intro A d k node H b U u_sub hinj hH hn _hb hU hU'' hle hW h_witness_cover
  classical
  have place_val_bound : A.sub_module_closure_inductive (sub_module_lift U) := matroid_structure_entropy_decomposition_determinant_3.sub_preserves fun v => matroid_structure_entropy_decomposition_determinant_3.fintype_submodule_property fun m => hW v m
  have h_submodule_closure_2 : A.sub_module_closure_inductive (sub_module_lift u_sub) := matroid_structure_entropy_decomposition_determinant_3.sub_preserves fun v => matroid_structure_entropy_decomposition_determinant_3.fintype_submodule_property fun m => h_witness_cover v m
  have h_approx_bound_17 : sub_module_lift u_sub ≤ sub_module_lift U := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_supr_monotone fun v => matrix_step_filtration_foundations.pi_map_mono fun m => hle v m
  obtain ⟨prime_lift, h_quad_relation⟩ := pullback_map_inverse node hinj b hU
  obtain ⟨h_pullback_inverse, h_pullback⟩ := pullback_map_inverse node hinj b hU''
  have h_gamma_norm_eq : A.sub_module_closure_inductive (pull node b (sub_module_lift U)) := matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_preimage _ place_val_bound
  have sub_module_closure : A.sub_module_closure_inductive (pull node b (sub_module_lift u_sub)) := matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_preimage _ h_submodule_closure_2
  have partial_sum_bound : pull node b (sub_module_lift u_sub) ≤ pull node b (sub_module_lift U) := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono _ h_approx_bound_17
  have scalar_point_eq_zero : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ (polynomial_growth_closure node b)) (((4 * H) ^ (20 * k * b) : ℕ) : ℝ) := by
    intro x y
    have h := second_matrix_entry_bound node hH hn b x y
    simp only [matrix_map_int_to_ring, Matrix.map_apply, Rat.cast_intCast]
    exact_mod_cast h
  have h_meet_step : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ (taylor_coefficient_matrix node b)) (((4 * H) ^ (6 * k * b) : ℕ) : ℝ) := by
    intro x y
    have h := first_matrix_entry_bound node hH hn b x y
    simp only [matrix_map_int_to_ring, Matrix.map_apply, Rat.cast_intCast]
    exact_mod_cast h
  have one_le_pow_5 : 1 ≤ (4 * H) ^ (20 * k * b) := Nat.one_le_pow _ _ (by omega)
  have one_le_pow_7 : 1 ≤ (4 * H) ^ (6 * k * b) := Nat.one_le_pow _ _ (by omega)
  have rel_definable := additive_combinatorics_sieve.degree_difference_under_injective_map d place_val_bound h_submodule_closure_2 h_approx_bound_17 (polynomial_growth_closure node b) (second_matrix_mulvec_injective node hinj b) one_le_pow_5 scalar_point_eq_zero
  have degree_diff := additive_combinatorics_sieve.degree_difference_under_injective_map d h_gamma_norm_eq sub_module_closure partial_sum_bound (taylor_coefficient_matrix node b) (first_matrix_mulvec_injective node hinj b) one_le_pow_7 h_meet_step
  have fintype_instance : matroid_structure_entropy_decomposition_determinant_3.g_S_bound (polynomial_growth_closure node b) (sub_module_lift U) = pull node b (sub_module_lift U) := prime_lift
  have h_mapped_sub_eq_pull : matroid_structure_entropy_decomposition_determinant_3.g_S_bound (polynomial_growth_closure node b) (sub_module_lift u_sub) = pull node b (sub_module_lift u_sub) := h_pullback_inverse
  have t_injective : matroid_structure_entropy_decomposition_determinant_3.g_S_bound (taylor_coefficient_matrix node b) (pull node b (sub_module_lift U)) = sub_module_lift U := h_quad_relation
  have mapped_sub_eq_2 : matroid_structure_entropy_decomposition_determinant_3.g_S_bound (taylor_coefficient_matrix node b) (pull node b (sub_module_lift u_sub)) = sub_module_lift u_sub := h_pullback
  rw [fintype_instance, h_mapped_sub_eq_pull] at rel_definable
  rw [t_injective, mapped_sub_eq_2] at degree_diff
  have log_cubed_bound_eq : finite_strict_complete_distance.is_pow_of_succ (pull node b (sub_module_lift U)) = finite_strict_complete_distance.is_pow_of_succ (sub_module_lift U) := by
    rw [← matrix_word_quotient_entropy.height_preimage_invariant (first_matrix_mulvec_injective node hinj b), t_injective]
  have log_cubed_invariant_3 : finite_strict_complete_distance.is_pow_of_succ (pull node b (sub_module_lift u_sub)) = finite_strict_complete_distance.is_pow_of_succ (sub_module_lift u_sub) := by
    rw [← matrix_word_quotient_entropy.height_preimage_invariant (first_matrix_mulvec_injective node hinj b), mapped_sub_eq_2]
  rw [log_cubed_bound_eq, log_cubed_invariant_3] at degree_diff
  have hcard : Fintype.card (Fin (2 * b) × Fin k) + 2 * Fintype.card (Fin (2 * b) × Fin k) = 6 * k * b := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hcard] at rel_definable degree_diff
  have hD : 0 ≤ finite_strict_complete_distance.is_pow_of_succ (sub_module_lift U) - finite_strict_complete_distance.is_pow_of_succ (sub_module_lift u_sub) := sub_nonneg.2 (finite_strict_complete_distance.rank_monotone_in_naturals h_approx_bound_17)
  have hM : 0 ≤ entropy_bound_m (6 * k * b) := nonneg_entropy_decomposition_determinant_5 _
  have hL : 0 ≤ Real.log (2 * H) := by
    have : (1 : ℝ) ≤ 2 * H := by
      have : (1 : ℝ) ≤ H := by exact_mod_cast hH
      linarith
    exact Real.log_nonneg this
  have linear_poly_t := log_four_H_pow_n_bound hH (20 * k * b)
  have h_lattice_le_t := log_four_H_pow_n_bound hH (6 * k * b)
  have diophantine_approximation_property_holds_integral_extension_auto : (0 : ℝ) ≤ (k : ℝ) * b := by positivity
  have conditional_selector : (finite_strict_complete_distance.is_pow_of_succ (sub_module_lift U) - finite_strict_complete_distance.is_pow_of_succ (sub_module_lift u_sub)) * Real.log (((4 * H) ^ (20 * k * b) : ℕ) : ℝ) ≤
      (finite_strict_complete_distance.is_pow_of_succ (sub_module_lift U) - finite_strict_complete_distance.is_pow_of_succ (sub_module_lift u_sub)) * (40 * k * b * Real.log (2 * H)) := by
    refine mul_le_mul_of_nonneg_left (linear_poly_t.trans_eq ?_) hD
    push_cast
    ring
  have block_count_from_fintype : (finite_strict_complete_distance.is_pow_of_succ (sub_module_lift U) - finite_strict_complete_distance.is_pow_of_succ (sub_module_lift u_sub)) * Real.log (((4 * H) ^ (6 * k * b) : ℕ) : ℝ) ≤
      (finite_strict_complete_distance.is_pow_of_succ (sub_module_lift U) - finite_strict_complete_distance.is_pow_of_succ (sub_module_lift u_sub)) * (40 * k * b * Real.log (2 * H)) := by
    refine mul_le_mul_of_nonneg_left (h_lattice_le_t.trans ?_) hD
    push_cast
    nlinarith [mul_nonneg diophantine_approximation_property_holds_integral_extension_auto hL]
  unfold degree_drop
  rw [abs_le]
  constructor <;> nlinarith

end pullback_submodule_and_distance_bounds

end spectral_character_approximation.arithmetic_geometry_heights
