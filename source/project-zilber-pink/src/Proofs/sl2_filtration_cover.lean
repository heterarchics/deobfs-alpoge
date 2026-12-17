module

public import Proofs.sl2_filtered_module
public import Proofs.module_map_filtration_bounds
import Proofs.indexed_submodule_torsion
import Proofs.supremum_tower_bounds
import Proofs.lifted_idempotent_filtration
import Proofs.sl2_cocycle_unitary

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations Matrix
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K}

omit [Infinite K] in
theorem filtered_module_structure.exists_extension_of_S (S : filtered_module_structure M) : ∃ S' : sl2f_structure M, S'.tofiltered_module_structure = S := by
  obtain ⟨ρ, hu, boolean_component_weight, hd⟩ := S.tov_nonempty
  exact ⟨⟨S, ρ, fun α => congrArg Units.val (hu α), fun β => congrArg Units.val (boolean_component_weight β),
    fun t => congrArg Units.val (hd t)⟩, rfl⟩

theorem filtered_module_structure.bounded_open_cover_existence (S : filtered_module_structure M) {ε : ℝ} (hε : 0 < ε) : ∃ (O : M.Sub Unit) (n : ℕ),
    S.filter_structure_shift_lift_convexity O ∧ finite_strict_complete_distance.theta_log_map O ≤ ε ∧ S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup n ≤ O ∧ S.toorthogonal_decomposition_probabilistic_independence_bounds.lower_tail_sup (-n) ≤ O := by
  obtain ⟨N, hN⟩ := S.tends_to_zero_torus_unit_group_action hε
  exact ⟨S.computable_list_tail N, N, S.is_nonneg N, hN, S.tower_le_torus_unit_group_action_3 N, S.tower_neg_le_torus_unit_group_action_3 N⟩

namespace sl2f_structure
variable (S : sl2f_structure M)
omit [Infinite K]

private theorem rho_positive_part_identity (α : K) : S.ρ (special_linear_group_lower_triangular α) = S.psi_alpha α := Units.ext (S.h_rho_lower_tri α)
private theorem rho_negative_part_identity (β : K) : S.ρ (upper_unipotent_probabilistic_independence_bounds β) = S.abs_ev β := Units.ext (S.upper_unipotent_action_eq β)
private theorem unit_fixes_base_vector {u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ} (h : u • S.toorthogonal_decomposition_probabilistic_independence_bounds.w₀ = S.toorthogonal_decomposition_probabilistic_independence_bounds.w₀) :
    unit_action_on_F u S.toorthogonal_decomposition_probabilistic_independence_bounds.p_in_weight_set = S.toorthogonal_decomposition_probabilistic_independence_bounds.p_in_weight_set := stab_implies_fixed_probabilistic_independence_bounds_4 fun a => (congrFun h ⌈a - 1 / 2⌉).le

theorem stab_under_special_linear_action {T : M.Sub Unit} (h : S.filter_structure_shift_lift_convexity T) (g : SpecialLinearGroup (Fin 2) K) :
    Stab (S.ρ g).1 T := by
  refine (Subgroup.closure_induction (p := fun x _ => Stab (S.ρ x).1 T ∧ Stab (S.ρ x⁻¹).1 T)
    ?_ (by simp [Stab.one_2]) (fun x y _ _ hx hy => ?_) (fun x _ hx => ?_)
    (sl2_generated_by_elementary_over_local_ring_probabilistic_independence_bounds_3 (A := K) ▸ Subgroup.mem_top g)).1
  · rintro _ (⟨α, rfl⟩ | ⟨α, rfl⟩) <;>
      simp only [map_inv, rho_positive_part_identity, rho_negative_part_identity, filtered_module_structure.psi_alpha, filtered_module_structure.abs_ev, ← quantum_group_data.h_neg_alpha_inverse]
    exacts [⟨h.stab_u_of α, h.stab_u_of (-α)⟩, ⟨h.stab_v_of α, h.stab_v_of (-α)⟩]
  · simpa only [_root_.mul_inv_rev, map_mul] using ⟨hx.1.mul hy.1, hy.2.mul hx.2⟩
  · simpa only [inv_inv] using hx.symm

theorem map_zero_is : S.sl2f_apply_one_point (0 : K) = S.toorthogonal_decomposition_probabilistic_independence_bounds.p_in_weight_set :=
  (congrArg (unit_action_on_F · _) (S.rho_positive_part_identity 0)).trans (S.unit_fixes_base_vector (S.upper_unipotent_zero_is_identity _))

theorem map_infinity_is_wprime : S.sl2f_apply_one_point OnePoint.infty = S.toorthogonal_decomposition_probabilistic_independence_bounds.w' := step_function_structure_entropy_decomposition_determinant.ext (funext fun a => by
  rw [sl2f_apply_one_point, equiv_step_commutes, infinity_cocycle_value]
  simp only [weyl_element, map_mul, rho_positive_part_identity, rho_negative_part_identity]
  exact congrFun (S.w_maps_w0_to_w1 one_ne_zero) _)

theorem step_at_one_formula (a : ℝ) : (S.sl2f_apply_one_point (1 : K)).step a = (S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup ⌈a - 1 / 2⌉).sub_map_by_endomorphism (S.u 1) := by
  rw [sl2f_apply_one_point, equiv_step_commutes]; exact congrArg (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism · _) (S.h_rho_lower_tri 1)

theorem rho_action_on (g : SpecialLinearGroup (Fin 2) K) :
    unit_action_on_F (S.ρ g) S.toorthogonal_decomposition_probabilistic_independence_bounds.p_in_weight_set = S.sl2f_apply_one_point (growth_factor_growth_sequence_moments (g 0 0) (g 1 0)) := by
  obtain ⟨t, β, hb⟩ := sl2_upper_triangular_decomposition_probabilistic_independence_bounds_3 _ (cocycle_lower_left_vanishes g)
  have hd : S.ρ (diag_embed_units t) = S.toorthogonal_decomposition_probabilistic_independence_bounds.tor (fun i => -2 * i - 1) t := Units.ext (S.diag_unit_action t)
  conv_lhs => rw [← mul_inv_cancel_left (sl2f_of_one_point (growth_factor_growth_sequence_moments (g 0 0) (g 1 0))) g, map_mul, equiv_mul_compat]
  rw [S.unit_fixes_base_vector (by rw [hb, map_mul, mul_smul, rho_negative_part_identity, S.upper_unipotent_fixes_base_vector, hd, orthogonal_decomposition_probabilistic_independence_bounds.tor_fixes_w0_filtration_shift_and_stabilization_3]), sl2f_apply_one_point]

private theorem pair_sum_bound {s s' : OnePoint K} (h : s ≠ s') : ∃ g : SpecialLinearGroup (Fin 2) K,
    S.sl2f_apply_one_point s = unit_action_on_F (S.ρ g) S.toorthogonal_decomposition_probabilistic_independence_bounds.p_in_weight_set ∧ S.sl2f_apply_one_point s' = unit_action_on_F (S.ρ g) S.toorthogonal_decomposition_probabilistic_independence_bounds.w' := by
  obtain ⟨g, hs, hs'⟩ := sl2_transitivity_on_points h
  refine ⟨g, by rw [rho_action_on, hs], ?_⟩
  let g' : SpecialLinearGroup (Fin 2) K := g * sl2f_of_one_point OnePoint.infty
  have e : growth_factor_growth_sequence_moments (g' 0 0) (g' 1 0) = s' := by
    rw [← hs']; congr 1 <;> simp [g', infinity_matrix_representation, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← e, ← rho_action_on, map_mul, equiv_mul_compat]; exact congrArg _ S.map_infinity_is_wprime

theorem distinct_images_are_related {s s' : OnePoint K} (h : s ≠ s') : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (S.sl2f_apply_one_point s) (S.sl2f_apply_one_point s') := by
  obtain ⟨g, hs, hs'⟩ := S.pair_sum_bound h
  rw [hs, hs']; exact unitary_preserves_relation _ S.toorthogonal_decomposition_probabilistic_independence_bounds.weight_sum_vanishes

theorem relation_holds_relative_to_subspace {T : M.Sub Unit} (hT : S.filter_structure_shift_lift_convexity T) {s s' : OnePoint K} (h : s ≠ s') :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (S.sl2f_apply_one_point s) (S.sl2f_apply_one_point s') T := by
  obtain ⟨g, hs, hs'⟩ := S.pair_sum_bound h
  rw [hs, hs']; exact unitary_preserves_stabilized_relation (S.stab_under_special_linear_action hT g) ((S.toorthogonal_decomposition_probabilistic_independence_bounds.equality_characterization T).2 hT.1)

theorem bounded_subspace_construction {O : M.Sub Unit} (hO : S.filter_structure_shift_lift_convexity O) {n : ℕ} (h₁ : S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup n ≤ O)
    (h₂ : S.toorthogonal_decomposition_probabilistic_independence_bounds.lower_tail_sup (-n) ≤ O) :
    ∃ S' : sl2f_structure (e_is_idempotent ⊤ O le_top), S'.toorthogonal_decomposition_probabilistic_independence_bounds.specialized_witness_weighted_valuation_3 n ∧ (∀ s, S'.sl2f_apply_one_point s = step_projection ⊤ O le_top (S.sl2f_apply_one_point s)) ∧
      ∀ T, S.filter_structure_shift_lift_convexity T → S'.filter_structure_shift_lift_convexity (lift_zmod_equidistribution_approximation ⊤ O le_top Unit T) :=
  ⟨S.ratio_in_torus hO (S.stab_under_special_linear_action hO), S.toorthogonal_decomposition_probabilistic_independence_bounds.of_le_conditions hO.1 h₁ h₂, S.eq_top_unit_special_linear_group_action hO (S.stab_under_special_linear_action hO),
    fun _ hT => filtered_module_structure.filter_structure_shift_lift_convexity.ratio_in_torus hO hT⟩

end sl2f_structure
end entropy_decomposition_determinant.probabilistic_independence_bounds
