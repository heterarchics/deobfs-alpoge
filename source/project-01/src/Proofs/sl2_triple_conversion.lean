import Proofs.spectral_operator_sl2
import Proofs.sl2_nilpotent_decomposition

set_option autoImplicit false
noncomputable section
open Complex Polynomial
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace symmetry_condition

def continuous_linear_map_to_module_end (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] : (S →L[ℂ] S) →ₐ[ℂ] Module.End ℂ S :=
  AlgHom.mk' ContinuousLinearMap.toLinearMapRingHom fun _ _ => rfl

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

theorem functional_calculus_commutes_with_conversion (n : ℕ) (T : S →L[ℂ] S) : sign_of_bool n (to_end T) = to_end (sign_of_bool n T) := by
  show sign_of_bool n (continuous_linear_map_to_module_end S T) = continuous_linear_map_to_module_end S (sign_of_bool n T)
  simp only [sign_of_bool, probability_x, map_sum, map_smul, aeval_algHom_apply]
theorem conversion_preserves_nodal_root_property {n : ℕ} {T : S →L[ℂ] S} (h : is_nodal_root n T) : is_nodal_root n (to_end T) :=
  (aeval_algHom_apply (continuous_linear_map_to_module_end S) T _).trans ((congrArg (continuous_linear_map_to_module_end S) h).trans (map_zero _))
theorem conversion_preserves_commutation_relation {T X : S →L[ℂ] S} {c : ℂ} (h : weight_data T X c) : weight_data (to_end T) (to_end X) c := by
  have a : continuous_linear_map_to_module_end S (T * X - X * T) = continuous_linear_map_to_module_end S (c • X) := congrArg (continuous_linear_map_to_module_end S) h
  rw [map_sub, map_mul, map_mul, map_smul] at a
  exact a
theorem conversion_preserves_sl2_triple_structure {L Λ h : S →L[ℂ] S} (s : sl2_triple_structure_spectral_sl2_analytic L Λ h) : sl2_triple_structure_spectral_sl2_analytic (to_end L) (to_end Λ) (to_end h) := by
  have a := congrArg (continuous_linear_map_to_module_end S) s.commutator_eq_h
  rw [map_sub, map_mul, map_mul] at a
  exact ⟨a, conversion_preserves_commutation_relation s.hL, conversion_preserves_commutation_relation s.hΛ, s.nil.map (continuous_linear_map_to_module_end S)⟩
theorem decomposition_T_equals_N_plus_i_times_L_minus_Lambda (P : operator_data_spectral_sl2_analytic S) : to_end P.T = to_end P.N + I • (to_end P.L - to_end P.Λ) := by
  show continuous_linear_map_to_module_end S (P.N + I • (P.L - P.Λ)) = continuous_linear_map_to_module_end S P.N + I • (continuous_linear_map_to_module_end S P.L - continuous_linear_map_to_module_end S P.Λ)
  rw [map_add, map_smul, map_sub]
theorem embed_add_preserves_relation {x x' y y' : S →L[ℂ] S} (a : auxiliary_data_transcendence_bounded_freeness (to_end x) (to_end x')) (b : auxiliary_data_transcendence_bounded_freeness (to_end y) (to_end y')) :
    auxiliary_data_transcendence_bounded_freeness (to_end (x + y)) (to_end (x' + y')) := fun u v => adjoint_add a b u v
theorem embed_mul_preserves_relation {x x' y y' : S →L[ℂ] S} (a : auxiliary_data_transcendence_bounded_freeness (to_end x) (to_end x')) (b : auxiliary_data_transcendence_bounded_freeness (to_end y) (to_end y')) :
    auxiliary_data_transcendence_bounded_freeness (to_end (x * y)) (to_end (y' * x')) := fun u v => adjoint_mul_anti a b u v

end symmetry_condition

open symmetry_condition in
theorem implication_chain_spectral_sl2_analytic_5 : spectral_decomposition_axioms → no_intermediate_weight → structural_identities_prop := by
  intro A1 A2 S _ _ P h
  have nilpotent_part_in_domain : P.N ∈ P.adjoin_algebraic_of_algebraically_independent := Algebra.subset_adjoin (by simp)
  have left_mul_end : P.L ∈ P.adjoin_algebraic_of_algebraically_independent := Algebra.subset_adjoin (by simp)
  have h_lambda_in_adjoin : P.Λ ∈ P.adjoin_algebraic_of_algebraically_independent := Algebra.subset_adjoin (by simp)
  have image_in_domain : P.T ∈ P.adjoin_algebraic_of_algebraically_independent := add_mem nilpotent_part_in_domain (P.adjoin_algebraic_of_algebraically_independent.smul_mem (sub_mem left_mul_end h_lambda_in_adjoin) I)
  have mul_height_exp_bound_algebraic_dependence_transfer_3 : P.h ∈ P.adjoin_algebraic_of_algebraically_independent := h.sl.commutator_eq_h ▸ sub_mem (mul_mem left_mul_end h_lambda_in_adjoin) (mul_mem h_lambda_in_adjoin left_mul_end)
  have sum_selected_in_T : auxiliary_data_transcendence_bounded_freeness (to_end P.T) (to_end P.T) := by
    rw [decomposition_T_equals_N_plus_i_times_L_minus_Lambda]; exact adjoint_self_sum h.weight_split h.weight_split_data
  obtain ⟨h_sigma_in_tepq, -, h_gaussian_3⟩ := ((A1 (S →L[ℂ] S) P.n P.T).2.1 (fun x x' => x ∈ P.adjoin_algebraic_of_algebraically_independent ∧ x' ∈ P.adjoin_algebraic_of_algebraically_independent ∧ auxiliary_data_transcendence_bounded_freeness (to_end x) (to_end x')) P.T
    ⟨one_mem _, one_mem _, fun _ _ => rfl⟩ ⟨image_in_domain, image_in_domain, sum_selected_in_T⟩
    (fun x x' y y' a b => ⟨⟨add_mem a.1 b.1, add_mem a.2.1 b.2.1, embed_add_preserves_relation a.2.2 b.2.2⟩,
      ⟨mul_mem a.1 b.1, mul_mem b.2.1 a.2.1, embed_mul_preserves_relation a.2.2 b.2.2⟩⟩)
    fun c x x' a => ⟨P.adjoin_algebraic_of_algebraically_independent.smul_mem a.1 _, P.adjoin_algebraic_of_algebraically_independent.smul_mem a.2.1 _, fun u v => adjoint_smul_real c a.2.2 u v⟩).2
  have d_tau_bound_inequality : P.σ * P.σ = 1 := ((A1 (S →L[ℂ] S) P.n P.T).2.2.1 h.subring_of_pairs).2.2.2.2.1
  obtain ⟨weighted_finsupp_sum_def, -, E2, -⟩ := A1 (Module.End ℂ S) P.n (to_end P.T)
  obtain ⟨-, -, -, -, s, -, s2, s1, -⟩ := E2 (conversion_preserves_nodal_root_property h.subring_of_pairs)
  have s0 := fun X c => (weighted_finsupp_sum_def (to_end P.T) X c).2
  have sign_eq_eval : sign_of_bool P.n (to_end P.T) = to_end P.σ := functional_calculus_commutes_with_conversion _ _
  rw [sign_eq_eval] at s s2 s1 s0
  have sl := conversion_preserves_sl2_triple_structure h.sl
  obtain ⟨⟨r1, r2, real_inequality_convexity⟩, ⟨period_matrix_col0, period_matrix_col1, third_moment_residual, fourth_moment_residual, h_val_eq_max, extended_weight_root_height_bounds_3⟩, zmod4_eval_ring_hom, etale_lifting_2, invariant_poly_extension⟩ := from_avg (c := P.commutator_N_d) (p := P.d_plus) (q := P.d_minus) (d' := P.d')
    (p' := P.neg_composite_sigma_hodge_spectral_operators_and_structures_2) (q' := P.neg_composite_sigma_hodge_spectral_operators_and_structures_3) sl.commutator_eq_h sl.hΛ (h.commute_p_n_p_l.map (continuous_linear_map_to_module_end S)) (h.commute_p_lambda.map (continuous_linear_map_to_module_end S)) h.sq h.unique_min_weight_coeff h.hd rfl h.good_data_structure_homogeneous_approximation_4 rfl rfl (decomposition_T_equals_N_plus_i_times_L_minus_Lambda P)
    rfl rfl rfl (fun Z c w => A2 _ _ _ _ Z 2 sl c (w.trans (congrArg (fun t : ℂ => t • Z) (by norm_num)))) s s0
    (fun X w => (s1 X w).2.2) (fun X w => (s2 X w).2.2) h.weight_split h.h_antisymmetry
  refine ⟨r1, r2, real_inequality_convexity, h_gaussian_3, d_tau_bound_inequality, h_sigma_in_tepq, mul_height_exp_bound_algebraic_dependence_transfer_3, period_matrix_col0, period_matrix_col1, third_moment_residual, fourth_moment_residual, h_val_eq_max, extended_weight_root_height_bounds_3, zmod4_eval_ring_hom, etale_lifting_2, fun y hy => ?_, invariant_poly_extension⟩
  refine Algebra.adjoin_induction (p := fun y _ => ∃ y' ∈ P.adjoin_algebraic_of_algebraically_independent, auxiliary_data_transcendence_bounded_freeness (to_end y) (to_end y')) (fun x hx => ?_) (fun r => ?_)
    (fun x y _ _ a b => ?_) (fun x y _ _ a b => ?_) hy
  · rcases hx with rfl | rfl | rfl
    exacts [⟨_, nilpotent_part_in_domain, h.weight_split⟩, ⟨_, h_lambda_in_adjoin, h.weight_split_data⟩, ⟨_, left_mul_end, h.weight_split_data.symm⟩]
  · rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨(starRingEnd ℂ r) • 1, P.adjoin_algebraic_of_algebraically_independent.smul_mem (one_mem _) _, fun u v => adjoint_smul_complex r adjoint_identity u v⟩
  · obtain ⟨x', m, a⟩ := a
    obtain ⟨y', m', b⟩ := b
    exact ⟨x' + y', add_mem m m', embed_add_preserves_relation a b⟩
  · obtain ⟨x', m, a⟩ := a
    obtain ⟨y', m', b⟩ := b
    exact ⟨y' * x', mul_mem m' m, embed_mul_preserves_relation a b⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic
