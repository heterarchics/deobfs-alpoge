module

public import Proofs.quadratic_form_minkowski
public import Proofs.probabilistic_extension_pairing

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.Top
open normed_smul_metric_space
variable {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K} {c : finite_strict_complete_distance.chain_transfer_class M N} {V' : N.F}

section Shift
variable {V : M.F} (h : finite_strict_complete_distance.asymptotic_cone_structure c V V')
include h
theorem pairing_shift_negation (x : M.F) : inner_product_form (c.to_module_map x) V' = -inner_product_form x V := by
  linarith [(h.top_relation.step_partition_characterization _).1 (h.transitive_via x), h.invariant_x x]
theorem inner_product_shift_one (x y : M.F) : inner_product_form (c.to_module_map x) (c.to_module_map y ⊞₂ V') = inner_product_form (c.to_module_map x) (c.to_module_map y) - inner_product_form x V := by
  rw [h.top_relation.symm.additive_pairing (h.transitive_via y).symm (h.transitive_via x).symm, pairing_shift_negation h x]; ring
theorem norm_V_eq_norm_V_prime : norm_from_origin V' = norm_from_origin V := by
  rw [(antipodal_properties h.top_relation).1, inverse_isometry_preserves_norm]
theorem inner_product_shift_two (x y : M.F) : inner_product_form (c.to_module_map x ⊞₂ V') (c.to_module_map y ⊞₂ V') =
    inner_product_form (c.to_module_map x) (c.to_module_map y) - inner_product_form x V - inner_product_form y V + norm_from_origin V ^ 2 := by
  have o := h.top_relation.symm
  have scalar_coefficient_map := (h.transitive_via x).symm
  have span_decomposition_modular := (h.transitive_via y).symm
  rw [o.additive_pairing span_decomposition_modular (o.between_add_closed scalar_coefficient_map o.mirror_point_n), inner_symm_normed_cone_structure _ (c.to_module_map y), o.additive_pairing scalar_coefficient_map span_decomposition_modular,
    inner_symm_normed_cone_structure (c.to_module_map x ⊞₂ V') V', o.additive_pairing scalar_coefficient_map o.mirror_point_n, norm_sq_eq_sq_norm, norm_V_eq_norm_V_prime h,
    inner_symm_normed_cone_structure V' (c.to_module_map x), pairing_shift_negation h, pairing_shift_negation h, inner_symm_normed_cone_structure (c.to_module_map y)]; ring
theorem congruence_preserved_under_shift {n n' x : M.F} (ho : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hV : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' V)
    (hx : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' x) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (c.to_module_map n) (c.to_module_map n') ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (c.to_module_map n) (c.to_module_map n') (c.to_module_map x ⊞₂ V') := by
  obtain ⟨o, -, eventually_relation_at_top⟩ := morphism_preserves_relations h ho hV
  exact ⟨o, o.between_add_closed (relation_triple_preserved_under_embedding c o hx).1 eventually_relation_at_top⟩

end Shift

variable {p : ℕ} [Fact p.Prime] {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {Q : single_map_equivalence_data a} (hQ : Q.support_function_maximizer_membership) {E B B' C : multiplicative_submultiplicative p}
  [FiniteDimensional (ZMod p) E] (h : finite_strict_complete_distance.asymptotic_cone_structure c (step_integral Q E) V') {u v : finsupp_zmod_p p} {φ ψ : witt_vector_height_bounds p}
include hQ h
theorem norm_sq_of_shifted_projection (le : B ≤ E) :
    norm_from_origin (c.to_module_map (step_integral Q B) ⊞₂ V') ^ 2 = quotient_submodule Q * (finrank (ZMod p) E - finrank (ZMod p) B) := by
  have : FiniteDimensional (ZMod p) B := finiteDimensional_of_le le
  rw [norm_sq_expansion, inverse_isometry_preserves_norm, norm_V_eq_norm_V_prime h, quadratic_form_norm_squared hQ, quadratic_form_norm_squared hQ, pairing_shift_negation h, subspace_pairing_value hQ le]
  ring
theorem inner_product_lower_bound_epsilon_choice_greedy_basis (le : B ≤ E) (le' : B' ≤ E) (hC : C ≤ B) (hC' : C ≤ B') :
    quotient_submodule Q * (finrank (ZMod p) C - finrank (ZMod p) B - finrank (ZMod p) B' + finrank (ZMod p) E) ≤
      inner_product_form (c.to_module_map (step_integral Q B) ⊞₂ V') (c.to_module_map (step_integral Q B') ⊞₂ V') := by
  have : FiniteDimensional (ZMod p) B := finiteDimensional_of_le le
  have : FiniteDimensional (ZMod p) B' := finiteDimensional_of_le le'
  rw [inner_product_shift_two h, quadratic_form_norm_squared hQ, subspace_pairing_value hQ le, subspace_pairing_value hQ le']
  linarith [(rank_bound_via_submodule_product_inequality hQ hC hC').trans (inverse_isometry_distance_increases c (step_integral Q B) (step_integral Q B'))]
theorem nonneg_inner_shifted_projection (le : B ≤ E) (hu : u ∈ B) (u0 : u ≠ 0) :
    0 ≤ inner_product_form (c.to_module_map (Q.F u)) (c.to_module_map (step_integral Q B) ⊞₂ V') := by
  have : FiniteDimensional (ZMod p) B := finiteDimensional_of_le le
  have hl : span_single u ≤ B := (span_singleton_le_iff_mem u B).mpr hu
  have h1 := subspace_pairing_value hQ hl
  have h2 := subspace_pairing_value hQ (hl.trans le)
  rw [quadratic_form_singleton hQ u0] at h1 h2; rw [inner_product_shift_one h]
  linarith [inverse_isometry_distance_increases c (Q.F u) (step_integral Q B)]
theorem low_eventually_dominates (hu : u ∈ E) (hφ : φ u ≠ 0) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (c.to_module_map (Q.F u)) (c.to_module_map (step_integral Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') := by
  have hd : u ∉ E ⊓ LinearMap.ker φ := fun m => hφ m.2
  have u0 : u ≠ 0 := fun e => hφ (e ▸ map_zero φ)
  have hsum := quadratic_form_extension hQ hd
  rw [span_meet_kernel_eq_subspace hu hφ] at hsum
  have hdim := kernel_intersection_dim_decreases_by_one_epsilon_choice_greedy_basis_3 (B := E) hu hφ
  have h0 := (epsilon_choice_satisfies_predicate Q _).main_inequality_decay hQ hd
  have hu1 := subspace_pairing_value hQ ((span_singleton_le_iff_mem u E).2 hu)
  rw [quadratic_form_singleton hQ u0, finrank_span_singleton u0] at hu1
  have gen_val_le_one : inner_product_form (step_integral Q E) (Q.F u ⊞₂ step_integral Q (E ⊓ LinearMap.ker φ)) =
      inner_product_form (step_integral Q E) (Q.F u) + inner_product_form (step_integral Q E) (step_integral Q (E ⊓ LinearMap.ker φ)) := by
    rw [← hsum, norm_sq_eq_sq_norm, quadratic_form_norm_squared hQ, inner_symm_normed_cone_structure _ (Q.F u), hu1, inner_symm_normed_cone_structure (step_integral Q E),
      subspace_pairing_value hQ inf_le_left, hdim]; ring
  have hip : inner_product_form (c.to_module_map (Q.F u)) (c.to_module_map (step_integral Q (E ⊓ LinearMap.ker φ))) = 0 := by
    simp only [normed_smul_metric_space.inner_product_form, inverse_isometry_preserves_norm, h.embedding_isometry_additive gen_val_le_one]
    simpa [normed_smul_metric_space.inner_product_form] using h0
  refine antipodal_converse ?_ ?_
  · rw [← pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero, norm_sq_of_shifted_projection hQ h inf_le_left,
      inverse_isometry_preserves_norm, F_d_equals_f0 Q u0, hdim]; ring
  · rw [inner_product_shift_one h, hip, inverse_isometry_preserves_norm, F_d_equals_f0 Q u0, hu1]; simp
theorem d_F_u_orthogonality (hu : u ∈ E) (boolean_component_weight : v ∈ E) (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    inner_product_form (c.to_module_map (Q.F u)) (c.to_module_map (Q.F v)) = 0 ∧
      inner_product_form (c.to_module_map (Q.F u)) (c.to_module_map (step_integral Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 := by
  have ha := (norm_nonneg_on_nonzero Q u0 fun e : v = 0 => h₁ (e ▸ map_zero ψ)).trans
    (inverse_isometry_distance_increases c (Q.F u) (Q.F v))
  have hb := nonneg_inner_shifted_projection hQ h inf_le_left (⟨hu, h₀⟩ : u ∈ E ⊓ LinearMap.ker ψ) u0
  have hs := (low_eventually_dominates hQ h boolean_component_weight h₁).determinant_increases_distance (c.to_module_map (Q.F u))
  constructor <;> linarith
theorem kernel_projections_orthogonal_and_meet (hu : u ∈ E) (boolean_component_weight : v ∈ E) (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    inner_product_form (c.to_module_map (step_integral Q (E ⊓ LinearMap.ker φ)) ⊞₂ V')
                        (c.to_module_map (step_integral Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 ∧
      (c.to_module_map (step_integral Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') ⊞₂
          (c.to_module_map (step_integral Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') =
        c.to_module_map (step_integral Q (E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ V' := by
  have hu' : u ∈ E ⊓ LinearMap.ker ψ := ⟨hu, h₀⟩
  have h_diff_2 := kernel_intersection_dim_decreases_by_one_epsilon_choice_greedy_basis_3 (B := E) hu hφ
  have h_pderiv_analytic := kernel_intersection_dim_decreases_by_one_epsilon_choice_greedy_basis_3 (B := E) boolean_component_weight h₁
  have discriminant_of_z := kernel_intersection_dim_decreases_by_one_epsilon_choice_greedy_basis_3 hu' hφ
  obtain ⟨h_restrict_left, h_indep_pair_31⟩ : E ⊓ LinearMap.ker φ ≤ E ∧ E ⊓ LinearMap.ker ψ ≤ E := ⟨inf_le_left, inf_le_left⟩
  have h_c_bound : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E := inf_le_left.trans h_indep_pair_31
  have bound_from_continuous := le_inf h_c_bound (inf_le_right : _ ≤ LinearMap.ker φ)
  have lo := inner_product_lower_bound_epsilon_choice_greedy_basis hQ h h_restrict_left h_indep_pair_31 bound_from_continuous inf_le_left
  have a1 := inner_product_lower_bound_epsilon_choice_greedy_basis hQ h h_c_bound h_restrict_left le_rfl bound_from_continuous
  have a2 := inner_product_lower_bound_epsilon_choice_greedy_basis hQ h h_c_bound h_indep_pair_31 le_rfl inf_le_left
  have n1 := norm_sq_of_shifted_projection hQ h h_c_bound
  have composite_ceil := norm_sq_of_shifted_projection hQ h h_restrict_left
  have degree_triple := norm_sq_of_shifted_projection hQ h h_indep_pair_31
  have hs := (low_eventually_dominates hQ h hu hφ).determinant_increases_distance (c.to_module_map (step_integral Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V')
  have h0 := (d_F_u_orthogonality hQ h hu boolean_component_weight (fun e => hφ (e ▸ map_zero φ)) h₀ h₁).2
  simp only [eq_sub_of_add_eq discriminant_of_z.symm, eq_sub_of_add_eq h_diff_2.symm,
    eq_sub_of_add_eq h_pderiv_analytic.symm] at lo a1 a2 n1 composite_ceil degree_triple
  rw [inner_symm_normed_cone_structure] at h0; rw [h0, zero_add, inner_symm_normed_cone_structure] at hs
  have ho := le_antisymm hs (by linarith)
  refine ⟨ho, (op_characterization (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg_normed_cone_structure_3 _) ?_) ?_).symm⟩
  · rw [n1, norm_sq_expansion]; linarith
  · rw [norm_sq_expansion]; linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds.Top
