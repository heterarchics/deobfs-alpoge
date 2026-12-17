module
public import Proofs.frobenius_smul_iteration
public import Proofs.lattice_valuation_hom

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
namespace matrix_step_filtration_foundations.monotone_retraction_generator
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

theorem gen_hom_compat {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := N) (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A) (f : ℕ) (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) :
    transfer_structure_embedding_tower_proportionality.hom φ hφ (transfer_structure_embedding_tower_proportionality.gen Λ f 𝔟 h) = transfer_structure_embedding_tower_proportionality.gen Λ f (𝔟.hom φ) ((𝔟.hom_preserves_invariants φ hφ).2.1.2 h) :=
  transfer_structure_embedding_tower_proportionality.ext fun _ => (𝔟.hom_app_unit φ hφ _).symm

section term_pvjedg
variable [DecidableEq K] (γ : GL (Fin 2) K)

omit [Infinite K] in
theorem equivariant_map_exists (f : ℕ) : ∃ γ' : GL (Fin 2) K, ∀ s, Λ.factorization_exponent_stability_result f (γ • s) = γ' • Λ.factorization_exponent_stability_result f s := by
  refine ⟨Matrix.GeneralLinearGroup.map ((Λ.φ.symm : K →+* K) ^ f) γ, fun s => ?_⟩
  have e := OnePoint.map_smul ((Λ.φ.symm : K →+* K) ^ f) γ s
  simp only [RingHom.coe_pow, RingEquiv.coe_toRingHom] at e
  exact e

theorem gen_compatibility_with_action {f : ℕ} {γ' : GL (Fin 2) K} (hγ : ∀ s, Λ.factorization_exponent_stability_result f (γ • s) = γ' • Λ.factorization_exponent_stability_result f s) (𝔟 : integral_element_structure M)
    (h : 𝔟.bdd_above_condition) : transfer_structure_embedding_tower_proportionality.gamma_order_equiv γ (transfer_structure_embedding_tower_proportionality.gen Λ f 𝔟 h) = transfer_structure_embedding_tower_proportionality.gen Λ f (𝔟.gamma_order_equiv γ') ((𝔟.basis_transform_preserves_invariants γ').2.1.2 h) := by
  refine transfer_structure_embedding_tower_proportionality.ext fun t => ?_
  show 𝔟.box_sum_over_finite_set (scaled_y0 (Λ.factorization_exponent_stability_result f (γ • t))) = (𝔟.gamma_order_equiv γ').box_sum_over_finite_set (scaled_y0 (Λ.factorization_exponent_stability_result f t))
  obtain ⟨a, ha, e⟩ := homogeneous_in_weights γ' (Λ.factorization_exponent_stability_result f t)
  rw [hγ, integral_element_structure.gl_action_on, e, integral_element_structure.smul_eq_filtration_winding_number_lattice _ _ ha]
end term_pvjedg

omit [Infinite K] in
theorem q_power_nonzero_monotone_retraction_generator_3 (i : ℕ) : Λ.q ^ i ≠ 0 := pow_ne_zero i Λ.q_pos.ne'

namespace monotone_retraction_structure
variable {j : ℕ} {s : OnePoint K} {c c' : pair_with_step_bound M} {F F' : transfer_structure_embedding_tower_proportionality Λ M →o M.Sub Unit} (hF : monotone_retraction_structure j s c F)
include hF

theorem transitive_via (x : transfer_structure_embedding_tower_proportionality Λ M) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' (F x) := by
  refine c.weight_inverse_exists.sublattice_structure.2.2.2.2 (show F x ∈ valued_lattice.definable_x _ from fun ε hε => ?_)
  obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, hy⟩ := element_belongs_to_epsilon_level_set j x ε hε
  refine ⟨_, ?_, (hF.map_contracting _ _).trans_lt hy⟩
  have hk := integral_element_structure.proj_map_integrality (g := one_point_matrix_matrix_step_filtration_foundations (Λ.factorization_exponent_stability_result (j + i) s)) (det_nonzero_one_point _) 𝔟 (c.smul (Λ.q ^ i))
  rw [smul_z_component, smul_z_prime_component] at hk
  unfold step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level at hk
  rw [inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, ← mul_add] at hk
  show step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' (F (transfer_structure_embedding_tower_proportionality.gen Λ (j + i) 𝔟 h))
  rw [hF.gen]
  exact (mul_eq_zero.1 hk).resolve_left (by exact_mod_cast q_power_nonzero_monotone_retraction_generator_3 i)

theorem integrable_zero_2 (hz : c.z = 0) (x : transfer_structure_embedding_tower_proportionality Λ M) : F x = x.1 s :=
  monotone_map_uniqueness j F.monotone (fun _ _ h => h s) hF.val (fun y => transfer_structure_embedding_tower_proportionality.elem_val_eq s y) (fun i 𝔟 h => by
    rw [hF.gen]
    show 𝔟.proj_map_x (one_point_matrix_matrix_step_filtration_foundations (Λ.factorization_exponent_stability_result (j + i) s)) (c.smul (Λ.q ^ i)) = 𝔟.box_sum_over_finite_set (scaled_y0 (Λ.factorization_exponent_stability_result (j + i) s))
    rw [integral_element_structure.zero_chain_eq (det_nonzero_one_point _) _ _ (by rw [smul_z_component, hz, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3])]
    rcases one_point_matrix_first_row_is_plus_minus_vector (Λ.factorization_exponent_stability_result (j + i) s) with e | e
    · rw [e]
    · rw [e, ← neg_one_smul K (scaled_y0 _), integral_element_structure.smul_eq_filtration_winding_number_lattice _ _ (neg_ne_zero.2 one_ne_zero)]) x

theorem bounded_succ_instance : monotone_retraction_structure (j + 1) s (c.smul Λ.q) F where
  val := hF.val
  gen i 𝔟 h := by
    rw [show j + 1 + i = j + (i + 1) by omega, hF.gen (i + 1)]
    exact (gen_sub_well_defined 𝔟 (by rw [smul_z_component_mul_compat, pow_succ]) (by rw [smul_zprime_component_mul_compat, pow_succ])).symm

theorem congr (m : ℤ) (hz : c'.z = c.z.translate_step m) (hz' : c'.z' = c.z'.translate_step (-m)) : monotone_retraction_structure j s c' F where
  val := hF.val
  gen i 𝔟 h := by
    rw [hF.gen]
    refine (integral_element_structure.map_invariant_under_z_shift (g := one_point_matrix_matrix_step_filtration_foundations (Λ.factorization_exponent_stability_result (j + i) s)) (det_nonzero_one_point _) 𝔟 (c.smul (Λ.q ^ i)) (det_nonzero_one_point _)
      (a := 1) (one_smul K _).symm (c'.smul (Λ.q ^ i)) ((Λ.q ^ i : ℕ) * m) ?_ ?_).symm
    · rw [smul_z_component, smul_z_component, hz, nnreal_smul_eval_comm (q_power_nonzero_monotone_retraction_generator_3 i)]; congr 1; push_cast; ring
    · rw [smul_z_prime_component, smul_z_prime_component, hz', nnreal_smul_eval_comm (q_power_nonzero_monotone_retraction_generator_3 i)]; congr 1; push_cast; ring

theorem lift_ae_eq_implies_eq (hF' : monotone_retraction_structure j s c F') (x : transfer_structure_embedding_tower_proportionality Λ M) : F x = F' x :=
  monotone_map_uniqueness j F.monotone F'.monotone hF.val hF'.val (fun i 𝔟 h => by rw [hF.gen, hF'.gen]) x

theorem gamma_order_equiv [DecidableEq K] (γ : GL (Fin 2) K) {t : OnePoint K} (hF' : monotone_retraction_structure j t c F') (e : s = γ • t) (x : transfer_structure_embedding_tower_proportionality Λ M) :
    F' (transfer_structure_embedding_tower_proportionality.gamma_order_equiv γ x) = F x := by
  refine monotone_map_uniqueness j (F'.monotone.comp (transfer_structure_embedding_tower_proportionality.gamma_order_equiv γ).monotone) F.monotone
    (fun y => (hF'.val _).trans (transfer_structure_embedding_tower_proportionality.gamma_equiv_preserves_val γ y)) hF.val (fun i 𝔟 h => ?_) x
  obtain ⟨γ', hγ⟩ := equivariant_map_exists (Λ := Λ) γ (j + i)
  simp only [Function.comp_apply]
  rw [gen_compatibility_with_action γ hγ 𝔟 h, hF'.gen, hF.gen, e]
  unfold gen_sub_def
  rw [hγ, bilinear_gl_action_equiv]

theorem hom {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := N) (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A) {d : pair_with_step_bound N} {G : transfer_structure_embedding_tower_proportionality Λ N →o N.Sub Unit}
    (hG : monotone_retraction_structure j s d G) (hz : d.z = finite_strict_complete_distance.lift_filter_from_submodule φ hφ c.z) (hz' : d.z' = finite_strict_complete_distance.lift_filter_from_submodule φ hφ c.z') (x : transfer_structure_embedding_tower_proportionality Λ M) :
    G (transfer_structure_embedding_tower_proportionality.hom φ hφ x) = φ.app Unit (F x) := by
  refine monotone_map_uniqueness j (G.monotone.comp (transfer_structure_embedding_tower_proportionality.hom φ hφ).monotone) ((OrderHomClass.mono (φ.app Unit)).comp F.monotone)
    (fun y => (hG.val _).trans (transfer_structure_embedding_tower_proportionality.integral_elem_maps_into_valuation_subring φ hφ y)) (fun y => (hφ (F y)).trans (hF.val y)) (fun i 𝔟 h => ?_) x
  simp only [Function.comp_apply]
  rw [gen_hom_compat φ hφ, hG.gen, hF.gen]
  exact integral_element_structure.compatible_with_hom (det_nonzero_one_point _) 𝔟 _ φ hφ _ (by rw [smul_z_component, smul_z_component, hz, finite_strict_complete_distance.map_preserves_smul])
    (by rw [smul_z_prime_component, smul_z_prime_component, hz', finite_strict_complete_distance.map_preserves_smul])

theorem congruence_distance_bound (hF' : monotone_retraction_structure j s c' F') {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, displacement_bound_condition A B (c.z.step a) ∧ displacement_bound_condition A B (c.z'.step a) ∧ displacement_bound_condition A B (c'.z.step a) ∧
      displacement_bound_condition A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (x : transfer_structure_embedding_tower_proportionality Λ M) :
    valued_lattice.D1_lt_d (F x) (F' x) ≤ 4 * finite_strict_complete_distance.theta_log_map B := by
  have key : ∀ y ∈ gen_set_at_j Λ M j, valued_lattice.D1_lt_d (F y) (F' y) ≤ 4 * finite_strict_complete_distance.theta_log_map B := by
    rintro _ ⟨i, 𝔟, h, rfl⟩
    have hn : ((Λ.q ^ i : ℕ) : ℝ≥0) ≠ 0 := by exact_mod_cast q_power_nonzero_monotone_retraction_generator_3 i
    rw [hF.gen, hF'.gen]
    refine integral_element_structure.step_distance_bound_by_compl (det_nonzero_one_point _) 𝔟 _ _ hAB (fun a => ?_) (fun a => ?_)
    · simp only [smul_z_component, smul_z_prime_component, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hn]; exact hs _
    · simp only [smul_z_component, smul_z_prime_component, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hn]; exact he _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨y, hy, hxy⟩ := element_belongs_to_epsilon_level_set j x (ε / 2) (half_pos hε)
  linarith [key y hy, valued_lattice.edist_triangle_inequality (F x) (F y) (F' x), valued_lattice.edist_triangle_inequality (F y) (F' y) (F' x),
    hF.map_contracting x y, hF'.map_contracting y x, valued_lattice.dist_comm_modular_lattice_metric_3 y x]

end monotone_retraction_structure

end matrix_step_filtration_foundations.monotone_retraction_generator
end entropy_decomposition_determinant
