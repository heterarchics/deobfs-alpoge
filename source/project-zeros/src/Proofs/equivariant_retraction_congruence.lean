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
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.is_pow_of_succ (M := N) (φ.app Unit A) = finite_strict_complete_distance.is_pow_of_succ A) (f : ℕ) (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) :
    type_c.hom φ hφ (type_c.gen Λ f 𝔟 h) = type_c.gen Λ f (𝔟.hom φ) ((𝔟.hom_preserves_invariants φ hφ).2.1.2 h) :=
  type_c.ext fun _ => (𝔟.hom_app_unit φ hφ _).symm

section term_onunwc
variable [DecidableEq K] (γ : GL (Fin 2) K)

omit [Infinite K] in
theorem equivariant_map_exists (f : ℕ) : ∃ γ' : GL (Fin 2) K, ∀ s, Λ.tensor_decomposition_full f (γ • s) = γ' • Λ.tensor_decomposition_full f s := by
  refine ⟨Matrix.GeneralLinearGroup.map ((Λ.φ.symm : K →+* K) ^ f) γ, fun s => ?_⟩
  have e := OnePoint.map_smul ((Λ.φ.symm : K →+* K) ^ f) γ s
  simp only [RingHom.coe_pow, RingEquiv.coe_toRingHom] at e
  exact e

theorem gen_compatibility_with_action {f : ℕ} {γ' : GL (Fin 2) K} (hγ : ∀ s, Λ.tensor_decomposition_full f (γ • s) = γ' • Λ.tensor_decomposition_full f s) (𝔟 : integral_element_structure M)
    (h : 𝔟.bdd_above_condition) : type_c.gamma_order_equiv γ (type_c.gen Λ f 𝔟 h) = type_c.gen Λ f (𝔟.gamma_order_equiv γ') ((𝔟.basis_transform_preserves_invariants γ').2.1.2 h) := by
  refine type_c.ext fun t => ?_
  show 𝔟.support_pair (def_height_bounds_and_constructions_3 (Λ.tensor_decomposition_full f (γ • t))) = (𝔟.gamma_order_equiv γ').support_pair (def_height_bounds_and_constructions_3 (Λ.tensor_decomposition_full f t))
  obtain ⟨a, ha, e⟩ := gl2_action_scales_projective_coords γ' (Λ.tensor_decomposition_full f t)
  rw [hγ, integral_element_structure.gl_action_on, e, integral_element_structure.smul_eq_filtration_winding_number_lattice _ _ ha]
end term_onunwc

omit [Infinite K] in
theorem q_power_nonzero_monotone_retraction_generator_3 (i : ℕ) : Λ.q ^ i ≠ 0 := pow_ne_zero i Λ.q_pos.ne'

namespace monotone_retraction_structure
variable {j : ℕ} {s : OnePoint K} {c c' : pair_with_step_bound M} {F F' : type_c Λ M →o M.Sub Unit} (hF : monotone_retraction_structure j s c F)
include hF

theorem transitive_via (x : type_c Λ M) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' (F x) := by
  refine c.top_relation.sublattice_structure.2.2.2.2 (show F x ∈ valued_lattice.epsilon_closure _ from fun ε hε => ?_)
  obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, hy⟩ := element_belongs_to_epsilon_level_set j x ε hε
  refine ⟨_, ?_, (hF.map_contracting _ _).trans_lt hy⟩
  have hk := integral_element_structure.proj_map_integrality (g := matrix_from_fin3 (Λ.tensor_decomposition_full (j + i) s)) (det_nonzero_one_point _) 𝔟 (c.smul (Λ.q ^ i))
  rw [smul_z_component, smul_z_prime_component] at hk
  unfold step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level at hk
  rw [inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, ← mul_add] at hk
  show step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' (F (type_c.gen Λ (j + i) 𝔟 h))
  rw [hF.gen]
  exact (mul_eq_zero.1 hk).resolve_left (by exact_mod_cast q_power_nonzero_monotone_retraction_generator_3 i)

theorem zero_2 (hz : c.z = 0) (x : type_c Λ M) : F x = x.1 s :=
  monotone_map_uniqueness j F.monotone (fun _ _ h => h s) hF.val (fun y => type_c.elem_val_eq s y) (fun i 𝔟 h => by
    rw [hF.gen]
    show 𝔟.proj_map_x (matrix_from_fin3 (Λ.tensor_decomposition_full (j + i) s)) (c.smul (Λ.q ^ i)) = 𝔟.support_pair (def_height_bounds_and_constructions_3 (Λ.tensor_decomposition_full (j + i) s))
    rw [integral_element_structure.zero_chain_eq (det_nonzero_one_point _) _ _ (by rw [smul_z_component, hz, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3])]
    rcases one_point_matrix_first_row_is_plus_minus_vector (Λ.tensor_decomposition_full (j + i) s) with e | e
    · rw [e]
    · rw [e, ← neg_one_smul K (def_height_bounds_and_constructions_3 _), integral_element_structure.smul_eq_filtration_winding_number_lattice _ _ (neg_ne_zero.2 one_ne_zero)]) x

theorem lipschitz_scaling_step : monotone_retraction_structure (j + 1) s (c.smul Λ.q) F where
  val := hF.val
  gen i 𝔟 h := by
    rw [show j + 1 + i = j + (i + 1) by omega, hF.gen (i + 1)]
    exact (gen_sub_well_defined 𝔟 (by rw [smul_z_component_mul_compat, pow_succ]) (by rw [smul_zprime_component_mul_compat, pow_succ])).symm

theorem congr (m : ℤ) (hz : c'.z = c.z.translate_step m) (hz' : c'.z' = c.z'.translate_step (-m)) : monotone_retraction_structure j s c' F where
  val := hF.val
  gen i 𝔟 h := by
    rw [hF.gen]
    refine (integral_element_structure.map_invariant_under_z_shift (g := matrix_from_fin3 (Λ.tensor_decomposition_full (j + i) s)) (det_nonzero_one_point _) 𝔟 (c.smul (Λ.q ^ i)) (det_nonzero_one_point _)
      (a := 1) (one_smul K _).symm (c'.smul (Λ.q ^ i)) ((Λ.q ^ i : ℕ) * m) ?_ ?_).symm
    · rw [smul_z_component, smul_z_component, hz, nnreal_smul_eval_comm (q_power_nonzero_monotone_retraction_generator_3 i)]; congr 1; push_cast; ring
    · rw [smul_z_prime_component, smul_z_prime_component, hz', nnreal_smul_eval_comm (q_power_nonzero_monotone_retraction_generator_3 i)]; congr 1; push_cast; ring

theorem unique_2 (hF' : monotone_retraction_structure j s c F') (x : type_c Λ M) : F x = F' x :=
  monotone_map_uniqueness j F.monotone F'.monotone hF.val hF'.val (fun i 𝔟 h => by rw [hF.gen, hF'.gen]) x

theorem gamma_order_equiv [DecidableEq K] (γ : GL (Fin 2) K) {t : OnePoint K} (hF' : monotone_retraction_structure j t c F') (e : s = γ • t) (x : type_c Λ M) :
    F' (type_c.gamma_order_equiv γ x) = F x := by
  refine monotone_map_uniqueness j (F'.monotone.comp (type_c.gamma_order_equiv γ).monotone) F.monotone
    (fun y => (hF'.val _).trans (type_c.gamma_equiv_preserves_val γ y)) hF.val (fun i 𝔟 h => ?_) x
  obtain ⟨γ', hγ⟩ := equivariant_map_exists (Λ := Λ) γ (j + i)
  simp only [Function.comp_apply]
  rw [gen_compatibility_with_action γ hγ 𝔟 h, hF'.gen, hF.gen, e]
  unfold gen_sub_def
  rw [hγ, bilinear_gl_action_equiv]

theorem hom {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.is_pow_of_succ (M := N) (φ.app Unit A) = finite_strict_complete_distance.is_pow_of_succ A) {d : pair_with_step_bound N} {G : type_c Λ N →o N.Sub Unit}
    (hG : monotone_retraction_structure j s d G) (hz : d.z = finite_strict_complete_distance.lift_filter_from_submodule φ hφ c.z) (hz' : d.z' = finite_strict_complete_distance.lift_filter_from_submodule φ hφ c.z') (x : type_c Λ M) :
    G (type_c.hom φ hφ x) = φ.app Unit (F x) := by
  refine monotone_map_uniqueness j (G.monotone.comp (type_c.hom φ hφ).monotone) ((OrderHomClass.mono (φ.app Unit)).comp F.monotone)
    (fun y => (hG.val _).trans (type_c.hom_preserves_val_complete_lattice_valuation_rank_3 φ hφ y)) (fun y => (hφ (F y)).trans (hF.val y)) (fun i 𝔟 h => ?_) x
  simp only [Function.comp_apply]
  rw [gen_hom_compat φ hφ, hG.gen, hF.gen]
  exact integral_element_structure.compatible_with_hom (det_nonzero_one_point _) 𝔟 _ φ hφ _ (by rw [smul_z_component, smul_z_component, hz, finite_strict_complete_distance.map_preserves_smul])
    (by rw [smul_z_prime_component, smul_z_prime_component, hz', finite_strict_complete_distance.map_preserves_smul])

theorem congruence_distance_bound (hF' : monotone_retraction_structure j s c' F') {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, tensor_rank_existence A B (c.z.step a) ∧ tensor_rank_existence A B (c.z'.step a) ∧ tensor_rank_existence A B (c'.z.step a) ∧
      tensor_rank_existence A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (x : type_c Λ M) :
    valued_lattice.D1_lt_d (F x) (F' x) ≤ 4 * finite_strict_complete_distance.is_pow_of_succ B := by
  have key : ∀ y ∈ gen_set_at_j Λ M j, valued_lattice.D1_lt_d (F y) (F' y) ≤ 4 * finite_strict_complete_distance.is_pow_of_succ B := by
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
