module

public import Proofs.equivariant_matroid_morphism
public import Proofs.step_function_infimum
public import Proofs.telescoping_integral_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.isometry_step_approximation
open normed_smul_metric_space katet_metric_space

section Lattice
variable {L : Type*} [valued_complete_lattice L]

def step_factorization_property (z b : step_function_structure_entropy_decomposition_determinant L) : Prop := ∀ a, z.step a = ⊤ ∨ z.step a = ⊥ ∨ ∃ t, z.step a = b.step t

theorem scaled_step_factorization (A : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : step_factorization_property (x.is_unit_dilation A) x := fun a => by
  rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨a, rfl⟩), .inr (.inl rfl)]

theorem step_factorization_property.step_bound_transfer {z b n n' : step_function_structure_entropy_decomposition_determinant L} (h : step_factorization_property z b) (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hb : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element n n' b) :
    step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element n n' z := fun a => by
  rcases h a with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [hn.mirror_set_closure_properties.2.1, hn.mirror_set_closure_properties.1, hb t]

theorem comparable_element_bound_transfer {z z' : step_function_structure_entropy_decomposition_determinant L} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair z z') {A : L}
    (hA : ∀ a, A ≤ z.step a ∨ z.step a ≤ A) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level z z' A := by
  refine (h.stab_iff_stabilizes_all_pi A).2 fun a ha => ?_
  rcases hA a with le | le
  · rw [inf_eq_left.2 le, sup_eq_left.2 inf_le_left]
  · rw [inf_eq_right.2 le, inf_comm A, ← sup_inf_assoc_of_le _ le, (h.ker_range_is_compl ha).sup_eq_top, top_inf_eq]

theorem shifted_step_inequality {x : step_function_structure_entropy_decomposition_determinant L} {B : ℝ} (hx : step_function_structure_entropy_decomposition_determinant.bounded_support_step x B) (y : step_function_structure_entropy_decomposition_determinant L) (s : ℝ) :
    y.step (s + B) ≤ (x ⊞₂ y).step s ∧ (x ⊞₂ y).step s ≤ y.step (s - B) := by
  constructor
  · have := step_function_structure_entropy_decomposition_determinant.step_infimum_bounded_by_sum_step x y (-B) (s + B)
    rwa [hx.low _ le_rfl, top_inf_eq, show -B + (s + B) = s by ring] at this
  · refine step_function_structure_entropy_decomposition_determinant.inf_step_le_z_step (z := y.is_unit_translation B) (fun a b => ?_) s
    rcases le_or_gt a B with le | lt
    · exact inf_le_right.trans (y.anti (by linarith))
    · rw [hx.high a lt, bot_inf_eq]
      exact bot_le

theorem step_uniqueness {z z' w : step_function_structure_entropy_decomposition_determinant L} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair z z') (hw : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair z w) (hk : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element z z' w) : w = z' :=
  h.relation_descend hk h.mirror_point_n_prime ((add2_comm _ _).trans (hw.trans ((add2_comm _ _).trans h).symm))

theorem dist_symmetric_parallel {b b' z z' : step_function_structure_entropy_decomposition_determinant L} (hb : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair b b') (hz : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair z z') (h : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element b b' z')
    (h' : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element z z' b) : dist z' b' = dist z b := by
  have h₁ := (hb.step_decomposition_iff _).1 h
  have h₂ := (hz.step_decomposition_iff _).1 h'
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [dist_sq_formula_geodesic_square_embedding, dist_sq_formula_geodesic_square_embedding, (dist_zero_characterization hb).1, (dist_zero_characterization hz).1, dist_symm_normed_cone_structure z b]
  rw [dist_symm_normed_cone_structure b z'] at h₂
  linarith

theorem scalar_mul_norm_commute {k : ℝ≥0} (hk : k ≠ 0) (A : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : (k • x).is_unit_dilation (k * A) = k • x.is_unit_dilation A := by
  have pos : (0 : ℝ) < k := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
  ext a
  rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hk, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hk]
  exact if_congr (by rw [div_le_iff₀' pos, NNReal.coe_mul, mul_neg]) rfl
    (if_congr (by rw [div_le_iff₀' pos, NNReal.coe_mul]) rfl rfl)
end Lattice

variable {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K}

theorem step_factorization_property.eval_comap_eq_eval (d : finite_strict_complete_distance.submodule_morphism M N) {x b z : M.F} (h : step_factorization_property z b)
    (hx : inner_product_form (d.to_module_map x) (d.to_module_map b) ≤ inner_product_form x b) : inner_product_form (d.to_module_map x) (d.to_module_map z) = inner_product_form x z := by
  have law : step_function_structure_entropy_decomposition_determinant.joint_step_measure (d.to_module_map x) (d.to_module_map b) = step_function_structure_entropy_decomposition_determinant.joint_step_measure x b := step_function_structure_entropy_decomposition_determinant.eq_when_dist_reversed _ _ _ hx
  have existence_of_lattice_with_height_bound : step_function_structure_entropy_decomposition_determinant.joint_step_measure (d.to_module_map x) (d.to_module_map z) = step_function_structure_entropy_decomposition_determinant.joint_step_measure x z := step_function_structure_entropy_decomposition_determinant.pair_measure_unique _ _ fun s t => by
    rw [step_function_structure_entropy_decomposition_determinant.pair_measure_quadrant_formula, d.smul_step_commutes, d.smul_step_commutes]
    rcases h t with e | e | ⟨r, e⟩ <;> rw [e]
    · rw [d.map_top_is_top, inf_top_eq, inf_top_eq]
      exact (d.length_preserved_by_graded Unit _).symm
    · rw [d.projection_of_bot_is_bot_spectral_projection_determinant, inf_bot_eq, inf_bot_eq, valued_complete_lattice.val_bot, valued_complete_lattice.val_bot]
    · rw [← step_function_structure_entropy_decomposition_determinant.pair_measure_quadrant_formula, ← law, step_function_structure_entropy_decomposition_determinant.pair_measure_quadrant_formula, d.smul_step_commutes, d.smul_step_commutes]
  rw [step_function_structure_entropy_decomposition_determinant.up_n_eq_low_iff, step_function_structure_entropy_decomposition_determinant.up_n_eq_low_iff, existence_of_lattice_with_height_bound]

theorem step_factorization_property.map_gen_x (d : finite_strict_complete_distance.submodule_morphism M N) {b z : M.F} (h : step_factorization_property z b) : step_factorization_property (d.to_module_map z) (d.to_module_map b) := fun a => by
  rw [d.smul_step_commutes]
  rcases h a with e | e | ⟨r, e⟩ <;> rw [e]
  exacts [.inl (d.map_top_is_top Unit), .inr (.inl d.projection_of_bot_is_bot_spectral_projection_determinant), .inr (.inr ⟨r, rfl⟩)]

theorem isometry_preserves_parallel (d : finite_strict_complete_distance.submodule_morphism M N) {x x' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (e : inner_product_form (d.to_module_map x) (d.to_module_map x') ≤ inner_product_form x x') :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map x) (d.to_module_map x') :=
  dist_zero_sufficient (by rw [d.norm_preserved_under_partial_spectral_sum, d.norm_preserved_under_partial_spectral_sum, (dist_zero_characterization h).1]) (by rw [d.norm_preserved_under_partial_spectral_sum, ← (dist_zero_characterization h).2.1]; exact e)

section structure_equivalence_section_bundle_quotient
variable {c : finite_strict_complete_distance.submodule_morphism M N} {V : M.F} {V' : N.F} (h : finite_strict_complete_distance.isometric_submodule_morphism c V V')
include h

theorem map_preserves_parallel_and_between {x x' : M.F} (ho : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (hk : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element x x' V) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (c.to_module_map x) (c.to_module_map x') ∧
    step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element (c.to_module_map x) (c.to_module_map x') (c.to_module_map V) ∧ step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element (c.to_module_map x) (c.to_module_map x') V' := by
  have zero : x ⊞₂ x' = 0 := ho
  have H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (c.to_module_map x) (c.to_module_map x') :=
    c.relation_preserved_under_isometric_projection ho (h.quotient_dist_eq_when_additive (by rw [zero, inner_zero_left_normed_cone_structure_2, (ho.step_decomposition_iff _).1 hk]))
  have eval_with_bound := (triple_relation_preservation c H_dominates_image hk).1
  refine ⟨H_dominates_image, eval_with_bound, (H_dominates_image.step_decomposition_iff _).2 ?_⟩
  have h₁ := (h.H_dominates_image.step_decomposition_iff _).1 (h.step_bound_transfer x)
  have h₂ := (h.H_dominates_image.step_decomposition_iff _).1 (h.step_bound_transfer x')
  have h₃ := (H_dominates_image.step_decomposition_iff _).1 eval_with_bound
  rw [dist_symm_normed_cone_structure V', dist_symm_normed_cone_structure V']
  rw [dist_symm_normed_cone_structure (c.to_module_map V), dist_symm_normed_cone_structure (c.to_module_map V)] at h₃
  linarith

theorem parallel_image_is_V_prime {W : M.F} (ho : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair V W) : c.to_module_map W = V' :=
  step_uniqueness h.H_dominates_image (map_preserves_parallel_and_between h ho ho.mirror_point_n).1 (h.step_bound_transfer W)
end structure_equivalence_section_bundle_quotient

end entropy_decomposition_determinant.probabilistic_independence_bounds.isometry_step_approximation
