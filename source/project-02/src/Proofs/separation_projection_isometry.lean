module

public import Proofs.step_factorization_transfer
public import Proofs.canonical_pair_filter_map

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.isometry_step_approximation
open normed_smul_metric_space katet_metric_space
variable {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K} (c : matrix_step_filtration_foundations.pair_with_step_bound M)

theorem projection_preserves_separation (x : M.F) : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element c.z c.z' (c.map_gen_x.to_module_map x) := fun _ => c.comap_unit_satisfies_pairing _
theorem projection_fixes_separated_point {x : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element c.z c.z' x) : c.map_gen_x.to_module_map x = x :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => c.comap_unit_eq_self (h a))

theorem shifted_point_satisfies_separation {x : M.F} {B : ℝ} (hx : step_function_structure_entropy_decomposition_determinant.bounded_support_step x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0) (hΛ : 2 * B ≤ Λ) :
    step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element c.z c.z' (x ⊞₂ Λ • c.z) := fun s => by
  have pos : (0 : ℝ) < Λ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  obtain ⟨low, high⟩ := shifted_step_inequality hx (Λ • c.z) s
  rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div h₀] at low high
  refine comparable_element_bound_transfer c.H_dominates_image fun a => ?_
  rw [c.int.1 a]
  rcases le_or_gt ⌈a⌉ ⌈(s - B) / Λ⌉ with le | lt
  · rw [c.int.1] at high
    exact .inl (high.trans (c.z.anti (Int.cast_le.2 le)))
  · refine .inr ((c.z.anti ?_).trans low)
    have h₁ : ((⌈(s - B) / Λ⌉ + 1 : ℤ) : ℝ) ≤ ⌈a⌉ := Int.cast_le.2 lt
    have h₂ := Int.le_ceil ((s - B) / Λ)
    have h₃ : (s + B) / Λ ≤ (s - B) / Λ + 1 := by
      rw [div_add_one pos.ne']
      exact div_le_div_of_nonneg_right (by linarith) pos.le
    push_cast at h₁
    linarith

theorem projection_shift_identity {x : M.F} {B : ℝ} (hx : step_function_structure_entropy_decomposition_determinant.bounded_support_step x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0) (hΛ : 2 * B ≤ Λ) :
    c.map_gen_x.to_module_map x ⊞₂ Λ • c.z = x ⊞₂ Λ • c.z := by
  have fix : c.map_gen_x.to_module_map (Λ • c.z) = Λ • c.z := by rw [c.map_gen_x.group_action_smul_linear, projection_fixes_separated_point c c.H_dominates_image.mirror_point_n]
  rw [← projection_fixes_separated_point c (shifted_point_satisfies_separation c hx h₀ hΛ), c.map_gen_x.smul_preserves_sup, fix]
  rw [fix, bregman_smul_right, bregman_smul_right, c.eval_comap_eq_eval]

theorem isometry_projection_identity_equality (d : finite_strict_complete_distance.submodule_morphism M N) (hd : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map c.z) (d.to_module_map c.z')) {x : M.F} {B : ℝ≥0}
    (hx : step_function_structure_entropy_decomposition_determinant.bounded_support_step x B) (hip : inner_product_form (d.to_module_map x) (d.to_module_map c.z) = inner_product_form x c.z)
    (hk : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element (d.to_module_map c.z) (d.to_module_map c.z') (d.to_module_map x)) : d.to_module_map (c.map_gen_x.to_module_map x) = d.to_module_map x := by
  obtain ⟨eval_with_bound, h_triple_bound, -⟩ := triple_relation_preservation d hd (projection_preserves_separation c x)
  have box : ∀ (Λ : ℝ≥0) {y}, inner_product_form (d.to_module_map y) (d.to_module_map c.z) = inner_product_form y c.z →
      d.to_module_map (y ⊞₂ Λ • c.z) = d.to_module_map y ⊞₂ Λ • d.to_module_map c.z := fun Λ y hy => by
    rw [d.smul_preserves_sup, d.group_action_smul_linear]
    rw [d.group_action_smul_linear, bregman_smul_right, bregman_smul_right, hy]
  refine (hd.smul (2 * B + 1)).relation_descend (hd.mirror_smul_pair eval_with_bound _) (hd.mirror_smul_pair hk _) ?_
  rw [← box _ hip, ← box _ h_triple_bound, projection_shift_identity c hx (by positivity) (by push_cast; linarith)]

theorem approx_pair_morphism_fixes_image (d : finite_strict_complete_distance.submodule_morphism M N) (hd : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map c.z) (d.to_module_map c.z')) {x : M.F}
    (hip : inner_product_form (d.to_module_map x) (d.to_module_map c.z) ≤ inner_product_form x c.z) (hk : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element (d.to_module_map c.z) (d.to_module_map c.z') (d.to_module_map x)) :
    d.to_module_map (c.map_gen_x.to_module_map x) = d.to_module_map x := by
  have clip : ∀ A : ℝ≥0, d.to_module_map (c.map_gen_x.to_module_map (x.is_unit_dilation A)) = d.to_module_map (x.is_unit_dilation A) := fun A => by
    refine isometry_projection_identity_equality c d hd (step_function_structure_entropy_decomposition_determinant.truncation_has_bounded_support x A) ?_ (((scaled_step_factorization A x).map_gen_x d).step_bound_transfer hd hk)
    rw [dist_symm_normed_cone_structure, dist_symm_normed_cone_structure (x.is_unit_dilation A)]
    exact (scaled_step_factorization A x).eval_comap_eq_eval d (by rwa [dist_symm_normed_cone_structure, dist_symm_normed_cone_structure c.z])
  have lim := step_function_structure_entropy_decomposition_determinant.truncation_tendsto_self x
  exact tendsto_nhds_unique ((((d.projection_is_lipschitz_one.continuous.comp c.map_gen_x.projection_is_lipschitz_one.continuous).tendsto x).comp lim).congr clip)
    ((d.projection_is_lipschitz_one.continuous.tendsto x).comp lim)

theorem equivariant_projection_commutes {G : Type} [Group G] (a : group_action_on_matroid G M) (g : G) (h : a.to_module_map g c.z = c.z) (h' : a.to_module_map g c.z' = c.z')
    (ι : Type) [Fintype ι] (S : M.Sub ι) :
    c.map_gen_x.full_step_window_sub ι ((a.hom g).app ι S) = (a.hom g).app ι (c.map_gen_x.full_step_window_sub ι S) := by
  have sum : ∀ {y : M.F}, a.to_module_map g y = y → ∀ t,
      (a.hom g).app ι (matrix_step_filtration_foundations.singletons_iInf fun _ => y.step t) = matrix_step_filtration_foundations.singletons_iInf fun _ => y.step t := fun {y} hy t => by
    have step : (a.hom g).app Unit (y.step t) = y.step t := congrArg (fun w : M.F => w.step t) hy
    refine (OrderIso.map_iInf (α := M.Sub ι) (β := M.Sub ι) (a.togroup_action_on_matroid.group_action_order_iso g ι) _).trans (iInf_congr fun j => ?_)
    exact ((a.hom g).reindex_t_app _ _).trans (congrArg _ step)
  refine Eq.trans (iSup_congr fun m => ?_)
    (OrderIso.map_iSup (α := M.Sub ι) (β := M.Sub ι) (a.togroup_action_on_matroid.group_action_order_iso g ι) _).symm
  rw [matroid_structure_entropy_decomposition_determinant_2.group_action_on_matroid.group_action_order_iso_apply, (a.hom g).hom_map_inf_hom_submodule_lattice_action_2, (a.hom g).hom_map_sup_hom_submodule_lattice_action_2, (a.hom g).hom_map_inf_hom_submodule_lattice_action_2, sum h, sum h, sum h']

structure cell_structure (b b' : M.F) (k : ℕ) (c : matrix_step_filtration_foundations.pair_with_step_bound M) : Prop where
  z : c.z = matrix_step_filtration_foundations.step_function_truncate (k * k) ((k : ℝ≥0) • b)
  step_bound_transfer : ∀ x, step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element b b' x → step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element c.z c.z' x

theorem approx_pair_exists_isometry_step_approximation {b b' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair b b') {k : ℕ} (hk : k ≠ 0) : ∃ c, cell_structure b b' k c := by
  obtain ⟨c, -, hz, step_bound_transfer⟩ := matrix_step_filtration_foundations.pairing_extension h (δ := (k : ℝ≥0)⁻¹) (by positivity) 0 (k * k)
  rw [inv_inv, step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps] at hz
  exact ⟨c, hz, fun x hx a => step_bound_transfer _ (hx a)⟩

theorem morphism_commutes_with_scaling (d : finite_strict_complete_distance.submodule_morphism M N) (R : ℕ) (x : M.F) : d.to_module_map (matrix_step_filtration_foundations.step_function_truncate R x) = matrix_step_filtration_foundations.step_function_truncate R (d.to_module_map x) :=
  congrArg (step_function_structure_entropy_decomposition_determinant.is_unit_modulation 1 0 one_pos) (step_function_structure_entropy_decomposition_determinant.map_commutes_with_orthogonal_pair_lattice_steps_4 _ _ _ R x)

namespace cell_structure
variable {c} {b b' : M.F} {k : ℕ} (hc : cell_structure b b' k c) (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair b b') (hk : k ≠ 0)
include hc hk

theorem step_set_of_sub : step_factorization_property c.z b := fun a => by
  rw [hc.z, matrix_step_filtration_foundations.step_function_truncate, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (Nat.cast_ne_zero.2 hk)]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]

theorem tree_dist_le_step_dist : dist ((k : ℝ≥0)⁻¹ • c.z) b ≤ √M.top_val / k + dist b (b.is_unit_dilation k) := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  have round : dist ((k : ℝ≥0)⁻¹ • c.z) (b.is_unit_dilation k) ≤ √M.top_val / k := by
    have := step_function_structure_entropy_decomposition_determinant.floor_shift_dist_bound (θ := 0) one_pos ((k : ℝ≥0) • b.is_unit_dilation k)
    conv_lhs => rw [← inv_smul_smul₀ hk' (b.is_unit_dilation k)]
    rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, hc.z, matrix_step_filtration_foundations.step_function_truncate, Nat.cast_mul, scalar_mul_norm_commute hk', dist_comm, div_eq_inv_mul]
    rw [one_mul] at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  linarith [dist_triangle_right ((k : ℝ≥0)⁻¹ • c.z) b (b.is_unit_dilation k)]

omit hk in
include h in
theorem eval_with_bound : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element b b' c.z ∧ step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element b b' c.z' :=
  symmetric_relation_transfer h c.H_dominates_image (hc.step_bound_transfer b h.mirror_point_n) (hc.step_bound_transfer b' h.mirror_point_n_prime)

omit hk in
include h in
theorem dist_le' : dist ((k : ℝ≥0)⁻¹ • c.z') b' = dist ((k : ℝ≥0)⁻¹ • c.z) b :=
  dist_symmetric_parallel h (c.H_dominates_image.smul _) (h.mirror_smul_x (hc.eval_with_bound h).2 _) (c.H_dominates_image.mirror_smul_pair (hc.step_bound_transfer b h.mirror_point_n) _)

theorem map_gen_x (d : finite_strict_complete_distance.submodule_morphism M N) (hd : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map b) (d.to_module_map b')) :
    ∃ e, cell_structure (d.to_module_map b) (d.to_module_map b') k e ∧ e.z = d.to_module_map c.z ∧ e.z' = d.to_module_map c.z' := by
  obtain ⟨e, he⟩ := approx_pair_exists_isometry_step_approximation hd hk
  have hz : e.z = d.to_module_map c.z := by rw [he.z, hc.z, morphism_commutes_with_scaling, d.group_action_smul_linear]
  obtain ⟨eval_with_bound, hip, -⟩ := triple_relation_preservation d hd (hc.eval_with_bound (orthogonality_preserved_by_partial_spectral_sum d hd)).2
  have H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map c.z') (d.to_module_map c.z) :=
    isometry_preserves_parallel d c.H_dominates_image.symm ((hc.step_set_of_sub hk).eval_comap_eq_eval d hip.le).le
  exact ⟨e, he, hz, (step_uniqueness e.H_dominates_image (hz ▸ H_dominates_image.symm) (he.step_bound_transfer _ eval_with_bound)).symm⟩

theorem approx_pair_morphism_fixes_image (d : finite_strict_complete_distance.submodule_morphism M N) (hd : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map b) (d.to_module_map b')) {x : M.F}
    (hip : inner_product_form (d.to_module_map x) (d.to_module_map b) ≤ inner_product_form x b) (hx : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element (d.to_module_map b) (d.to_module_map b') (d.to_module_map x)) :
    d.to_module_map (c.map_gen_x.to_module_map x) = d.to_module_map x := by
  obtain ⟨e, he, hz, hz'⟩ := hc.map_gen_x hk d hd
  exact isometry_step_approximation.approx_pair_morphism_fixes_image c d (hz ▸ hz' ▸ e.H_dominates_image) ((hc.step_set_of_sub hk).eval_comap_eq_eval d hip).le (hz ▸ hz' ▸ he.step_bound_transfer _ hx)

omit hk in
include h in
theorem greedy_fix {G : Type} [Group G] (a : group_action_on_matroid G M) (g : G) (hb : a.to_module_map g b = b) (hb' : a.to_module_map g b' = b') :
    a.to_module_map g c.z = c.z ∧ a.to_module_map g c.z' = c.z' := by
  have hz : a.to_module_map g c.z = c.z := by
    conv_rhs => rw [hc.z, ← hb]
    rw [hc.z]
    exact congrArg (step_function_structure_entropy_decomposition_determinant.is_unit_modulation 1 0 one_pos) ((isometry_commutes_with_action _ _ _ _).trans (congrArg _ (isometry_preserves_smul_matroid_filtration_valuation _ _ _ _)))
  have H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (a.to_module_map g c.z) (a.to_module_map g c.z') := (isometry_preserves_relation_iff _ _).2 c.H_dominates_image
  have eval_with_bound : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element (a.to_module_map g b) (a.to_module_map g b') (a.to_module_map g c.z') := (isometry_preserves_ternary_relation_iff _ _).2 (hc.eval_with_bound h).2
  rw [hz] at H_dominates_image
  rw [hb, hb'] at eval_with_bound
  exact ⟨hz, step_uniqueness c.H_dominates_image H_dominates_image (hc.step_bound_transfer _ eval_with_bound)⟩
end cell_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds.isometry_step_approximation
