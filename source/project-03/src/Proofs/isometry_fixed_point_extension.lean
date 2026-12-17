module

public import Proofs.separation_projection_isometry
public import Proofs.ultrafilter_limit_submodules

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.isometry_step_approximation
open normed_smul_metric_space katet_metric_space
variable {K : Type} [Field K] {G : Type} [Group G]

section step_function_is_staircase
variable {M : finite_strict_complete_distance.{0} K} {b b' : M.F} {c : ℕ → matrix_step_filtration_foundations.pair_with_step_bound M} (hc : ∀ n, cell_structure b b' (n + 1) (c n))
include hc

theorem tendsto_scaled_z_to_zero : Tendsto (fun n : ℕ => dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b) atTop (𝓝 0) := by
  have lim := ((tendsto_const_div_atTop_nhds_zero_nat (√M.top_val)).add (step_function_structure_entropy_decomposition_determinant.truncation_converges_orthogonal_pair_lattice_steps b)).comp
    (tendsto_add_atTop_nat 1)
  rw [add_zero] at lim
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hc n).tree_dist_le_step_dist n.succ_ne_zero) lim

theorem tendsto_conjugate_pair (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair b b') (x : M.F) :
    Tendsto (fun n => inner_product_form ((c n).map_gen_x.to_module_map x) b) atTop (𝓝 (inner_product_form x b)) ∧
      Tendsto (fun n => inner_product_form ((c n).map_gen_x.to_module_map x) b') atTop (𝓝 (-inner_product_form x b)) := by
  have lim := (tendsto_scaled_z_to_zero hc).const_mul (2 * norm_from_origin x)
  rw [mul_zero] at lim
  have monoid_inequality_bound : ∀ n, |inner_product_form ((c n).map_gen_x.to_module_map x) b - inner_product_form x b| ≤ 2 * norm_from_origin x * dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b ∧
      |inner_product_form ((c n).map_gen_x.to_module_map x) b' - -inner_product_form x b| ≤ 2 * norm_from_origin x * dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b := fun n => by
    set δ : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)⁻¹
    have h₁ := abs_le.1 (bregman_abs_lipschitz ((c n).map_gen_x.to_module_map x) (δ • (c n).z) b)
    have h₂ := abs_le.1 (bregman_abs_lipschitz ((c n).map_gen_x.to_module_map x) (δ • (c n).z') b')
    have h₃ := abs_le.1 (bregman_abs_lipschitz x (δ • (c n).z) b)
    have h₄ := (((c n).H_dominates_image.smul δ).step_decomposition_iff _).1 ((c n).H_dominates_image.mirror_smul_pair (projection_preserves_separation (c n) x) δ)
    have h₅ : inner_product_form ((c n).map_gen_x.to_module_map x) (δ • (c n).z) = inner_product_form x (δ • (c n).z) := by
      rw [bregman_smul_right, bregman_smul_right, (c n).eval_comap_eq_eval]
    rw [(hc n).dist_le' h] at h₂
    rw [(c n).map_gen_x.norm_preserved_under_partial_spectral_sum] at h₁ h₂
    exact ⟨abs_le.2 ⟨by linarith [h₁.2, h₃.1], by linarith [h₁.1, h₃.2]⟩,
      abs_le.2 ⟨by linarith [h₂.2, h₃.2], by linarith [h₂.1, h₃.1]⟩⟩
  exact ⟨tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (monoid_inequality_bound n).1) lim),
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (monoid_inequality_bound n).2) lim)⟩

theorem dist_inequality_via_approximation (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair b b') {N : finite_strict_complete_distance.{0} K} {g : finite_strict_complete_distance.submodule_morphism M N} {V' : N.F} (hg : finite_strict_complete_distance.isometric_submodule_morphism g b V')
    (n : ℕ) (x y : M.F) : dist (g.to_module_map x) (g.to_module_map y) ≤ dist ((c n).map_gen_x.to_module_map x) ((c n).map_gen_x.to_module_map y) := by
  obtain rfl := parallel_image_is_V_prime hg h
  have factor := fun w => (hc n).approx_pair_morphism_fixes_image n.succ_ne_zero g hg.H_dominates_image (hg.up_n_eq_low_iff w).le (hg.step_bound_transfer w)
  rw [← factor x, ← factor y]
  simpa using g.projection_is_lipschitz_one.dist_le_mul _ _
end step_function_is_staircase

theorem isometry_extension_criterion {M N P : finite_strict_complete_distance.{0} K} {g : finite_strict_complete_distance.submodule_morphism M N} {D : finite_strict_complete_distance.submodule_morphism M P} {V : M.F} {V' : N.F} {W : P.F}
    (hg : finite_strict_complete_distance.isometric_submodule_morphism g V V') (H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (D.to_module_map V) W) (step_bound_transfer : ∀ x, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (D.to_module_map V) W (D.to_module_map x))
    (up_n_eq_low_iff : ∀ x, inner_product_form (D.to_module_map x) (D.to_module_map V) = inner_product_form x V)
    (le : ∀ x y, dist (g.to_module_map x) (g.to_module_map y) ≤ dist (D.to_module_map x) (D.to_module_map y)) : finite_strict_complete_distance.isometric_submodule_morphism D V W := by
  refine ⟨H_dominates_image, step_bound_transfer, up_n_eq_low_iff, fun x y => ?_⟩
  have box : ∀ (r : ℝ≥0) w, D.to_module_map (r • V ⊞₂ w) = D.to_module_map w ⊞₂ r • D.to_module_map V := fun r w => by
    rw [add2_comm, D.smul_preserves_sup, D.group_action_smul_linear]
    rw [D.group_action_smul_linear, bregman_smul_right, bregman_smul_right, up_n_eq_low_iff]
  have ge : dist (D.to_module_map x) (D.to_module_map y) ≤ dist (g.to_module_map x) (g.to_module_map y) := ge_of_tendsto' (hg.dist_eq x y) fun r => by
    rw [← (H_dominates_image.smul r).shift_isometry (H_dominates_image.mirror_smul_pair (step_bound_transfer x) r) (H_dominates_image.mirror_smul_pair (step_bound_transfer y) r), ← box, ← box]
    simpa using D.projection_is_lipschitz_one.dist_le_mul _ _
  rw [le_antisymm ge (le x y)]
  exact hg.dist_eq x y

theorem extension_of_invariant_pair (S : partial_rref_form K G) (b b' : S.src.M.F) (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (S.d.to_module_map b) (S.d.to_module_map b'))
    (hb : ∀ g, S.src.a.to_module_map g b = b) (hb' : ∀ g, S.src.a.to_module_map g b' = b') :
    ∃ (T : partial_rref_form K G) (E : Ext S T) (c : equivariant_matroid_morphism S.src.a T.src.a), finite_strict_complete_distance.isometric_submodule_morphism c.tosubmodule_morphism b (E.i.to_module_map b') ∧
      (∀ x, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels b b' x → c.to_module_map x = E.i.to_module_map x) ∧
      ∀ x, inner_product_form (S.d.to_module_map x) (S.d.to_module_map b) ≤ inner_product_form x b → step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (S.d.to_module_map b) (S.d.to_module_map b') (S.d.to_module_map x) →
        T.d.to_module_map (c.to_module_map x) = E.i'.to_module_map (S.d.to_module_map x) := by
  have ho : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair b b' := orthogonality_preserved_by_partial_spectral_sum S.d.tosubmodule_morphism h
  choose c hc using fun n : ℕ => approx_pair_exists_isometry_step_approximation ho n.succ_ne_zero
  obtain ⟨T, ⟨E⟩⟩ := ultrafilter_extension_exists (hyperfilter ℕ) S
  have one : ∀ _ : ℕ, S.src.M.top_val = 1 := fun _ => S.src.one
  obtain ⟨D, full_step_window_sub, to_module_map⟩ := E.U.morphism_preserves_relation one Set.univ univ_mem fun n _ => (c n).map_gen_x
  have kernel_trivial_on_subspace := fun x => (to_module_map x (fun n => (c n).map_gen_x.to_module_map x) fun _ _ => rfl).1
  have lim := fun x => (to_module_map x (fun n => (c n).map_gen_x.to_module_map x) fun _ _ => rfl).2
  have r_equivariance_under_sl2z : ∀ g ι [Fintype ι] (A : S.src.M.Sub ι),
      D.full_step_window_sub ι ((S.src.a.hom g).app ι A) = (T.src.a.hom g).app ι (D.full_step_window_sub ι A) := fun g ι _ A => by
    rw [full_step_window_sub ι A _ fun _ _ => rfl, E.act]
    symm
    refine (full_step_window_sub ι _ _ fun n _ => ?_).symm
    obtain ⟨hz, hz'⟩ := (hc n).greedy_fix ho S.src.a g (hb g) (hb' g)
    exact (equivariant_projection_commutes (c n) S.src.a g hz hz' ι A).symm
  have fix : ∀ x, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels b b' x → D.to_module_map x = E.i.to_module_map x := fun x hx => by
    rw [lim, E.constant_seq_limit_eq_embedding_i]
    exact congrArg _ (funext fun n => projection_fixes_separated_point (c n) ((hc n).step_bound_transfer x hx))
  have prod : ∀ x, inner_product_form (D.to_module_map x) (E.i.to_module_map b) = inner_product_form x b ∧ inner_product_form (D.to_module_map x) (E.i.to_module_map b') = -inner_product_form x b := fun x => by
    rw [lim, E.constant_seq_limit_eq_embedding_i, E.constant_seq_limit_eq_embedding_i]
    exact ⟨tendsto_nhds_unique (E.U.inner_product_tendsto one (kernel_trivial_on_subspace x) (stewart_theorem_identity.const b))
        ((tendsto_conjugate_pair hc ho x).1.mono_left Nat.hyperfilter_le_atTop),
      tendsto_nhds_unique (E.U.inner_product_tendsto one (kernel_trivial_on_subspace x) (stewart_theorem_identity.const b'))
        ((tendsto_conjugate_pair hc ho x).2.mono_left Nat.hyperfilter_le_atTop)⟩
  have H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (E.i.to_module_map b) (E.i.to_module_map b') := (isometry_preserves_relation_iff _ _).2 ho
  rw [← fix b ho.mirror_point_n] at prod H_dominates_image
  obtain ⟨N, g, V', hg⟩ := S.src.M.exists_quotient_by_direction b
  refine ⟨T, E.toExt, ⟨D, r_equivariance_under_sl2z⟩, ?_, fix, fun x hip hx => ?_⟩
  · refine isometry_extension_criterion hg H_dominates_image (fun x => (H_dominates_image.step_decomposition_iff _).2 ?_) (fun x => (prod x).1) fun x y => ?_
    · rw [(prod x).1, (prod x).2, add_neg_cancel]
    · rw [lim, lim]
      exact ge_of_tendsto' (E.U.distance_tendsto one (kernel_trivial_on_subspace x) (kernel_trivial_on_subspace y)) fun n => dist_inequality_via_approximation hc ho hg n x y
  · refine (congrArg T.d.to_module_map (lim x)).trans ?_
    rw [E.distance_commutes_with_ultrafilter_limit (kernel_trivial_on_subspace x), E.constant_seq_limit_eq_embedding_i_prime]
    exact congrArg _ (funext fun n => (hc n).approx_pair_morphism_fixes_image n.succ_ne_zero S.d.tosubmodule_morphism h hip hx)

theorem invariant_vector_transfer (O : equivariant_module K G) (V : O.M.F) (hV : ∀ g, O.a.to_module_map g V = V) :
    ∃ (O' : equivariant_module K G) (c : equivariant_matroid_morphism O.a O'.a) (V' : O'.M.F),
      finite_strict_complete_distance.isometric_submodule_morphism c.tosubmodule_morphism V V' ∧ ∀ g, O'.a.to_module_map g V' = V' := by
  obtain ⟨N, d, V', a', full_step_window_sub, r_equivariance_under_sl2z, fix, -⟩ := O.M.exists_embedding_preserving_invariant_subspace V ⟨O.a.togroup_action_on_matroid, O.a.log_cubed_bound⟩ hV
  exact ⟨⟨N, ⟨a'.togroup_action_on_matroid, a'.log_cubed_bound⟩, d.top_val.trans O.one⟩, ⟨d, r_equivariance_under_sl2z⟩, V', full_step_window_sub, fix⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.isometry_step_approximation
