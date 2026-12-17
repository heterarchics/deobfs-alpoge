module

public import Proofs.floor_disagreement_sets

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K}

theorem coupling_condition.morphism_preserves_relation {V V' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {e : matrix_step_filtration_foundations.pair_with_step_bound M} (he : coupling_condition V V' κ θ R e)
    (hκ : κ ≠ 0) (d : finite_strict_complete_distance.submodule_morphism M N) (hd : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map V) (d.to_module_map V')) :
    ∃ e' : matrix_step_filtration_foundations.pair_with_step_bound N, coupling_condition (d.to_module_map V) (d.to_module_map V') κ θ R e' ∧ e'.z = d.to_module_map e.z ∧ e'.z' = d.to_module_map e.z' := by
  obtain ⟨e', coroot_commutes_with_other_e⟩ := coupling_exists hd hκ θ R
  have hz : e'.z = d.to_module_map e.z := by
    rw [coroot_commutes_with_other_e.z, he.z]
    exact (map_commutes_with_coupling_construction _ _ _ R κ θ V).symm
  obtain ⟨step_bound_transfer, prod, -⟩ := triple_relation_preservation d hd he.eval_with_bound.2
  refine ⟨e', coroot_commutes_with_other_e, hz, coroot_commutes_with_other_e.component_equality_from_relation (dist_zero_sufficient ?_ ?_) step_bound_transfer⟩
  · rw [hz, map_preserves_norm_probabilistic_independence_bounds_3, map_preserves_norm_probabilistic_independence_bounds_3, (dist_zero_characterization e.H_dominates_image).1]
  · rw [hz, map_preserves_norm_probabilistic_independence_bounds_3, ← (dist_zero_characterization e.H_dominates_image).2.1]
    exact (step_function_structure_entropy_decomposition_determinant.norm_preservation_trivial_steps _ _ _ (by rw [dist_symm_normed_cone_structure, dist_symm_normed_cone_structure V]; exact prod.le) (he.step_trichotomy hκ)).le

theorem meet_commutes_with_morphism_probabilistic_independence_bounds_2 {e : matrix_step_filtration_foundations.pair_with_step_bound M} {e' : matrix_step_filtration_foundations.pair_with_step_bound N} (d : finite_strict_complete_distance.submodule_morphism M N) (hR : e'.R = e.R) (hz : e'.z = d.to_module_map e.z)
    (hz' : e'.z' = d.to_module_map e.z') {S : M.Sub Unit} (hS : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S)
    (hS' : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e'.z e'.z' (d.full_step_window_sub Unit S)) {m : ℤ} (hm : m ∈ integer_interval_from_radius e') :
    d.full_step_window_sub Unit S ⊓ meet_step_sub e' m = d.full_step_window_sub Unit (S ⊓ meet_step_sub e m) := by
  have le : ∀ m, d.full_step_window_sub Unit (S ⊓ meet_step_sub e m) ≤ d.full_step_window_sub Unit S ⊓ meet_step_sub e' m := fun m => by
    rw [meet_step_sub, meet_step_sub, hz, hz']
    exact ((d.full_step_window_sub Unit).monotone.map_inf_le _ _).trans (inf_le_inf_left _ ((d.full_step_window_sub Unit).monotone.map_inf_le _ _))
  have sum : ∑ m ∈ integer_interval_from_radius e', val (d.full_step_window_sub Unit (S ⊓ meet_step_sub e m)) = ∑ m ∈ integer_interval_from_radius e', val (d.full_step_window_sub Unit S ⊓ meet_step_sub e' m) := by
    rw [← val_decomposition_probabilistic_independence_bounds hS', integer_interval_from_radius, hR]
    simp only [finite_strict_complete_distance.val_unfold, d.length_preserved_by_graded]
    exact (val_decomposition_probabilistic_independence_bounds hS).symm
  exact (valued_lattice.val_antisymm (le m)
    ((Finset.sum_eq_sum_iff_of_le fun m _ => valued_lattice.val_monotone_modular_lattice_metric_2 (le m)).1 sum m hm).ge).symm

theorem sum_invariance_under_bijective_reindexing {ι : Type} [Fintype ι] {e : matrix_step_filtration_foundations.pair_with_step_bound M} {x y : ι → M.F} {z : M.F}
    (hx : ∀ i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels e.z e.z' (x i)) (hy : ∀ i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels e.z e.z' (y i)) (hz : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels e.z e.z' z)
    {σ : ℤ → ι → ι} (hσ : ∀ m, Function.Bijective (σ m))
    (h : ∀ i, ∀ m ∈ integer_interval_from_radius e, ∀ t, (x i).step t ⊓ meet_step_sub e m = (y (σ m i)).step t ⊓ meet_step_sub e m) :
    ∑ i, inner_product_form (x i) z = ∑ i, inner_product_form (y i) z := by
  rw [Finset.sum_congr rfl fun i _ => step_function_structure_entropy_decomposition_determinant.bilinear_form_integral_formula (x i) z,
    Finset.sum_congr rfl fun i _ => step_function_structure_entropy_decomposition_determinant.bilinear_form_integral_formula (y i) z,
    ← integral_finsetSum _ fun i _ => step_function_structure_entropy_decomposition_determinant.step_difference_integrable_orthogonal_pair_lattice_steps_2 _ z,
    ← integral_finsetSum _ fun i _ => step_function_structure_entropy_decomposition_determinant.step_difference_integrable_orthogonal_pair_lattice_steps_2 _ z]
  congr 1
  ext t
  simp only [Finset.sum_sub_distrib, evaluation_decomposition_probabilistic_independence_bounds (hx _ t) hz, evaluation_decomposition_probabilistic_independence_bounds (hy _ t) hz]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [h _ m hm]
  exact (hσ m).sum_comp fun i => inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero ((y i).step t ⊓ meet_step_sub e m)) z

private theorem uniform_fiber_equiv_by_perm {J : ℕ} (left_kernel_of_one_minus_eps : 0 < J) (m : ℤ) : ∃ σ : Fin J → Fin J, Function.Bijective σ ∧
    ∀ i : Fin J, Int.fract ((((i : ℕ) : ℝ) - m) / J) = ((σ i : ℕ) : ℝ) / J := by
  have hJ' : (0 : ℤ) < J := Nat.cast_pos.2 left_kernel_of_one_minus_eps
  have nonneg : ∀ k : ℤ, 0 ≤ k % J := fun k => Int.emod_nonneg k hJ'.ne'
  refine ⟨fun i => ⟨(((i : ℕ) - m) % J).toNat, (Int.toNat_lt (nonneg _)).2 (Int.emod_lt_of_pos _ hJ')⟩,
    Finite.injective_iff_bijective.1 fun i i' h => Fin.ext ?_, fun i => ?_⟩
  · have e : (((i : ℕ) : ℤ) - m) % J = ((i' : ℕ) - m) % J := by
      have := congrArg (fun k : Fin J => ((k : ℕ) : ℤ)) h
      simpa only [Int.toNat_of_nonneg (nonneg _)] using this
    have e' := Int.ModEq.add_right m e
    rw [sub_add_cancel, sub_add_cancel] at e'
    exact Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.1 e') i.2 i'.2
  · rw [← Int.cast_natCast (R := ℝ) (Int.toNat _), Int.toNat_of_nonneg (nonneg _),
      ← Int.fract_div_intCast_eq_div_intCast_mod]
    push_cast
    rfl

variable [Infinite K] {p : ℕ} [Fact p.Prime] {Λ : chain_threshold_structure K} {α α' β β' : M.F}
theorem approximation_bound_with_theta (hM : M.top_val = 1) (H : paired_relation α α' β β') (hβ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair β' β) (ξ : transcendental_extension_transcendental_valuation_approximation_2 Λ M)
    (hξ : ∀ t, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (α ⊞₂ β) (α' ⊞₂ β') (ξ.support_pair t)) (s : OnePoint K) (d : finite_strict_complete_distance.submodule_morphism M N)
    (hd : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map (α ⊞₂ β)) (d.to_module_map (α' ⊞₂ β'))) (z : N.F)
    (hz : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (d.to_module_map (α ⊞₂ β)) (d.to_module_map (α' ⊞₂ β')) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ j_lower_bound : ℕ, ∀ ϱ ≥ j_lower_bound, ∀ j, ∃ θ ∈ Set.Ico (0 : ℝ) 1,
      inner_product_form (d.to_module_map (ξ.proj_map_x j s (choose_valuation_data p hβ j θ ϱ))) z - ε ≤ inner_product_form (d.to_module_map (ξ.proj_map_x j s (choose_valuation_data p H.orthogonality_pair j θ ϱ))) z := by
  have hn := norm_nonneg_normed_cone_structure_2 z
  obtain ⟨j_lower_bound, J, left_kernel_of_one_minus_eps, main⟩ := equidistribution_covering_bound (p := p) hM H hβ ξ hξ s (show 0 < ε / (norm_from_origin z + 1) by positivity)
  refine ⟨j_lower_bound, fun ϱ h_kernel_cond j => ?_⟩
  obtain ⟨e, c, κ, R, hκ, he, hc, of_target⟩ := main ϱ h_kernel_cond j
  obtain ⟨e', coroot_commutes_with_other_e, int_mv_polynomial_eval, w_relation_result⟩ := he.morphism_preserves_relation hκ d hd
  have neg_varpi_le_xi : ∀ t, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels e.z e.z' (ξ.support_pair t) := fun t => he.step_bound_transfer (hξ t)
  have unit_ball_embedding := fun i => ξ.preserves_relation_under_construction j s (c i) e.H_dominates_image neg_varpi_le_xi (hc i).step_bound_transfer.1 (hc i).step_bound_transfer.2
  have bounding_sequence := fun θ => ξ.preserves_relation_under_construction j s (choose_valuation_data p H.orthogonality_pair j θ ϱ) e.H_dominates_image neg_varpi_le_xi (H.box_product_projection_bound he j θ ϱ).1
    (H.box_product_projection_bound he j θ ϱ).2
  have down : ∀ {x : M.F}, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels e.z e.z' x → step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels e'.z e'.z' (d.to_module_map x) := fun hx => by
    have H_dominates_image := e'.H_dominates_image
    rw [int_mv_polynomial_eval, w_relation_result] at H_dominates_image ⊢
    exact (triple_relation_preservation d H_dominates_image hx).1
  choose σ hσ fract using uniform_fiber_equiv_by_perm left_kernel_of_one_minus_eps
  have perm : ∑ i, inner_product_form (d.to_module_map (ξ.proj_map_x j s (c i))) z =
      ∑ i : Fin J, inner_product_form (d.to_module_map (ξ.proj_map_x j s (choose_valuation_data p H.orthogonality_pair j ((i : ℕ) / J) ϱ))) z := by
    refine sum_invariance_under_bijective_reindexing (fun i => down (unit_ball_embedding i)) (fun i => down (bounding_sequence _)) (coroot_commutes_with_other_e.step_bound_transfer hz) hσ fun i m hm t => ?_
    have hR := coroot_commutes_with_other_e.range.trans he.range.symm
    refine (meet_commutes_with_morphism_probabilistic_independence_bounds_2 d hR int_mv_polynomial_eval w_relation_result (unit_ball_embedding i t) (down (unit_ball_embedding i) t) hm).trans
      (Eq.trans ?_ (meet_commutes_with_morphism_probabilistic_independence_bounds_2 d hR int_mv_polynomial_eval w_relation_result (bounding_sequence _ t) (down (bounding_sequence _) t) hm).symm)
    rw [step_meet_congr j s ξ neg_varpi_le_xi (hc i).step_bound_transfer (H.box_product_projection_bound he j _ ϱ) ((hc i).eq m), fract]
  have term : ∀ i : Fin J, inner_product_form (d.to_module_map (ξ.proj_map_x j s (choose_valuation_data p hβ j ((i : ℕ) / J) ϱ))) z - inner_product_form (d.to_module_map (ξ.proj_map_x j s (c i))) z ≤
      norm_from_origin z * dist (ξ.proj_map_x j s (c i)) (ξ.proj_map_x j s (choose_valuation_data p hβ j ((i : ℕ) / J) ϱ)) := fun i => by
    rw [dist_symm_normed_cone_structure _ z, dist_symm_normed_cone_structure _ z, dist_comm]
    refine (bregman_one_sided_lipschitz _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hn)
    simpa using (map_is_lipschitz_one_probabilistic_independence_bounds d).dist_le_mul _ _
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => term i
  rw [Finset.sum_sub_distrib, perm, ← Finset.mul_sum] at sum
  have small : norm_from_origin z * (J * (ε / (norm_from_origin z + 1))) ≤ J * ε := by
    rw [mul_left_comm, ← mul_div_assoc]
    gcongr
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) ⟨⟨0, left_kernel_of_one_minus_eps⟩, Finset.mem_univ _⟩
    (f := fun i : Fin J => inner_product_form (d.to_module_map (ξ.proj_map_x j s (choose_valuation_data p hβ j ((i : ℕ) / J) ϱ))) z - ε)
    (g := fun i : Fin J => inner_product_form (d.to_module_map (ξ.proj_map_x j s (choose_valuation_data p H.orthogonality_pair j ((i : ℕ) / J) ϱ))) z) (by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left of_target hn])
  exact ⟨_, ⟨by positivity, (div_lt_one (Nat.cast_pos.2 left_kernel_of_one_minus_eps)).2 (Nat.cast_lt.2 i.2)⟩, hi⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
