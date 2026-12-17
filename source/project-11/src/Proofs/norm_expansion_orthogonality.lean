module

public import Proofs.separated_equal_norm
import Proofs.approximation_extension_compatibility

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

theorem norm_sq_expansion_two_vectors {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {n n' x : X} (h : n ⊞₂ n' = 0)
    (hx : sieve_parameter_conditions n n' x) (a b : ℝ≥0) :
    norm_from_origin (x ⊞₂ a • n ⊞₂ b • n') ^ 2 = norm_from_origin x ^ 2 + 2 * (a - b) * inner_product_form x n + (a - b) ^ 2 * norm_from_origin n ^ 2 := by
  have hn : sieve_parameter_conditions n n' (a • n) := (zero_mem_congruence_set h).smul a
  have h₁ : inner_product_form (x ⊞₂ a • n) n + inner_product_form (x ⊞₂ a • n) n' = 0 := sieve_parameter_conditions.box h hx hn
  have h₂ := sieve_parameter_conditions.norm_add_distrib h hx hn
  rw [bregman_smul_right, inner_self_eq_norm_sq_normed_cone_structure_2, dist_symm_normed_cone_structure, dist_symm_normed_cone_structure n x] at h₂
  rw [norm_add_sq_x, norm_add_sq_x, norm_smul_normed_cone_structure, norm_smul_normed_cone_structure, bregman_smul_right, bregman_smul_right, (dist_zero_characterization h).1,
    show inner_product_form (x ⊞₂ a • n) n' = -(inner_product_form x n + a * norm_from_origin n ^ 2) by linarith]
  ring

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N : Finset (OnePoint K)} {z y : OnePoint K → weight_support_and_adic_conditions M} {n n' : weight_support_and_adic_conditions M}

omit [Infinite K] in
theorem mirror_eq_alternate_char (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') {x : weight_support_and_adic_conditions M} : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' x ↔ sieve_parameter_conditions n n' x := h.step_decomposition_iff x
omit [Infinite K] in
theorem filter_rel_symm (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n' n := (add2_comm _ _).trans h

theorem inner_product_sum_decomposition_probabilistic_independence_bounds_2 (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (z v)) (s) :
    inner_product_form (limit_of_frobenius_twists p N z s) n = ∑ v ∈ N, inner_product_form (z v) n := by
  have h₁ := sum_eval_le_agg_eval p N z s n
  have h₂ := sum_eval_le_agg_eval p N z s n'
  have h₃ := h.mirror_inner_product_nonpos (limit_of_frobenius_twists p N z s)
  have h₄ : ∑ v ∈ N, inner_product_form (z v) n + ∑ v ∈ N, inner_product_form (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v boolean_component_weight => (h.step_decomposition_iff _).1 (hk v boolean_component_weight)
  linarith

theorem norm_sq_expansion_weighted_sum (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (z v)) (a b : OnePoint K → ℝ≥0) (s) :
    norm_from_origin (limit_of_frobenius_twists p N (fun v => z v ⊞₂ a v • n ⊞₂ b v • n') s) ^ 2 = norm_from_origin (limit_of_frobenius_twists p N z s) ^ 2 +
      2 * ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) * ∑ v ∈ N, inner_product_form (z v) n +
      ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) ^ 2 * norm_from_origin n ^ 2 := by
  have hk' : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n' n (z v ⊞₂ a v • n) := fun v boolean_component_weight => (mirror_eq_alternate_char (filter_rel_symm h)).2
    (sieve_parameter_conditions.box h ((mirror_eq_alternate_char h).1 (hk v boolean_component_weight)) ((zero_mem_congruence_set h).smul _)).symm
  rw [shift_linearity_of_construction p N _ s (filter_rel_symm h) hk' b, shift_linearity_of_construction p N z s h hk a,
    norm_sq_expansion_two_vectors h ((mirror_eq_alternate_char h).1 (distance_preserved_under_construction p N z s h hk)), inner_product_sum_decomposition_probabilistic_independence_bounds_2 h hk]

section section_name_19
open Classical
variable {a : OnePoint K}
omit [Field K] [Infinite K] in
private theorem kronecker_delta_sum_probabilistic_independence_bounds (ha : a ∈ N) : ∑ v ∈ N, (if v = a then 1 else 0 : ℝ≥0) = 1 := by simp [ha]
omit [Field K] [Infinite K] in
private theorem off_diagonal_constant_sum (ha : a ∈ N) (c : ℝ≥0) :
    ((∑ v ∈ N, (if v = a then 0 else c) : ℝ≥0) : ℝ) = (N.card - 1) * c := by
  rw [← Finset.add_sum_erase _ _ ha, ite_eq_left rfl, zero_add,
    Finset.sum_congr rfl (g := fun _ => c) fun v boolean_component_weight => ite_eq_right (Finset.ne_of_mem_erase boolean_component_weight), Finset.sum_const,
    Finset.card_erase_of_mem ha, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
    Nat.cast_sub (Finset.card_pos.2 ⟨a, ha⟩), Nat.cast_one]

theorem norm_bound_erase_one_element (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (z v)) (ha : a ∈ N) (hza : z a = n)
    {c : ℝ≥0} (hc : (N.card - 1 : ℝ) * c = 1) (s) :
    norm_from_origin (limit_of_frobenius_twists p N z s) ≤ ∑ v ∈ N.erase a, norm_from_origin (z v ⊞₂ c • n) := by
  set u : OnePoint K → weight_support_and_adic_conditions M := fun v => if v = a then 0 else z v ⊞₂ c • n with hu
  have hku : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (u v) := fun v boolean_component_weight => (mirror_eq_alternate_char h).2 <| by
    simp only [hu]
    split_ifs
    exacts [dist_relation_zero _ _, sieve_parameter_conditions.box h ((mirror_eq_alternate_char h).1 (hk v boolean_component_weight)) ((zero_mem_congruence_set h).smul _)]
  have e : ∀ v ∈ N, z v = u v ⊞₂ (if v = a then 1 else 0 : ℝ≥0) • n ⊞₂ (if v = a then 0 else c) • n' := by
    intro v boolean_component_weight
    by_cases hva : v = a
    · simp [hu, hva, hza]
    · simpa [hu, hva] using
        (sieve_parameter_conditions.relation_descend (dist_zero_scalar_mul h c) (x := z v) (((mirror_eq_alternate_char h).1 (hk v boolean_component_weight)).subrelation_scalar_mult c)).symm
  have h₁ := norm_sq_expansion_weighted_sum (p := p) h hku (fun v => if v = a then 1 else 0) (fun v => if v = a then 0 else c) s
  rw [← congr_valuation_probabilistic_independence_bounds p N z _ s e, kronecker_delta_sum_probabilistic_independence_bounds ha, off_diagonal_constant_sum ha, hc] at h₁
  have h₂ : norm_from_origin (limit_of_frobenius_twists p N z s) = norm_from_origin (limit_of_frobenius_twists p N u s) :=
    (sq_eq_sq₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _)).1 (by simpa using h₁)
  refine h₂.trans_le ((norm_agg_le_sum_norm p N u s).trans_eq ?_)
  rw [← Finset.add_sum_erase _ _ ha, show u a = 0 from ite_eq_left rfl, norm_zero_normed_cone_structure_2, zero_add]
  exact Finset.sum_congr rfl fun v boolean_component_weight => congrArg norm_from_origin (ite_eq_right (Finset.ne_of_mem_erase boolean_component_weight))

theorem norm_sq_bound_equal_inner_products_probabilistic_independence_bounds_2 {q : ℕ} (hq : N.card = q + 1) (h0 : 0 < q) {m t : ℝ} (hm : ∀ v ∈ N, norm_from_origin (z v) ^ 2 = m)
    (ht : ∀ v ∈ N, ∀ v' ∈ N, v ≠ v' → inner_product_form (z v) (z v') = t) (s) :
    norm_from_origin (limit_of_frobenius_twists p N z s) ^ 2 ≤ (q ^ 2 + 1) * m + 2 * q * t := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < N.card by omega)
  obtain ⟨M', d, V', hd⟩ := finite_strict_complete_distance.exists_quotient_by_direction M (z a)
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have h₁ := norm_bound_erase_one_element (p := p) (z := fun v => d.to_module_map (z v)) hd.H_dominates_image (fun v _ => hd.step_bound_transfer _) ha rfl
    (c := (q : ℝ≥0)⁻¹) (by rw [hq]; push_cast; field_simp; ring) s
  set r := √(m + m / q ^ 2 + 2 * t / q) with hr
  have reindex_valuation : ∀ v ∈ N.erase a, norm_from_origin (d.to_module_map (z v) ⊞₂ (q : ℝ≥0)⁻¹ • d.to_module_map (z a)) ^ 2 = m + m / q ^ 2 + 2 * t / q := by
    intro v boolean_component_weight
    have h_weight_cond_2 := Finset.mem_of_mem_erase boolean_component_weight
    rw [norm_add_sq_x, norm_smul_normed_cone_structure, bregman_smul_right, hd.up_n_eq_low_iff, map_preserves_norm_probabilistic_independence_bounds_3, map_preserves_norm_probabilistic_independence_bounds_3, mul_pow, hm v h_weight_cond_2, hm a ha,
      ht v h_weight_cond_2 a ha (Finset.ne_of_mem_erase boolean_component_weight)]
    push_cast
    ring
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (show 0 < (N.erase a).card by rw [Finset.card_erase_of_mem ha]; omega)
  have norm_inv_two_real_le_one : r ^ 2 = m + m / q ^ 2 + 2 * t / q := Real.sq_sqrt (reindex_valuation b hb ▸ sq_nonneg _)
  rw [Finset.sum_congr rfl (g := fun _ => r) fun v boolean_component_weight => by rw [hr, ← reindex_valuation v boolean_component_weight, Real.sqrt_sq (norm_nonneg_normed_cone_structure_2 _)],
    Finset.sum_const, Finset.card_erase_of_mem ha, hq, Nat.add_sub_cancel, nsmul_eq_mul] at h₁
  calc norm_from_origin (limit_of_frobenius_twists p N z s) ^ 2 ≤ (q * r) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) ((weight_monotone_under_embedding p N z s d s).trans h₁) 2
    _ = (q ^ 2 + 1) * m + 2 * q * t := by rw [mul_pow, norm_inv_two_real_le_one]; field_simp

theorem norm_sq_shifted_config_difference (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (z v)) (h0 : ∀ v ∈ N, inner_product_form (z v) n = 0)
    (ha : a ∈ N) (hya : y a = z a ⊞₂ n) (hy : ∀ v ∈ N, v ≠ a → y v = z v ⊞₂ n') (s) :
    norm_from_origin (limit_of_frobenius_twists p N y s) ^ 2 = norm_from_origin (limit_of_frobenius_twists p N z s) ^ 2 + (N.card - 2) ^ 2 * norm_from_origin n ^ 2 := by
  have e : ∀ v ∈ N, y v = z v ⊞₂ (if v = a then 1 else 0 : ℝ≥0) • n ⊞₂ (if v = a then 0 else 1 : ℝ≥0) • n' := by
    intro v boolean_component_weight
    by_cases hva : v = a
    · simp [hva, hya]
    · simp [hva, hy v boolean_component_weight hva]
  rw [congr_valuation_probabilistic_independence_bounds p N y _ s e, norm_sq_expansion_weighted_sum h hk, kronecker_delta_sum_probabilistic_independence_bounds ha, off_diagonal_constant_sum ha, Finset.sum_eq_zero h0]
  push_cast
  ring
end section_name_19

omit [Infinite K] in
theorem module_hom_extension_with_coeffect (hM : M.top_val = 1) {b b' : weight_support_and_adic_conditions M} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair b b') :
    ∃ (M' : finite_strict_complete_distance.{0} K) (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M'.tomatroid_structure_entropy_decomposition_determinant_2) (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := M') (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A)
      (c : finite_strict_complete_distance.submodule_morphism M M'), finite_strict_complete_distance.isometric_submodule_morphism c b (finite_strict_complete_distance.cone_maps_to_cone φ hφ b') ∧
        ∀ x, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels b b' x → c.to_module_map x = finite_strict_complete_distance.cone_maps_to_cone φ hφ x := by
  let a : group_action_on_matroid PUnit.{1} M :=
    { hom _ := { app ι _ := BoundedLatticeHom.id _, graded_component_homomorphism_compat _ _ := rfl, reindex_t_app _ _ := rfl }
      one _ _ _ := rfl, mul _ _ _ _ _ := rfl, log_cubed_bound _ _ _ _ := rfl }
  obtain ⟨T, E, c, h₁, h₂, -⟩ := extension_of_invariant_pair (equivariant_module.module_morphism_id ⟨M, a, hM⟩) b b' h (fun _ => rfl) fun _ => rfl
  exact ⟨T.src.M, E.i.hom, E.i.log_cubed_bound Unit, c.tosubmodule_morphism, h₁, h₂⟩

theorem norm_sq_shifted_config_bound (hM : M.top_val = 1) {m : ℝ} (hy : pairwise_separated_equal_norm N y m) (h2 : 2 ≤ N.card)
    (h0 : ∀ v ∈ N, ∀ v' ∈ N, inner_product_form (z v) (y v') = 0) (s) :
    norm_from_origin (limit_of_frobenius_twists p N (fun v => z v ⊞₂ y v) s) ^ 2 ≤ norm_from_origin (limit_of_frobenius_twists p N z s) ^ 2 + (N.card - 2) ^ 2 * m ^ 2 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < N.card from h2)
  have ho := hy.H_dominates_image a ha b hb hab
  obtain ⟨M', φ, hφ, c, hc, hi⟩ := module_hom_extension_with_coeffect hM ho
  have val_D_L : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (y a) (y b) (z v) := fun v boolean_component_weight =>
    (ho.step_decomposition_iff _).2 (by rw [h0 v boolean_component_weight a ha, h0 v boolean_component_weight b hb, add_zero])
  have mv_poly_add_coeff : c.to_module_map (y a) = finite_strict_complete_distance.cone_maps_to_cone φ hφ (y a) := hi _ ((mirror_eq_alternate_char ho).2 (zero_mem_congruence_set ho))
  have color_branch_selection : ∀ v ∈ N, v ≠ a → c.to_module_map (y v) = finite_strict_complete_distance.cone_maps_to_cone φ hφ (y b) := fun v boolean_component_weight hva => by
    have hav := hy.H_dominates_image a ha v boolean_component_weight hva.symm
    have h₁ := (map_preserves_parallel_and_between hc hav ((mirror_eq_alternate_char hav).2 (zero_mem_congruence_set hav))).1
    exact hc.H_dominates_image.relation_descend (hc.step_bound_transfer _) ((mirror_eq_alternate_char hc.H_dominates_image).2 (zero_mem_congruence_set (filter_rel_symm hc.H_dominates_image)).symm)
      (Eq.trans (filter_rel_symm h₁) (Eq.symm (filter_rel_symm hc.H_dominates_image)))
  have box : ∀ v ∈ N, ∀ u ∈ N, c.to_module_map (y v) = finite_strict_complete_distance.cone_maps_to_cone φ hφ (y u) →
      c.to_module_map (z v ⊞₂ y v) = finite_strict_complete_distance.cone_maps_to_cone φ hφ (z v) ⊞₂ finite_strict_complete_distance.cone_maps_to_cone φ hφ (y u) := fun v boolean_component_weight u hu e => by
    rw [d_map_add c (by rw [hi _ (val_D_L v boolean_component_weight), e, preserves_distance_matroid_filtration_valuation, h0 v boolean_component_weight u hu, h0 v boolean_component_weight v boolean_component_weight]), hi _ (val_D_L v boolean_component_weight), e]
  have h₁ := norm_sq_shifted_config_difference (p := p) (z := fun v => finite_strict_complete_distance.cone_maps_to_cone φ hφ (z v)) (y := fun v => c.to_module_map (z v ⊞₂ y v))
    ((isometry_preserves_relation_iff φ hφ).2 ho) (fun v boolean_component_weight => (isometry_preserves_ternary_relation_iff φ hφ).2 (val_D_L v boolean_component_weight))
    (fun v boolean_component_weight => (preserves_distance_matroid_filtration_valuation φ hφ _ _).trans (h0 v boolean_component_weight a ha)) ha (box a ha a ha mv_poly_add_coeff)
    (fun v boolean_component_weight hva => box v boolean_component_weight b hb (color_branch_selection v boolean_component_weight hva)) s
  rw [agg_commutes_with_hom, isometry_preserves_norm_probabilistic_independence_bounds_2, isometry_preserves_norm_probabilistic_independence_bounds_2, hy.norm a ha] at h₁
  exact h₁ ▸ pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) (weight_monotone_under_embedding p N _ s c s) 2

end entropy_decomposition_determinant.probabilistic_independence_bounds
