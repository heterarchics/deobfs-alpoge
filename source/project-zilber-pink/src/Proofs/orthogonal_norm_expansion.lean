module
public import Proofs.pairwise_separated_norms
import Proofs.probabilistic_extension_pairing
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

theorem norm_expansion_two_vectors {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {n n' x : X}
    (h : n ⊞₂ n' = 0) (hx : valid_params_probabilistic_independence_bounds n n' x) (a b : ℝ≥0) : p_adic_norm_formula (x ⊞₂ a • n ⊞₂ b • n') ^ 2 =
      p_adic_norm_formula x ^ 2 + 2 * (a - b) * fin_sum_inclusion x n + (a - b) ^ 2 * p_adic_norm_formula n ^ 2 := by
  obtain ⟨h1, h2, -⟩ := antipodal_properties h
  have hn' : valid_params_probabilistic_independence_bounds n n' n' := (zero_mem_congruence_set_proved (by rw [op_commutativity]; exact h)).symm
  have e := valid_params_probabilistic_independence_bounds.additive_pairing (antipodal_smul h a) (hx.relation_smul_left a) (hn'.relation_smul_left a)
  have hxn : fin_sum_inclusion x n' = -fin_sum_inclusion x n := by unfold valid_params_probabilistic_independence_bounds at hx; linarith
  rw [inner_smul_right_normed_cone_structure, hermitian_trace_form_symmetric n' n, h2, hermitian_trace_form_symmetric n' x, hxn] at e
  rw [norm_sq_expansion, norm_sq_expansion, norm_smul_nnreal, norm_smul_nnreal, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, hermitian_trace_form_symmetric _ n', e, h1]
  ring

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {N : Finset (OnePoint K)} {z y : OnePoint K → filtration_structure_filtration_weight_decomposition M} {n n' : filtration_structure_filtration_weight_decomposition M}

omit [Infinite K] in
theorem witness_equivalence_under_condition (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') {x : filtration_structure_filtration_weight_decomposition M} : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' x ↔ valid_params_probabilistic_independence_bounds n n' x :=
  h.witness_equivalence_under_condition
omit [Infinite K] in
theorem symmetry_of_condition (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n' n := h.symm

theorem inner_product_sum_decomposition_probabilistic_independence_bounds_3 (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (z v)) (s) :
    fin_sum_inclusion (limit_of_frobenius_twists p N z s) n = ∑ v ∈ N, fin_sum_inclusion (z v) n := by
  have hp := h.witness_equivalence_under_condition.1 (closeness_preserved_under_frobenius_sum p N z s h hk)
  have h3 : ∑ v ∈ N, fin_sum_inclusion (z v) n + ∑ v ∈ N, fin_sum_inclusion (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun v boolean_component_weight => h.witness_equivalence_under_condition.1 (hk v boolean_component_weight)
  unfold valid_params_probabilistic_independence_bounds at hp; linarith [sum_seminorm_le_seminorm_sum p N z s n, sum_seminorm_le_seminorm_sum p N z s n']

theorem norm_sq_expansion_with_shifts (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (z v))
    (a b : OnePoint K → ℝ≥0) (s) :
    p_adic_norm_formula (limit_of_frobenius_twists p N (fun v => z v ⊞₂ a v • n ⊞₂ b v • n') s) ^ 2 = p_adic_norm_formula (limit_of_frobenius_twists p N z s) ^ 2 +
      2 * ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) * ∑ v ∈ N, fin_sum_inclusion (z v) n +
      ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) ^ 2 * p_adic_norm_formula n ^ 2 := by
  have hk' : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n' n (z v ⊞₂ a v • n) := fun v boolean_component_weight =>
    (h.between_add_closed (hk v boolean_component_weight) (h.mirror_smul_x h.mirror_point_n (a v))).symm
  rw [sum_add_smul_eq p N _ s h.symm hk' b, sum_add_smul_eq p N z s h hk a,
    norm_expansion_two_vectors h (h.witness_equivalence_under_condition.1 (closeness_preserved_under_frobenius_sum p N z s h hk)), inner_product_sum_decomposition_probabilistic_independence_bounds_3 h hk]

section section_name_66
open Classical
variable {a : OnePoint K}
omit [Field K] [Infinite K] in
private theorem kronecker_delta_sum_probabilistic_independence_bounds (ha : a ∈ N) : ∑ v ∈ N, (if v = a then 1 else 0 : ℝ≥0) = 1 := by simp [ha]
omit [Field K] [Infinite K] in
private theorem sum_zero_at_one_index (ha : a ∈ N) (c : ℝ≥0) :
    ((∑ v ∈ N, (if v = a then 0 else c) : ℝ≥0) : ℝ) = (N.card - 1) * c := by
  rw [← Finset.add_sum_erase N _ ha, Finset.sum_congr rfl fun v boolean_component_weight =>
    show (if v = a then 0 else c) = c by simp [Finset.ne_of_mem_erase boolean_component_weight]]
  simp [Finset.card_erase_of_mem ha, NNReal.coe_sub (Nat.one_le_cast.2 (Finset.card_pos.2 ⟨a, ha⟩))]

theorem norm_bound_via_erase (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (z v)) (ha : a ∈ N)
    (hza : z a = n) {c : ℝ≥0} (hc : (N.card - 1 : ℝ) * c = 1) (s) :
    p_adic_norm_formula (limit_of_frobenius_twists p N z s) ≤ ∑ v ∈ N.erase a, p_adic_norm_formula (z v ⊞₂ c • n) := by
  have h0 : n ⊞₂ n' = 0 := h
  have hk' : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n' n (z v ⊞₂ (if v = a then 0 else c) • n) := fun v boolean_component_weight =>
    (h.between_add_closed (hk v boolean_component_weight) (h.mirror_smul_x h.mirror_point_n _)).symm
  have e := sum_add_smul_eq p N _ s h.symm hk' fun v => if v = a then 1 else 0
  have hw : ∑ v ∈ N, (if v = a then 0 else c) = 1 := NNReal.eq (by simpa [sum_zero_at_one_index ha c] using hc)
  rw [sum_add_smul_eq p N z s h hk, kronecker_delta_sum_probabilistic_independence_bounds ha, hw, one_smul, one_smul,
    h.between_add_n_identity (closeness_preserved_under_frobenius_sum p N z s h hk)] at e
  rw [← e]; refine (norm_sum_le_sum_norm_probabilistic_independence_bounds p N _ s).trans (le_of_eq ?_); rw [← Finset.add_sum_erase N _ ha]
  simp only [↓reduceIte, hza, zero_smul', op_zero_right, one_smul, h0, norm_zero_normed_cone_structure_3, zero_add]
  exact Finset.sum_congr rfl fun v boolean_component_weight => by simp [Finset.ne_of_mem_erase boolean_component_weight, op_zero_right]

theorem norm_sq_bound_equal_inner_products_probabilistic_independence_bounds_3 {q : ℕ} (hq : N.card = q + 1) (h0 : 0 < q) {m t : ℝ}
    (hm : ∀ v ∈ N, p_adic_norm_formula (z v) ^ 2 = m) (ht : ∀ v ∈ N, ∀ v' ∈ N, v ≠ v' → fin_sum_inclusion (z v) (z v') = t) (s) :
    p_adic_norm_formula (limit_of_frobenius_twists p N z s) ^ 2 ≤ (q ^ 2 + 1) * m + 2 * q * t := by
  obtain ⟨a, ha⟩ : N.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨b, hb⟩ : (N.erase a).Nonempty :=
    Finset.card_pos.1 (by rw [Finset.card_erase_of_mem ha]; omega)
  obtain ⟨M', d, V', g⟩ := finite_strict_complete_distance.approximation_embedding_existence M (z a)
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast h0
  set c : ℝ≥0 := (q : ℝ≥0)⁻¹
  have cq_ne_zero : (q : ℝ) * c = 1 := by simp [c, zero_character_bounded_denominator.ne']
  set X := m + c ^ 2 * m + 2 * c * t
  have hsq : ∀ v ∈ N.erase a, p_adic_norm_formula (d.to_module_map (z v) ⊞₂ c • d.to_module_map (z a)) ^ 2 = X := fun v boolean_component_weight => by
    obtain ⟨hva, boolean_component_weight⟩ := Finset.mem_erase.1 boolean_component_weight
    rw [norm_sq_expansion, norm_smul_nnreal, inner_smul_right_normed_cone_structure, d.determinant_preserves_norm, d.determinant_preserves_norm, g.invariant_2, mul_pow, hm a ha,
      hm v boolean_component_weight, ht v boolean_component_weight a ha hva]; ring
  have hX : 0 ≤ X := hsq b hb ▸ sq_nonneg _
  have hle := (valuation_monotone_under_morphism p N z s d s).trans (norm_bound_via_erase (z := fun v => d.to_module_map (z v)) g.weight_inverse_exists
    (fun v _ => g.transitive_via _) ha rfl (c := c) (by rw [hq]; push_cast; simpa using cq_ne_zero) s)
  rw [Finset.sum_congr rfl fun v boolean_component_weight =>
    show p_adic_norm_formula _ = √X by rw [← hsq v boolean_component_weight, Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)], Finset.sum_const,
    Finset.card_erase_of_mem ha, hq, nsmul_eq_mul, Nat.add_sub_cancel] at hle
  calc p_adic_norm_formula (limit_of_frobenius_twists p N z s) ^ 2 ≤ (q * √X) ^ 2 := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) hle 2
    _ = (q ^ 2 + 1) * m + 2 * q * t := by
      rw [mul_pow, Real.sq_sqrt hX]
      linear_combination (m * (q * c + 1) + 2 * q * t) * cq_ne_zero

theorem norm_sq_shift_one_orthogonal (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (z v))
    (h0 : ∀ v ∈ N, fin_sum_inclusion (z v) n = 0) (ha : a ∈ N) (hya : y a = z a ⊞₂ n)
    (hy : ∀ v ∈ N, v ≠ a → y v = z v ⊞₂ n') (s) :
    p_adic_norm_formula (limit_of_frobenius_twists p N y s) ^ 2 = p_adic_norm_formula (limit_of_frobenius_twists p N z s) ^ 2 + (N.card - 2) ^ 2 * p_adic_norm_formula n ^ 2 := by
  have e := norm_sq_expansion_with_shifts (p := p) h hk (fun v => if v = a then 1 else 0)
    (fun v => if v = a then 0 else 1) s
  rw [kronecker_delta_sum_probabilistic_independence_bounds ha, sum_zero_at_one_index ha, Finset.sum_eq_zero h0] at e
  rw [sum_congr_probabilistic_independence_bounds p N y _ s fun v boolean_component_weight => ?_, e]
  · push_cast; ring
  by_cases hva : v = a
  · subst hva; simp [hya, op_zero_right]
  · simp [hy v boolean_component_weight hva, hva, op_zero_right]

end section_name_66
omit [Infinite K] in
theorem rank_one_module_homomorphism_extension (hM : M.lift_sum_formula = 1) {b b' : filtration_structure_filtration_weight_decomposition M} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair b b') :
    ∃ (M' : finite_strict_complete_distance.{0} K) (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4)
      (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := M') (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A)
      (c : finite_strict_complete_distance.chain_transfer_class M M'), finite_strict_complete_distance.asymptotic_cone_structure c b (finite_strict_complete_distance.lift_filter_from_submodule φ hφ b') ∧
        ∀ x, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate b b' x → c.to_module_map x = finite_strict_complete_distance.lift_filter_from_submodule φ hφ x := by
  let a : group_action_on_matroid Unit M :=
    { hom := fun _ => matroid_structure_entropy_decomposition_determinant_4.Hom.identity_is_polynomial_growth _
      one := fun _ _ _ => rfl
      mul := fun _ _ _ _ _ => rfl
      theta_log_map := fun _ _ _ _ => rfl }
  obtain ⟨T, E, c, hg, hk, -⟩ := extension_of_fixed_pair (⟨M, a, hM⟩ : equivariant_module K Unit).iterate_next b b' h
    (fun _ => group_action_on_matroid.group_action_identity_group_action_on_filtration _) fun _ => group_action_on_matroid.group_action_identity_group_action_on_filtration _
  exact ⟨_, E.i.hom, E.i.theta_log_map Unit, c.tochain_transfer_class, hg, hk⟩

theorem norm_sq_bound_orthogonal_perturbation (hM : M.lift_sum_formula = 1) {m : ℝ} (hy : pairwise_separated_equal_norm N y m) (h2 : 2 ≤ N.card)
    (h0 : ∀ v ∈ N, ∀ v' ∈ N, fin_sum_inclusion (z v) (y v') = 0) (s) :
    p_adic_norm_formula (limit_of_frobenius_twists p N (fun v => z v ⊞₂ y v) s) ^ 2 ≤
      p_adic_norm_formula (limit_of_frobenius_twists p N z s) ^ 2 + (N.card - 2) ^ 2 * m ^ 2 := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < N.card by omega)
  obtain ⟨M', φ, hφ, c, hg, hc⟩ := rank_one_module_homomorphism_extension hM (hy.weight_inverse_exists a ha b hb hab)
  have embed_extended_into_augmented : ∀ x, fin_sum_inclusion (c.to_module_map x) (c.to_module_map (y a)) + fin_sum_inclusion (c.to_module_map x) (finite_strict_complete_distance.lift_filter_from_submodule φ hφ (y b)) = 0 := fun x =>
    hg.weight_inverse_exists.witness_equivalence_under_condition.1 (hg.transitive_via x)
  have norm_nonneg_z : ∀ v ∈ N, fin_sum_inclusion (c.to_module_map (z v)) (c.to_module_map (y a)) = 0 := fun v boolean_component_weight => by
    rw [hg.invariant_2, h0 v boolean_component_weight a ha]
  have hyv : ∀ v ∈ N, v ≠ a → c.to_module_map (y v) = finite_strict_complete_distance.lift_filter_from_submodule φ hφ (y b) := fun v boolean_component_weight hva => by
    have e1 := hg.invariant_2 (y v)
    rw [hermitian_trace_form_symmetric (y v), (antipodal_properties (hy.weight_inverse_exists a ha v boolean_component_weight (Ne.symm hva))).2.1, hy.norm a ha] at e1
    have e2 := embed_extended_into_augmented (y v)
    have g_inverse_lipschitz : p_adic_norm_formula (finite_strict_complete_distance.lift_filter_from_submodule φ hφ (y b)) = m := by rw [(antipodal_properties hg.weight_inverse_exists).1, c.determinant_preserves_norm, hy.norm a ha]
    refine dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm ?_ (sq_nonneg _)))
    rw [dist_sq_expansion_normed_cone_structure, c.determinant_preserves_norm, hy.norm v boolean_component_weight, g_inverse_lipschitz]; linarith
  have e := norm_sq_shift_one_orthogonal (p := p) (z := fun v => c.to_module_map (z v))
    (y := fun v => c.to_module_map (z v ⊞₂ y v)) hg.weight_inverse_exists (fun v _ => hg.transitive_via _) norm_nonneg_z ha
    (c.equivariant_map_additive (hg.invariant_2 (z a))) (fun v boolean_component_weight hva => by
      rw [c.equivariant_map_additive, hyv v boolean_component_weight hva]; rw [hyv v boolean_component_weight hva, h0 v boolean_component_weight v boolean_component_weight]
      linarith [embed_extended_into_augmented (z v), norm_nonneg_z v boolean_component_weight]) s
  rw [sum_congr_probabilistic_independence_bounds p N _ (fun v => finite_strict_complete_distance.lift_filter_from_submodule φ hφ (z v)) s fun v boolean_component_weight => hc _
      ((hy.weight_inverse_exists a ha b hb hab).witness_equivalence_under_condition.2 (by simp [valid_params_probabilistic_independence_bounds, h0 v boolean_component_weight a ha, h0 v boolean_component_weight b hb])),
    commorphism_preserves_weighted_sum, isometry_preserves_norm_probabilistic_independence_bounds_4, c.determinant_preserves_norm, hy.norm a ha] at e
  exact (pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) (valuation_monotone_under_morphism p N _ s c s) 2).trans e.le

end entropy_decomposition_determinant.probabilistic_independence_bounds
