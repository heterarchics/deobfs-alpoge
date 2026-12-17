module
public import Proofs.vojta_integral_functional
public import Proofs.eventual_field_threshold
public import Proofs.span_approximation
public import Proofs.field_ext_coprime
import Proofs.entropy_step_convolution_2
import Proofs.convex_cone_partial_sums
import Proofs.renaming_dependent_functions
import Proofs.normed_cone_structure

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal

namespace additive_combinatorics_sieve.Field.trivial_valuation_and_approximation_support
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def trivial_valuation_valuation_lipschitz_support_properties (h : masking_structure L) : h.geometric_data := ⟨∅, fun _ => chain_of_boxes.o, fun p => (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).rank_zero_eq_zero⟩

theorem trivial_valuation_eval_eq_norm (h : masking_structure L) (y : h.W.M.F) : h.corrected_integral_def (trivial_valuation_valuation_lipschitz_support_properties h) y = h.conductor_sum y := by
  simp [masking_structure.corrected_integral_def, trivial_valuation_valuation_lipschitz_support_properties]

theorem diophantine_approx_scale_down {M : Type} [valued_complete_lattice M] {y : step_function_structure_entropy_decomposition_determinant M} {δ R : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n)
    (h : step_function_is_staircase y (n * δ) R) : step_function_is_staircase y δ R := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, h2, h3⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnd : 0 < (n : ℝ) * δ := mul_pos hn' hδ
  have r_le_f_r : a ≤ δ * ⌈a / δ⌉ := by
    have := Int.le_ceil (a / δ)
    rwa [div_le_iff₀ hδ, mul_comm] at this
  have phi_le_psi_of_neg_shift : δ * ⌈a / δ⌉ ≤ (n * δ) * ⌈a / (n * δ)⌉ := by
    have hc : a / (n * δ) ≤ ⌈a / (n * δ)⌉ := Int.le_ceil _
    have hc' : a / δ ≤ ((n * ⌈a / (n * δ)⌉ : ℤ) : ℝ) := by
      push_cast
      rw [div_le_iff₀ hnd] at hc
      rw [div_le_iff₀ hδ]
      nlinarith
    have := Int.ceil_le.2 hc'
    have h' : ((⌈a / δ⌉ : ℤ) : ℝ) ≤ ((n * ⌈a / (n * δ)⌉ : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    nlinarith
  apply le_antisymm
  · rw [h1 a]
    exact y.anti phi_le_psi_of_neg_shift
  · exact y.anti r_le_f_r

theorem diophantine_approx_scaling {M : Type} [valued_complete_lattice M] {y : step_function_structure_entropy_decomposition_determinant M} {δ R : ℝ} (h : step_function_is_staircase y δ R) {t : ℝ≥0} (ht : 0 < t) :
    step_function_is_staircase (t • y) (t * δ) (t * R) := by
  obtain ⟨h1, h2, h3⟩ := h
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have height_of_finite_family_nonneg : t ≠ 0 := ht.ne'
  have htp : (0 : ℝ) < t := by exact_mod_cast ht
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply height_of_finite_family_nonneg, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply height_of_finite_family_nonneg, h1 (a / t), div_div, mul_assoc, mul_div_cancel_left₀ _ ht']
  · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply height_of_finite_family_nonneg, neg_div, mul_div_cancel_left₀ _ ht', h2]
  · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply height_of_finite_family_nonneg]
    apply h3
    rw [gt_iff_lt, lt_div_iff₀ htp, mul_comm]
    exact ha

theorem preserved_under_action (h : Ext L) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {y : h.W.M.F} {δ R : ℝ} (hy : step_function_is_staircase y δ R) :
    step_function_is_staircase (h.W.map_submodule_by_linear g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, ← h1 a]
  · rw [admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, h2]; simp
  · rw [admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, h3 a ha]; simp

theorem support_union_of_addition {h : Ext L} {K K' : Finset pair_index_type_entropy_decomposition_determinant} {x x' : h.W.M.F} (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 K x)
    (hx' : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 K' x') : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (K ∪ K') (x ⊞₂ x') := by
  intro g I' hg hd
  have e := hx.mono Finset.subset_union_left g I' hg hd
  have e' := hx'.mono Finset.subset_union_right g I' hg hd
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def] at e e' ⊢
  rw [admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action, e, e']

theorem support_subset_under_scaling {h : Ext L} {K : Finset pair_index_type_entropy_decomposition_determinant} {x : h.W.M.F} (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 K x) (c : ℝ≥0) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 K (c • x) := by
  intro g I' hg hd
  have e := hx g I' hg hd
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def] at e ⊢
  rw [admissible_structure_entropy_decomposition_determinant.action_commutes_with_smul, e]

theorem half_sum_self_eq_self {h : Ext L} (x : h.W.M.F) : (1 / 2 : ℝ≥0) • (x ⊞₂ x) = x := by
  rw [box_equivariant, op_smul_add]
  norm_num

theorem double_half_eq_self {h : Ext L} (x : h.W.M.F) : (2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • x) = x := by
  rw [smul_smul]
  norm_num

theorem self_addition_eq_double {h : Ext L} (x : h.W.M.F) : x ⊞₂ x = (2 : ℝ≥0) • x := by
  have e := op_smul_add (1 : ℝ≥0) 1 x
  rw [one_smul] at e
  rw [e]
  norm_num

end additive_combinatorics_sieve.Field.trivial_valuation_and_approximation_support

namespace additive_combinatorics_sieve.Field.diophantine_approximation_main_lemma
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem bounded_subset_cardinality : ∃ C : ℝ, ∀ (pure_shimura_bounds_composite_structure v : h.W.M.F) (R₁ R₂ δ δ' : ℝ) (m : ℕ) (J' K I' : Finset pair_index_type_entropy_decomposition_determinant),
    h.finite_step_range_condition pure_shimura_bounds_composite_structure → step_function_is_staircase pure_shimura_bounds_composite_structure δ R₁ → probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J' pure_shimura_bounds_composite_structure → h.finite_step_range_condition v → step_function_is_staircase v δ' R₂ →
    probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 K v → Disjoint K (J' ∪ I') → 1 ≤ m → δ = m * δ' → 0 < δ' → δ ≤ 1 → 1 ≤ R₁ → 1 ≤ R₂ →
    ∃ (v' : h.W.M.F) (K' : Finset pair_index_type_entropy_decomposition_determinant), h.finite_step_range_condition v' ∧ step_function_is_staircase v' (δ' / 2) R₂ ∧ probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 K' v' ∧
      Disjoint K' (J' ∪ I') ∧ probabilistic_independence_bounds.proj_onto_set v' = probabilistic_independence_bounds.proj_onto_set v ∧
      p_adic_norm_formula v' ^ 2 = (p_adic_norm_formula v ^ 2 + p_adic_norm_formula (probabilistic_independence_bounds.proj_onto_set v) ^ 2) / 2 ∧
      h.conductor_sum (pure_shimura_bounds_composite_structure ⊞₂ v') ≤ h.conductor_sum (pure_shimura_bounds_composite_structure ⊞₂ v) + C * (R₁ + R₂) * Real.log (2 * (R₁ + R₂) / δ') := by
  classical
  obtain ⟨inverse_jacobian_column, h_nonvanishing_6⟩ := h.uniform_measure_on_symmetric_interval
  set index_three := max inverse_jacobian_column 0 with h_index_def
  have hB0 : h.triangle_and_distance_bounds index_three := h_nonvanishing_6 index_three (le_max_left _ _)
  refine ⟨index_three / 2, ?_⟩
  intro pure_shimura_bounds_composite_structure v R₁ R₂ δ δ' m J' K I' h_k_2 h_16 h_composite_bound_2 h_boolean_weight norm_bound_3 nat_abs_bound hdisj hm hδ h_delta_prime_bound hδ1 hR₁ hR₂
  obtain ⟨g, K₂, hK₂, hex⟩ := probabilistic_independence_bounds.exists_disjoint_extension K (J' ∪ I')
  have h_aeval_eq_13 := (probabilistic_independence_bounds.related_by_perm_on_finset.renaming hex).1
  set w := g • v with h_w_def_2
  have w_eq_map_submodule : w = h.W.map_submodule_by_linear g v := admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def h.W g v
  have h_aeval_eq_map : h.finite_step_range_condition w := w_eq_map_submodule ▸ h.admissible_under_W_action g h_boolean_weight
  have h_bound_result_3 : step_function_is_staircase w δ' R₂ := w_eq_map_submodule ▸ trivial_valuation_and_approximation_support.preserved_under_action h.toExt g norm_bound_3
  have hwK : probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 K₂ w := by
    have e := probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.H_property (I := ∅) (by simpa using nat_abs_bound) hex (by simp)
    simpa using e
  have h_disjoint_4 : Disjoint K K₂ := (hK₂.mono_right Finset.subset_union_left).symm
  have nonneg_product_2 : Disjoint J' (K ∪ K₂) := by
    refine Finset.disjoint_union_right.2 ⟨?_, ?_⟩
    · exact (hdisj.mono_right Finset.subset_union_left).symm
    · exact (hK₂.mono_right (fun x hx => Finset.mem_union_right _ (Finset.mem_union_left _ hx))).symm
  set v' := (1 / 2 : ℝ≥0) • (v ⊞₂ w) with hv'_def
  have hvw : v ⊞₂ w = (2 : ℝ≥0) • v' := (trivial_valuation_and_approximation_support.double_half_eq_self (v ⊞₂ w)).symm
  have h_component_weight : h.finite_step_range_condition v' := by
    have e := h.smul_trunc_preserves_validity (1 / 2 : ℝ≥0) 0 (h.subadditivity_of_evaluation h_boolean_weight h_aeval_eq_map)
    simp only [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at e
    exact e
  have comap_eq_kronecker : probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (K ∪ K₂) v' := trivial_valuation_and_approximation_support.support_subset_under_scaling (trivial_valuation_and_approximation_support.support_union_of_addition nat_abs_bound hwK) _
  have hp := h.toExt.quotient_map_is_additive_and_homogeneous v w (1 / 2) g
  have h_submodule_pow_le : probabilistic_independence_bounds.proj_onto_set w = probabilistic_independence_bounds.proj_onto_set v := (h.toExt.quotient_map_is_additive_and_homogeneous v v 0 g).2.2.2
  have h_v_eq_power : probabilistic_independence_bounds.proj_onto_set v' = probabilistic_independence_bounds.proj_onto_set v := by
    rw [hv'_def, (h.toExt.quotient_map_is_additive_and_homogeneous (v ⊞₂ w) v (1 / 2) g).2.2.1, (h.toExt.quotient_map_is_additive_and_homogeneous v w 0 g).2.1, h_submodule_pow_le,
      trivial_valuation_and_approximation_support.half_sum_self_eq_self]
  have H_product_rule := h.toExt.field_ext_cross_interaction K K₂ h_disjoint_4 v v w w nat_abs_bound nat_abs_bound hwK hwK
  have norm_sq_bound_5 : p_adic_norm_formula w ^ 2 = p_adic_norm_formula v ^ 2 := by
    rw [← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, w_eq_map_submodule, admissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_3]
  have hip : fin_sum_inclusion v w = p_adic_norm_formula (probabilistic_independence_bounds.proj_onto_set v) ^ 2 := by
    rw [H_product_rule.2.1, h_submodule_pow_le, norm_sq_eq_sq_norm]
  refine ⟨v', K ∪ K₂, h_component_weight, ?_, comap_eq_kronecker, ?_, h_v_eq_power, ?_, ?_⟩
  ·
    have e := trivial_valuation_and_approximation_support.diophantine_approx_scaling (step_function_is_staircase.box h_delta_prime_bound norm_bound_3 h_bound_result_3) (t := (1 / 2 : ℝ≥0)) (by norm_num)
    convert e using 2
    · push_cast; ring
    · push_cast; ring
  · exact Finset.disjoint_union_left.2 ⟨hdisj, hK₂.mono_right Finset.subset_union_right⟩
  ·
    rw [hv'_def, norm_smul_nnreal, mul_pow, norm_sq_expansion, norm_sq_bound_5, hip]
    push_cast
    ring
  ·
    have h_bound_instance : g • pure_shimura_bounds_composite_structure = pure_shimura_bounds_composite_structure := h_composite_bound_2 g (K ∪ K₂) h_aeval_eq_13 nonneg_product_2
    set a := pure_shimura_bounds_composite_structure ⊞₂ v with ha_def
    have haF : h.finite_step_range_condition a := h.subadditivity_of_evaluation h_k_2 h_boolean_weight
    have hga : g • a = pure_shimura_bounds_composite_structure ⊞₂ w := by
      rw [ha_def, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action, ← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, ← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, h_bound_instance]
    have h_finite_range : h.finite_step_range_condition (g • a) := by rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]; exact h.admissible_under_W_action g haF
    have structure_equiv_subst : δ' ≤ δ := by
      rw [hδ]; have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    have h_staircase_4 : step_function_is_staircase pure_shimura_bounds_composite_structure δ' R₁ := trivial_valuation_and_approximation_support.diophantine_approx_scale_down h_delta_prime_bound hm (hδ ▸ h_16)
    have haM : step_function_is_staircase a δ' (R₁ + R₂) := step_function_is_staircase.box h_delta_prime_bound h_staircase_4 norm_bound_3
    have h_step_staircase_2 : step_function_is_staircase (g • a) δ' (R₁ + R₂) := by
      rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]; exact trivial_valuation_and_approximation_support.preserved_under_action h.toExt g haM
    have height_product_bound_height_invariance_and_dependence := hB0 a (g • a) δ' (R₁ + R₂) h_delta_prime_bound (by linarith) haF h_finite_range haM h_step_staircase_2 (trivial_valuation_and_approximation_support.trivial_valuation_valuation_lipschitz_support_properties h) ∅
      (by simp)
    simp only [Finset.sum_empty, add_zero, trivial_valuation_and_approximation_support.trivial_valuation_eval_eq_norm] at height_product_bound_height_invariance_and_dependence
    have h_aux_data_invariant : h.conductor_sum (g • a) = h.conductor_sum a := by rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]; exact h.functional_invariant_under_W g haF
    have hvw' : probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (K ∪ K₂) v := nat_abs_bound.mono Finset.subset_union_left
    have hww' : probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (K ∪ K₂) w := hwK.mono Finset.subset_union_right
    have hasFDeriv_re_of_hasDerivAt : a ⊞₂ g • a = (2 : ℝ≥0) • (pure_shimura_bounds_composite_structure ⊞₂ v') := by
      rw [hga, ha_def, (h.toExt.field_ext_cross_interaction J' (K ∪ K₂) nonneg_product_2 pure_shimura_bounds_composite_structure pure_shimura_bounds_composite_structure v w h_composite_bound_2 h_composite_bound_2 hvw' hww').1, hvw,
        trivial_valuation_and_approximation_support.self_addition_eq_double, ← box_equivariant]
    have h2 : h.conductor_sum (a ⊞₂ g • a) = 2 * h.conductor_sum (pure_shimura_bounds_composite_structure ⊞₂ v') := by
      rw [hasFDeriv_re_of_hasDerivAt]
      have e := h.measure_scales_under_smul (2 : ℝ≥0) 0 (pure_shimura_bounds_composite_structure ⊞₂ v')
      simp only [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at e
      exact_mod_cast e
    rw [h2, h_aux_data_invariant] at height_product_bound_height_invariance_and_dependence
    have e : index_three / 2 * (R₁ + R₂) * Real.log (2 * (R₁ + R₂) / δ') =
        index_three * (R₁ + R₂) * Real.log (2 * (R₁ + R₂) / δ') / 2 := by ring
    rw [e]
    linarith

end additive_combinatorics_sieve.Field.diophantine_approximation_main_lemma
