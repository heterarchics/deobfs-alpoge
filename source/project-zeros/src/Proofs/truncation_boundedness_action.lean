module
public import Proofs.rat_integral_functional
public import Proofs.eventual_field_ext_property
public import Proofs.uniform_approximation_bound
public import Proofs.field_ext_coprime_decomposition
public import Proofs.valuation_support_scaling
public import Proofs.approximate_point_nearby
import Proofs.ball_truncation_lattice
import Proofs.normed_cone_structure
import Proofs.sup_convolution_approximation

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.diophantine_approximation_main_lemma
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space

namespace truncation_action_and_support_properties
open entropy_decomposition_determinant.probabilistic_independence_bounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sub_unit_trivial (h : Ext L) : top_val (h.W.M.Sub Unit) = 1 := by
  rw [finite_strict_complete_distance.val_eq_M_val]; exact h.W.mass

theorem diophantine_approx_preserved_under_action (h : Ext L) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {y : h.W.M.F} {δ R : ℝ} (hy : step_function_is_staircase y δ R) :
    step_function_is_staircase (h.W.cyclic_permutation g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, h1 a]
  · rw [admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, h2, map_top]
  · rw [admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, h3 a ha, map_bot]

theorem action_commutes_with_truncation (h : Ext L) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (A : ℝ≥0) (y : h.W.M.F) :
    h.W.cyclic_permutation g (y.is_rat_trunc A) = (h.W.cyclic_permutation g y).is_rat_trunc A := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action]
  split_ifs
  · exact map_top _
  · rfl
  · exact map_bot _

theorem truncation_preserves_support {h : Ext L} {K : Finset pair_index_type_entropy_decomposition_determinant} {y : h.W.M.F} (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 K y) (A : ℝ≥0) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 K (y.is_rat_trunc A) := by
  intro g I' hg hd
  have e := hy g I' hg hd
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def] at e ⊢
  rw [action_commutes_with_truncation, e]

theorem support_of_sum {h : Ext L} {K K' : Finset pair_index_type_entropy_decomposition_determinant} {x x' : h.W.M.F} (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 K x)
    (hx' : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 K' x') : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (K ∪ K') (x ⊞₂ x') := by
  intro g I' hg hd
  have e := hx g I' hg (hd.mono_left Finset.subset_union_left)
  have e' := hx' g I' hg (hd.mono_left Finset.subset_union_right)
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def] at e e' ⊢
  rw [admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action, e, e']

theorem ceil_inequality_equiv {δ : ℝ} (hδ : 0 < δ) (m : ℤ) (a : ℝ) : a ≤ δ * m ↔ δ * ⌈a / δ⌉ ≤ δ * m := by
  rw [mul_le_mul_iff_of_pos_left hδ, Int.cast_le, Int.ceil_le, div_le_iff₀ hδ, mul_comm]

theorem truncation_preserves_boundedness {L' : Type} [valued_complete_lattice L'] {w : step_function_structure_entropy_decomposition_determinant L'} {δ R R' : ℝ} (hδ : 0 < δ) (hw : step_function_is_staircase w δ R') (n : ℤ) (A : ℝ≥0)
    (hA : (A : ℝ) = δ * n) (h_coeff_bounded_2 : (A : ℝ) ≤ R) : step_function_is_staircase (w.is_rat_trunc A) δ R := by
  obtain ⟨h1, -, -⟩ := hw
  have e1 : ∀ a, a ≤ -(A : ℝ) ↔ δ * ⌈a / δ⌉ ≤ -(A : ℝ) := fun a => by
    have e := ceil_inequality_equiv hδ (-n) a
    rw [hA]
    push_cast at e
    simpa only [mul_neg] using e
  have e2 : ∀ a, a ≤ (A : ℝ) ↔ δ * ⌈a / δ⌉ ≤ (A : ℝ) := fun a => by
    rw [hA]
    exact ceil_inequality_equiv hδ n a
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
    by_cases imaginary_part_inequality : a ≤ -(A : ℝ)
    · rw [if_pos imaginary_part_inequality, if_pos ((e1 a).1 imaginary_part_inequality)]
    · rw [if_neg imaginary_part_inequality, if_neg (mt (e1 a).2 imaginary_part_inequality)]
      by_cases main_implication_one_holds_number_theoretic_transfer : a ≤ (A : ℝ)
      · rw [if_pos main_implication_one_holds_number_theoretic_transfer, if_pos ((e2 a).1 main_implication_one_holds_number_theoretic_transfer)]
        exact h1 a
      · rw [if_neg main_implication_one_holds_number_theoretic_transfer, if_neg (mt (e2 a).2 main_implication_one_holds_number_theoretic_transfer)]
  · rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, if_pos (by linarith)]
  · have h_poly_coeff_nonneg : (0 : ℝ) ≤ A := A.2
    rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, if_neg (by linarith), if_neg (by linarith)]

theorem truncation_at_max_is_identity {L' : Type} [valued_complete_lattice L'] {y : step_function_structure_entropy_decomposition_determinant L'} {δ R : ℝ} (hδ : 0 < δ) (hy : step_function_is_staircase y δ R) (A : ℝ≥0)
    (hA : (A : ℝ) = δ * ⌊R / δ⌋) : y.is_rat_trunc A = y := by
  obtain ⟨h1, h2, h3⟩ := hy
  apply step_function_threshold_probabilistic_independence_bounds.norm_bound_idempotent
  refine ⟨?_, fun a ha => ?_⟩
  · have e : -(A : ℝ) = δ * ⌈-R / δ⌉ := by
      rw [hA, neg_div, Int.ceil_neg]
      push_cast
      ring
    rw [e, ← h1, h2]
  · have h4 : (⌊R / δ⌋ : ℝ) < a / δ := by
      rw [lt_div_iff₀ hδ, mul_comm, ← hA]
      exact ha
    have h5 : ⌊R / δ⌋ < ⌈a / δ⌉ := by exact_mod_cast h4.trans_le (Int.le_ceil _)
    have h_m_bound_3 : ⌊R / δ⌋ + 1 ≤ ⌈a / δ⌉ := Int.add_one_le_iff.mpr h5
    have z_sub_x_ne_zero : (⌊R / δ⌋ : ℝ) + 1 ≤ ⌈a / δ⌉ := by exact_mod_cast h_m_bound_3
    have h7 : R / δ < (⌊R / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have h_sub_ne_zero := (div_lt_iff₀ hδ).1 (h7.trans_le z_sub_x_ne_zero)
    rw [h1 a]
    exact h3 _ (by linarith [mul_comm (⌈a / δ⌉ : ℝ) δ])

theorem ceiling_log_bound_for_T_pow_10 (h : masking_structure L) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ (type_e v₀ : h.W.M.F) (R δ : ℝ) (J' K₀ I' : Finset pair_index_type_entropy_decomposition_determinant), h.finite_step_range_condition type_e → step_function_is_staircase type_e δ (R + 1) →
    probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J' type_e → h.finite_step_range_condition v₀ → step_function_is_staircase v₀ δ R → probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 K₀ v₀ → Disjoint K₀ (J' ∪ I') →
    0 < δ → δ ≤ 1 → 1 ≤ R → ∀ j : ℕ, ∃ (v : h.W.M.F) (K : Finset pair_index_type_entropy_decomposition_determinant), h.finite_step_range_condition v ∧ step_function_is_staircase v (δ / 2 ^ j) R ∧
      probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 K v ∧ Disjoint K (J' ∪ I') ∧ probabilistic_independence_bounds.proj_onto_set v = probabilistic_independence_bounds.proj_onto_set v₀ ∧
      norm_from_origin v ^ 2 - norm_from_origin (probabilistic_independence_bounds.proj_onto_set v₀) ^ 2 = (norm_from_origin v₀ ^ 2 - norm_from_origin (probabilistic_independence_bounds.proj_onto_set v₀) ^ 2) / 2 ^ j ∧
      h.rat_integral_def (type_e ⊞₂ v) ≤ h.rat_integral_def (type_e ⊞₂ v₀) +
        j * (c * (2 * R + 1) * Real.log (2 * (2 * R + 1) * 2 ^ j / δ)) := by
  obtain ⟨C₁, hC₁⟩ := bounded_subset_cardinality h
  refine ⟨max C₁ 0, le_max_right _ _, ?_⟩
  intro type_e v₀ R δ J' K₀ I' h_k h_10 h_composite_bound_2 h_intro_9 h_intro_var_11 h_param_9 h_extra_17 hδ hδ1 hR j
  have hc₁ : 0 ≤ max C₁ 0 := le_max_right _ _
  induction j with
  | zero => exact ⟨v₀, K₀, h_intro_9, by simpa using h_intro_var_11, h_param_9, h_extra_17, rfl, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨v, K, h_boolean_weight, norm_bound_5, h_minimal_norm, h_denominator_one, cons_le_sum_pairs, v_none_eq_x, h_bounded_growth⟩ := ih
    have h_m_le_j : δ = ((2 ^ j : ℕ) : ℝ) * (δ / 2 ^ j) := by
      push_cast
      field_simp
    obtain ⟨v', K', hF', hM', hL', hD', k_nonneg, hn', h_apply_3⟩ :=
      hC₁ type_e v (R + 1) R δ (δ / 2 ^ j) (2 ^ j) J' K I' h_k h_10 h_composite_bound_2 h_boolean_weight norm_bound_5 h_minimal_norm h_denominator_one
        Nat.one_le_two_pow h_m_le_j (by positivity) hδ1 (by linarith) hR
    refine ⟨v', K', hF', by rw [pow_succ, ← div_div]; exact hM', hL', hD', k_nonneg.trans cons_le_sum_pairs, ?_, ?_⟩
    · have e : norm_from_origin v ^ 2 = norm_from_origin (probabilistic_independence_bounds.proj_onto_set v₀) ^ 2 +
          (norm_from_origin v₀ ^ 2 - norm_from_origin (probabilistic_independence_bounds.proj_onto_set v₀) ^ 2) / 2 ^ j := by linarith
      rw [hn', cons_le_sum_pairs, e, pow_succ]
      ring
    · have pair_fst_arg : 2 * (R + 1 + R) / (δ / 2 ^ j) = 2 * (2 * R + 1) * 2 ^ j / δ := by
        rw [div_div_eq_mul_div]
        ring
      rw [pair_fst_arg] at h_apply_3
      have hpos : 0 < 2 * (2 * R + 1) * 2 ^ j / δ := by positivity
      have l_pos : 0 ≤ Real.log (2 * (2 * R + 1) * 2 ^ j / δ) := by
        apply Real.log_nonneg
        rw [le_div_iff₀ hδ]
        have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      have h_support_finite_3 : Real.log (2 * (2 * R + 1) * 2 ^ j / δ) ≤
          Real.log (2 * (2 * R + 1) * 2 ^ (j + 1) / δ) := by
        apply Real.log_le_log hpos
        gcongr
        · norm_num
        · omega
      have hP : 0 ≤ max C₁ 0 * (2 * R + 1) := mul_nonneg hc₁ (by linarith)
      have hC : C₁ * (R + 1 + R) * Real.log (2 * (2 * R + 1) * 2 ^ j / δ) ≤
          max C₁ 0 * (2 * R + 1) * Real.log (2 * (2 * R + 1) * 2 ^ j / δ) := by
        have e : R + 1 + R = 2 * R + 1 := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) l_pos
      have h1 := mul_le_mul_of_nonneg_left h_support_finite_3 hP
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      push_cast
      linarith

theorem dyadic_power_log_bound {R δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (delta_cubed_bound : δ ≤ 1 / 3) : ∃ k : ℕ,
    (R / δ) ^ 2 ≤ 2 ^ k ∧ 0 ≤ Real.log (2 * (2 * R + 1) * 2 ^ k / δ) ∧
    (k : ℝ) * Real.log (2 * (2 * R + 1) * 2 ^ k / δ) ≤ 20 * Real.log (2 * R / δ) ^ 2 := by
  have h_rpow_pos : 6 ≤ 2 * R / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  have h_one_le_l_3 : 1 ≤ Real.log (2 * R / δ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * R / δ) := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  generalize hℓ : Real.log (2 * R / δ) = ℓ at h_one_le_l_3
  have linear_le_tower := Real.log_two_gt_d9
  have h_log_two_2 := Real.log_two_lt_d9
  refine ⟨⌈2 * ℓ / Real.log 2⌉₊, ?_⟩
  generalize hk : ⌈2 * ℓ / Real.log 2⌉₊ = k
  have from_membership : 2 * ℓ ≤ k * Real.log 2 := by
    have := Nat.le_ceil (2 * ℓ / Real.log 2)
    rw [hk, div_le_iff₀ (by linarith)] at this
    exact this
  have transfer_prop_a : (k : ℝ) ≤ 4 * ℓ := by
    have e := Nat.ceil_lt_add_one (show 0 ≤ 2 * ℓ / Real.log 2 by positivity)
    rw [hk] at e
    have e2 : 2 * ℓ / Real.log 2 ≤ 3 * ℓ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have r_over_delta_pos : 0 < R / δ := by positivity
  have two_pow_k_bound : (R / δ) ^ 2 ≤ 2 ^ k := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have : Real.log (R / δ) ≤ ℓ := by
      rw [← hℓ]
      exact Real.log_le_log r_over_delta_pos (by rw [mul_div_assoc]; linarith)
    push_cast
    linarith
  have hpos : 0 < 2 * (2 * R + 1) * 2 ^ k / δ := by positivity
  have h_log_nonneg_23 : 0 ≤ Real.log (2 * (2 * R + 1) * 2 ^ k / δ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hδ]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have cardinality_bound_9 : Real.log (2 * (2 * R + 1) * 2 ^ k / δ) ≤ 5 * ℓ := by
    have e : 2 * (2 * R + 1) * 2 ^ k / δ ≤ 3 * 2 ^ k * (2 * R / δ) := by
      rw [div_le_iff₀ hδ]
      have eval_rename_sum_inr_eq_aeval_map : 3 * 2 ^ k * (2 * R / δ) * δ = 6 * R * 2 ^ k := by
        rw [mul_assoc, div_mul_cancel₀ _ hδ.ne']
        ring
      rw [eval_rename_sum_inr_eq_aeval_map]
      have : (0 : ℝ) < 2 ^ k := by positivity
      nlinarith
    have e2 := Real.log_le_log hpos e
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, hℓ] at e2
    have h3 : Real.log 3 ≤ ℓ := by
      rw [← hℓ]
      exact Real.log_le_log (by norm_num) (by linarith)
    have exists_compatible_beta : (k : ℝ) * Real.log 2 ≤ 3 * ℓ := by nlinarith
    linarith
  refine ⟨two_pow_k_bound, h_log_nonneg_23, ?_⟩
  have := mul_le_mul transfer_prop_a cardinality_bound_9 h_log_nonneg_23 (by linarith)
  linarith

theorem scaled_n_bound {s p δ n₀ n R : ℝ} {k : ℕ} (hs : 0 < s) (hp : 0 ≤ p) (hps : p * s ≤ 1) (hδ : 0 < δ)
    (h_comp_witness : δ * s ≤ 1) (hn₀ : 0 ≤ n₀) (abs_n0_bound : n₀ ≤ R) (hn : 0 ≤ n) (hR : R ^ 2 ≤ 2 ^ k * δ ^ 2)
    (he : n ^ 2 - p ^ 2 = (n₀ ^ 2 - p ^ 2) / 2 ^ k) : s * n ≤ 3 / 2 := by
  have hX : (n₀ ^ 2 - p ^ 2) / 2 ^ k ≤ δ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h_s_sq_p_sq_le_one : s ^ 2 * p ^ 2 ≤ 1 := by
    calc s ^ 2 * p ^ 2 = (p * s) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ (mul_nonneg hp hs.le) hps
  have s_delta_sq_bound : s ^ 2 * δ ^ 2 ≤ 1 := by
    calc s ^ 2 * δ ^ 2 = (δ * s) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ (mul_nonneg hδ.le hs.le) h_comp_witness
  have e : n ^ 2 ≤ p ^ 2 + δ ^ 2 := by linarith
  have e2 := mul_le_mul_of_nonneg_left e (sq_nonneg s)
  by_contra hc
  push_neg at hc
  have := mul_lt_mul'' hc hc (by norm_num) (by norm_num)
  nlinarith

end truncation_action_and_support_properties

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

set_option maxHeartbeats 800000 in
theorem main_lower_bound_diophantine_approximation_main_lemma : ∃ C : ℝ, ∀ (type_e : h.W.M.F) (R s δ : ℝ) (J' I' : Finset pair_index_type_entropy_decomposition_determinant), h.finite_step_range_condition type_e →
    step_function_is_staircase type_e δ (R + 1) → probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J' type_e → Disjoint J' I' → 1 ≤ R → 3 ≤ s → 0 < δ → δ ≤ 1 / s →
    (∀ u : h.W.M.F, h.finite_step_range_condition u → step_function_is_staircase u δ (R + 1) → (∃ K : Finset pair_index_type_entropy_decomposition_determinant, probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 K u ∧ Disjoint K I') →
      h.rat_integral_def type_e - 1 - s * dist u type_e ≤ h.rat_integral_def u) →
    ∀ x : h.W.M.F, h.finite_step_range_condition x → step_function_is_staircase x δ R → probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I' x → norm_from_origin (probabilistic_independence_bounds.proj_onto_set x) ≤ 1 / s →
      h.rat_integral_def type_e - C - C * R * Real.log (2 * R / δ) ^ 2 ≤ h.rat_integral_def (type_e ⊞₂ x) := by
  obtain ⟨c₁, hc₁, hC₁⟩ := truncation_action_and_support_properties.ceiling_log_bound_for_T_pow_10 h
  refine ⟨5 + 60 * c₁, ?_⟩
  intro type_e R s δ J' I' h_k h_10 h_composite_bound_2 hJI hR hs hδ h_comp_witness exists_orthogonal_nilpotent_element x hxF h_extra_31 hxI hx0
  have hm := truncation_action_and_support_properties.sub_unit_trivial h.toExt
  have hs0 : 0 < s := by linarith
  have h_delta_s_le : δ * s ≤ 1 := (le_div_iff₀ hs0).1 h_comp_witness
  have delta_cubed_bound : δ ≤ 1 / 3 := h_comp_witness.trans (one_div_le_one_div_of_le (by norm_num) hs)
  have hδ1 : δ ≤ 1 := by linarith
  obtain ⟨σ, is_special_element_def, hc, j_squared_eq_neg_one⟩ := probabilistic_independence_bounds.flat_measure_construction (I := ∅) (I₁ := I') (Finset.disjoint_empty_left _) J'
  have hex := hc.H_property 0
  have h_bound_instance : σ 0 • type_e = type_e := h_composite_bound_2 (σ 0) (I' ∪ is_special_element_def 0) (probabilistic_independence_bounds.related_by_perm_on_finset.renaming hex).1
    (Finset.disjoint_union_right.mpr ⟨hJI, (j_squared_eq_neg_one 0).symm⟩)
  have h_map_submodule : h.W.cyclic_permutation (σ 0) type_e = type_e := by rw [← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]; exact h_bound_instance
  have h_intro_9 : h.finite_step_range_condition (h.W.cyclic_permutation (σ 0) x) := h.admissible_under_W_action (σ 0) hxF
  have h_intro_var_11 : step_function_is_staircase (h.W.cyclic_permutation (σ 0) x) δ R := truncation_action_and_support_properties.diophantine_approx_preserved_under_action h.toExt (σ 0) h_extra_31
  have h_param_9 : probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (is_special_element_def 0) (h.W.cyclic_permutation (σ 0) x) := by
    have e := probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.H_property (I := ∅) (by simpa using hxI) hex (Finset.disjoint_empty_left _)
    rw [Finset.empty_union, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def] at e
    exact e
  have h_extra_17 : Disjoint (is_special_element_def 0) (J' ∪ I') :=
    Finset.disjoint_union_right.mpr ⟨j_squared_eq_neg_one 0, by simpa using hc.entropy_dual_neg 0⟩
  have h_mem_ideal : h.rat_integral_def (type_e ⊞₂ h.W.cyclic_permutation (σ 0) x) = h.rat_integral_def (type_e ⊞₂ x) := by
    conv_lhs => rw [← h_map_submodule, ← admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action]
    exact h.functional_invariant_under_W (σ 0) (h.subadditivity_of_evaluation h_k hxF)
  have hp0 : probabilistic_independence_bounds.proj_onto_set (h.W.cyclic_permutation (σ 0) x) = probabilistic_independence_bounds.proj_onto_set x := by
    rw [← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
    exact (probabilistic_independence_bounds.projection_idempotent_invariant (σ 0) x).1
  have norm_le_radius : norm_from_origin (h.W.cyclic_permutation (σ 0) x) ≤ R := (probabilistic_independence_bounds.step_function_threshold_probabilistic_independence_bounds.ball_bounds ⟨h_intro_var_11.2.1, h_intro_var_11.2.2⟩ hm).1
  have hp : norm_from_origin (probabilistic_independence_bounds.proj_onto_set (h.W.cyclic_permutation (σ 0) x)) ≤ 1 / s := by rw [hp0]; exact hx0
  generalize h.W.cyclic_permutation (σ 0) x = v₀ at h_intro_9 h_intro_var_11 h_param_9 h_extra_17 h_mem_ideal norm_le_radius hp
  obtain ⟨k, two_pow_k_bound, h_log_nonneg_23, H_product_rule⟩ := truncation_action_and_support_properties.dyadic_power_log_bound hR hδ delta_cubed_bound
  obtain ⟨measurable_dependent_composition_criterion, kappa_abs_sum, h_norm_ne_zero, h_degree_bound_24, algebra_map_mem_2, h_degree_eq_2, -, main_result_q_submodule_and_formal_series, scaled_k_pow8_eq⟩ :=
    hC₁ type_e v₀ R δ J' (is_special_element_def 0) I' h_k h_10 h_composite_bound_2 h_intro_9 h_intro_var_11 h_param_9 h_extra_17 hδ hδ1 hR k
  have valuation_compat : R ^ 2 ≤ 2 ^ k * δ ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)] at two_pow_k_bound
    exact two_pow_k_bound
  have h_norm_bound_53 : s * norm_from_origin measurable_dependent_composition_criterion ≤ 3 / 2 :=
    truncation_action_and_support_properties.scaled_n_bound hs0 (norm_nonneg_normed_cone_structure_3 _) ((le_div_iff₀ hs0).1 hp) hδ h_delta_s_le (norm_nonneg_normed_cone_structure_3 _) norm_le_radius
      (norm_nonneg_normed_cone_structure_3 _) valuation_compat main_result_q_submodule_and_formal_series
  obtain ⟨w, h_aeval_eq_map, h_bound_result_5, h_witness_14, hwH, h_wd_eq⟩ :=
    approximate_point_existence_2.approximate_point_existence h.toExt (R' := R + 1 + R + 2 * δ) hδ (h.subadditivity_of_evaluation h_k h_norm_ne_zero)
      (probabilistic_independence_bounds.step_function_threshold_probabilistic_independence_bounds.box ⟨h_10.2.1, h_10.2.2⟩ ⟨h_degree_bound_24.2.1, h_degree_bound_24.2.2⟩) le_rfl (truncation_action_and_support_properties.support_of_sum h_composite_bound_2 algebra_map_mem_2)
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ (⌊(R + 1) / δ⌋ : ℤ) := by
    exact_mod_cast Int.floor_nonneg.mpr (by positivity)
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, (A : ℝ) = δ * (⌊(R + 1) / δ⌋ : ℤ) :=
    ⟨⟨δ * (⌊(R + 1) / δ⌋ : ℤ), mul_nonneg hδ.le quadratic_form_real_part_nonnegativity⟩, rfl⟩
  have h_coeff_bounded_2 : (A : ℝ) ≤ R + 1 := by
    rw [hA]
    have := Int.floor_le ((R + 1) / δ)
    calc δ * (⌊(R + 1) / δ⌋ : ℝ) ≤ δ * ((R + 1) / δ) := mul_le_mul_of_nonneg_left this hδ.le
      _ = R + 1 := by field_simp
  have h_coeff_mul_inv : Disjoint (J' ∪ kappa_abs_sum) I' :=
    Finset.disjoint_union_left.mpr ⟨hJI, (Finset.disjoint_union_right.mp h_degree_eq_2).2⟩
  have sep_poly_cond := exists_orthogonal_nilpotent_element (w.is_rat_trunc A) (h.field_ext_rat_closed_under_add_nnreal A h_aeval_eq_map) (truncation_action_and_support_properties.truncation_preserves_boundedness hδ h_bound_result_5 _ A hA h_coeff_bounded_2)
    ⟨J' ∪ kappa_abs_sum, truncation_action_and_support_properties.truncation_preserves_support h_witness_14 A, h_coeff_mul_inv⟩
  have huH : h.rat_integral_def (w.is_rat_trunc A) ≤ h.rat_integral_def (type_e ⊞₂ measurable_dependent_composition_criterion) := (h.norm_of_trunc_le h_aeval_eq_map A).trans hwH
  have hud : dist (w.is_rat_trunc A) type_e ≤ 2 * δ + norm_from_origin measurable_dependent_composition_criterion := by
    have e1 : dist (w.is_rat_trunc A) (type_e.is_rat_trunc A) ≤ dist w type_e := by
      have := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz A).dist_le_mul w type_e
      simpa using this
    rw [truncation_action_and_support_properties.truncation_at_max_is_identity hδ h_10 A hA] at e1
    have e2 : dist (type_e ⊞₂ measurable_dependent_composition_criterion) type_e = norm_from_origin measurable_dependent_composition_criterion := by rw [dist_comm]; exact dist_op_right type_e measurable_dependent_composition_criterion
    calc dist (w.is_rat_trunc A) type_e ≤ dist w type_e := e1
      _ ≤ dist w (type_e ⊞₂ measurable_dependent_composition_criterion) + dist (type_e ⊞₂ measurable_dependent_composition_criterion) type_e := dist_triangle _ _ _
      _ ≤ 2 * δ + norm_from_origin measurable_dependent_composition_criterion := add_le_add h_wd_eq e2.le
  generalize dist (w.is_rat_trunc A) type_e = d at hud sep_poly_cond
  generalize h.rat_integral_def (w.is_rat_trunc A) = jet_data_structure_analytic_stratification_jets at sep_poly_cond huH
  generalize norm_from_origin measurable_dependent_composition_criterion = noetherian_implies_factorization_opaque at hud h_norm_bound_53
  generalize Real.log (2 * (2 * R + 1) * 2 ^ k / δ) = channel_compatible at h_log_nonneg_23 H_product_rule scaled_k_pow8_eq
  generalize Real.log (2 * R / δ) = ℓ at H_product_rule ⊢
  have theorem_aux : s * d ≤ 7 / 2 := by
    have := mul_le_mul_of_nonneg_left hud hs0.le
    have e : s * (2 * δ + noetherian_implies_factorization_opaque) = 2 * (δ * s) + s * noetherian_implies_factorization_opaque := by ring
    linarith
  have hP : c₁ * (2 * R + 1) ≤ c₁ * (3 * R) := mul_le_mul_of_nonneg_left (by linarith) hc₁
  have e2 := mul_le_mul_of_nonneg_left H_product_rule (mul_nonneg hc₁ (by linarith : (0 : ℝ) ≤ 2 * R + 1))
  have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_right hP (by positivity : (0 : ℝ) ≤ 20 * ℓ ^ 2)
  have bounded_rational_projection_from_linear_map : (k : ℝ) * (c₁ * (2 * R + 1) * channel_compatible) = c₁ * (2 * R + 1) * ((k : ℝ) * channel_compatible) := by ring
  have radius_bound : 0 ≤ R * ℓ ^ 2 := by positivity
  linarith

end additive_combinatorics_sieve.Field.diophantine_approximation_main_lemma

