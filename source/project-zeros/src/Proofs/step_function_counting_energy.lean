module

public import Proofs.truncated_matrix_construction
import Proofs.lattice_valuation_measure
import Proofs.joint_measure_shifts

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space MeasureTheory

theorem summation_by_parts_quad.summation_by_parts_quadratic (V : ℕ → ℝ) (M : ℕ) :
    ∑ j ∈ Finset.range (M + 1), (V j - V (j + 1)) * (j : ℝ) ^ 2 =
      ∑ n ∈ Finset.range M, (2 * (n : ℝ) + 1) * V (n + 1) - (M : ℝ) ^ 2 * V (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    push_cast
    ring

namespace labeled_edge_structure

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

theorem e_equals_k_times_f : F.E.total_rank_sum = k * F.pair_relation_def := by
  simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, F.r_formula_explicit_invariants]

theorem step_function_formula {p : ℚ × ℚ} (hp : F.E.twisted_all_steps_in_complement p) (a : ℝ) :
    ((F.E.support_pair p).translate_step F.E.total_rank_sum).step a =
      (F.E.step_infimum_submodule ((2 * (F.E.total_rank_sum : ℤ) - ⌈a⌉ + 1).toNat)).map (row_vector_from_pair p _) := by
  rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, F.E.tomatrix_step_function_data_structure.step_map_divisor_eval hp]
  have h : F.E.tomatrix_step_function_data_structure.top_index (a - (F.E.total_rank_sum : ℝ)) = (2 * (F.E.total_rank_sum : ℤ) - ⌈a⌉ + 1).toNat := by
    simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.top_index, Int.ceil_sub_natCast]
    congr 1
    ring
  rw [h]

theorem step_constant_on_ceiling_interval {p : ℚ × ℚ} (hp : F.E.twisted_all_steps_in_complement p) {a b : ℝ} (h : ⌈a⌉ = ⌈b⌉) :
    ((F.E.support_pair p).translate_step F.E.total_rank_sum).step a = ((F.E.support_pair p).translate_step F.E.total_rank_sum).step b := by
  rw [F.step_function_formula hp, F.step_function_formula hp, h]

theorem step_nonpositive_gives_top {p : ℚ × ℚ} (hp : F.E.twisted_all_steps_in_complement p) {a : ℝ} (ha : a ≤ 0) :
    val (((F.E.support_pair p).translate_step F.E.total_rank_sum).step a) = val (⊤ : A.M.Sub Unit) := by
  have hc : ⌈a⌉ ≤ 0 := Int.ceil_le.2 (by simpa using ha)
  rw [F.step_function_formula hp, F.E.tomatrix_step_function_data_structure.mapped_module_is_top_large_e hp (by omega)]

theorem step_large_a_gives_zero {p : ℚ × ℚ} (hp : F.E.twisted_all_steps_in_complement p) {a : ℝ} (ha : 2 * (F.E.total_rank_sum : ℝ) < a) :
    val (((F.E.support_pair p).translate_step F.E.total_rank_sum).step a) = 0 := by
  have hc : 2 * (F.E.total_rank_sum : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by push_cast; exact ha)
  have h0 : (2 * (F.E.total_rank_sum : ℤ) - ⌈a⌉ + 1).toNat = 0 := by omega
  rw [F.step_function_formula hp, finite_strict_complete_distance.val_unfold, F.E.tomatrix_step_function_data_structure.eval_odd_identity_via_good_point hp, h0]
  simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.density_x]

theorem step_integer_value_formula {p : ℚ × ℚ} (hp : F.E.twisted_all_steps_in_complement p) {n : ℕ} (hn : n < 2 * F.E.total_rank_sum) :
    val (((F.E.support_pair p).translate_step F.E.total_rank_sum).step ((n : ℝ) + 1)) = F.E.density_x (2 * F.E.total_rank_sum - n) := by
  rw [F.step_function_formula hp, finite_strict_complete_distance.val_unfold, F.E.tomatrix_step_function_data_structure.eval_odd_identity_via_good_point hp]
  have h1 : ⌈(n : ℝ) + 1⌉ = (n : ℤ) + 1 := by rw [Int.ceil_add_one, Int.ceil_natCast]
  rw [h1]
  congr 1
  omega

theorem nonneg_exponent_under_edge {p : ℚ × ℚ} (hp : F.E.twisted_all_steps_in_complement p) (e : ℕ) : 0 ≤ F.E.density_x e := by
  rw [← F.E.tomatrix_step_function_data_structure.eval_odd_identity_via_good_point hp e, ← finite_strict_complete_distance.val_unfold]
  exact step_function_structure_entropy_decomposition_determinant.val_nonneg_orthogonal_pair_lattice_steps_3 _

theorem n_pow_neg_C0_le_one {p : ℚ × ℚ} (hp : F.E.twisted_all_steps_in_complement p) (e : ℕ) : F.E.density_x e ≤ 1 := by
  rw [← F.E.tomatrix_step_function_data_structure.eval_odd_identity_via_good_point hp e, ← finite_strict_complete_distance.val_unfold, ← A.mass, ← finite_strict_complete_distance.val_eq_M_val]
  exact step_function_structure_entropy_decomposition_determinant.val_le_diameter _

theorem squared_norm_as_weighted_sum {p : ℚ × ℚ} (hp : F.E.twisted_all_steps_in_complement p) :
    norm_from_origin ((F.E.support_pair p).translate_step F.E.total_rank_sum) ^ 2 =
      ∑ n : Fin (k * (2 * F.pair_relation_def)), (2 * (n : ℝ) + 1) * F.E.density_x ((k * (2 * F.pair_relation_def)) - n) := by
  have hN : k * (2 * F.pair_relation_def) = 2 * F.E.total_rank_sum := by rw [F.e_equals_k_times_f]; ring
  obtain ⟨V, hV⟩ : ∃ V : ℕ → ℝ, V = fun j : ℕ => val (((F.E.support_pair p).translate_step F.E.total_rank_sum).step (j : ℝ)) := ⟨_, rfl⟩
  have hw : ∀ j : ℕ, 0 ≤ V j - V (j + 1) := fun j => by
    rw [hV]
    dsimp only
    push_cast
    exact sub_nonneg.2 (step_function_structure_entropy_decomposition_determinant.val_monotone_orthogonal_pair_lattice_steps_3 (((F.E.support_pair p).translate_step F.E.total_rank_sum).anti (by linarith)))
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure ℝ,
      μ = ∑ j ∈ Finset.range (2 * F.E.total_rank_sum + 1), ENNReal.ofReal (V j - V (j + 1)) • Measure.dirac (j : ℝ) :=
    ⟨_, rfl⟩
  haveI : IsFiniteMeasure μ := ⟨by
    rw [hμ, Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.2 fun j _ => by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have analyticity_hyp : ((F.E.support_pair p).translate_step F.E.total_rank_sum).pushforward_measure = μ := by
    refine step_function_structure_entropy_decomposition_determinant.marginal_measure_uniqueness _ fun a => ?_
    have log_height_bound : ∀ j ∈ Finset.range (2 * F.E.total_rank_sum + 1),
        (ENNReal.ofReal (V j - V (j + 1)) • Measure.dirac (j : ℝ)) (Set.Ici a) =
          ENNReal.ofReal (val (((F.E.support_pair p).translate_step F.E.total_rank_sum).step (max a (j : ℝ))) -
            val (((F.E.support_pair p).translate_step F.E.total_rank_sum).step (max a ((j + 1 : ℕ) : ℝ)))) := by
      intro j _
      rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ici, hV]
      dsimp only
      push_cast
      by_cases haj : a ≤ (j : ℝ)
      · rw [Set.indicator_of_mem (show (j : ℝ) ∈ Set.Ici a from haj), Pi.one_apply, mul_one,
          max_eq_right haj, max_eq_right (by linarith)]
      · push_neg at haj
        rw [Set.indicator_of_notMem (show (j : ℝ) ∉ Set.Ici a from not_le.2 haj), mul_zero,
          max_eq_left haj.le]
        by_cases imaginary_part_inequality : a ≤ (j : ℝ) + 1
        · have h1 : ⌈a⌉ = (j : ℤ) + 1 := by
            rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
          have h2 : ⌈(j : ℝ) + 1⌉ = (j : ℤ) + 1 := by rw [Int.ceil_add_one, Int.ceil_natCast]
          rw [max_eq_right imaginary_part_inequality, F.step_constant_on_ceiling_interval hp (h1.trans h2.symm), sub_self, ENNReal.ofReal_zero]
        · push_neg at imaginary_part_inequality
          rw [max_eq_left imaginary_part_inequality.le, sub_self, ENNReal.ofReal_zero]
    have hnn : ∀ j ∈ Finset.range (2 * F.E.total_rank_sum + 1),
        0 ≤ val (((F.E.support_pair p).translate_step F.E.total_rank_sum).step (max a (j : ℝ))) -
          val (((F.E.support_pair p).translate_step F.E.total_rank_sum).step (max a ((j + 1 : ℕ) : ℝ))) := fun j _ =>
      sub_nonneg.2 (step_function_structure_entropy_decomposition_determinant.val_monotone_orthogonal_pair_lattice_steps_3 (((F.E.support_pair p).translate_step F.E.total_rank_sum).anti
        (max_le_max le_rfl (by push_cast; linarith))))
    rw [measureReal_def, hμ, Measure.finsetSum_apply, Finset.sum_congr rfl log_height_bound,
      ← ENNReal.ofReal_sum_of_nonneg hnn, ENNReal.toReal_ofReal (Finset.sum_nonneg hnn)]
    have h_telescope_result := Finset.sum_range_sub'
      (fun j : ℕ => val (((F.E.support_pair p).translate_step F.E.total_rank_sum).step (max a (j : ℝ)))) (2 * F.E.total_rank_sum + 1)
    rw [h_telescope_result, F.step_large_a_gives_zero hp (a := max a ((2 * F.E.total_rank_sum + 1 : ℕ) : ℝ))
      (lt_of_lt_of_le (by push_cast; linarith) (le_max_right _ _)), sub_zero]
    by_cases ha : a ≤ 0
    · rw [Nat.cast_zero, max_eq_right ha, F.step_nonpositive_gives_top hp le_rfl, F.step_nonpositive_gives_top hp ha]
    · push_neg at ha
      rw [Nat.cast_zero, max_eq_left ha.le]
  rw [step_function_structure_entropy_decomposition_determinant.second_moment_as_integral, analyticity_hyp, hμ,
    integral_finsetSum_measure (fun j _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  rw [Finset.sum_congr rfl fun j _ => by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw j), smul_eq_mul]]
  rw [summation_by_parts_quad.summation_by_parts_quadratic V (2 * F.E.total_rank_sum)]
  have hV0 : V (2 * F.E.total_rank_sum + 1) = 0 := by
    rw [hV]
    exact F.step_large_a_gives_zero hp (by push_cast; linarith)
  rw [hV0, mul_zero, sub_zero,
    Fin.sum_univ_eq_sum_range (fun n => (2 * (n : ℝ) + 1) * F.E.density_x (k * (2 * F.pair_relation_def) - n)), hN]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  rw [hV]
  dsimp only
  push_cast
  rw [F.step_integer_value_formula hp hn]

theorem weighted_sum_upper_bound_step_function_and_node_energy {p : ℚ × ℚ} (hp : F.E.twisted_all_steps_in_complement p) :
    ∑ n : Fin (k * (2 * F.pair_relation_def)), (((n : ℕ) / k : ℕ) : ℝ) * F.E.density_x ((k * (2 * F.pair_relation_def)) - n) ≤
      norm_from_origin ((F.E.support_pair p).translate_step F.E.total_rank_sum) ^ 2 / (2 * k) := by
  rw [F.squared_norm_as_weighted_sum hp, Finset.sum_div]
  refine Finset.sum_le_sum fun n _ => ?_
  have hρ := F.nonneg_exponent_under_edge hp (k * (2 * F.pair_relation_def) - n)
  rcases Nat.eq_zero_or_pos k with hk | hk
  · have := n.2
    simp [hk] at this
  · have h_k_le_d : (0 : ℝ) < k := by exact_mod_cast hk
    have h1 : (((n : ℕ) / k : ℕ) :    ℝ) ≤ (2 * (n : ℝ) + 1) / (2 * k) :=
      calc (((n : ℕ) / k : ℕ) : ℝ)    ≤ ((n : ℕ) : ℝ) / k := Nat.cast_div_le
        _ ≤ (2 * (n : ℝ) + 1) / (2    * k) := by
          rw [div_le_div_iff₀ h_k_le_d (by positivity)]
          nlinarith
    calc (((n : ℕ) / k : ℕ) : ℝ) *    F.E.density_x (k * (2 * F.pair_relation_def) - n)
        ≤ (2 * (n : ℝ) + 1) / (2 *    k) * F.E.density_x (k * (2 * F.pair_relation_def) - n) :=
          mul_le_mul_of_nonneg_right  h1 hρ
      _ = (2 * (n : ℝ) + 1) * F.E.density_x (k * (2 * F.pair_relation_def) - n) / (2 * k) := by ring

theorem sum_lower_bound_inequality {p : ℚ × ℚ} (hp : F.E.twisted_all_steps_in_complement p) :
    norm_from_origin ((F.E.support_pair p).translate_step F.E.total_rank_sum) ^ 2 / (2 * k) - 2 * k * (2 * F.pair_relation_def : ℕ) ≤
      ∑ n : Fin (k * (2 * F.pair_relation_def)), ((n : ℝ) / k - 1) * F.E.density_x ((k * (2 * F.pair_relation_def)) - n) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp
  have h_k_le_d : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [F.squared_norm_as_weighted_sum hp]
  have hS : ∑ n : Fin (k * (2 * F.pair_relation_def)), F.E.density_x (k * (2 * F.pair_relation_def) - n) ≤ (k : ℝ) * (2 * F.pair_relation_def) := by
    calc ∑ n : Fin (k * (2 * F.pair_relation_def)), F.E.density_x (k * (2 * F.pair_relation_def) - n)
        ≤ ∑ _n : Fin (k * (2 * F.pair_relation_def)), (1 : ℝ) := Finset.sum_le_sum fun n _ => F.n_pow_neg_C0_le_one hp _
      _ = (k : ℝ) * (2 * F.pair_relation_def) := by simp
  have hS0 : 0 ≤ ∑ n : Fin (k * (2 * F.pair_relation_def)), F.E.density_x (k * (2 * F.pair_relation_def) - n) :=
    Finset.sum_nonneg fun n _ => F.nonneg_exponent_under_edge hp _
  have heq : ∑ n : Fin (k * (2 * F.pair_relation_def)), ((n : ℝ) / k - 1) * F.E.density_x (k * (2 * F.pair_relation_def) - n) =
      (∑ n : Fin (k * (2 * F.pair_relation_def)), (2 * (n : ℝ) + 1) * F.E.density_x (k * (2 * F.pair_relation_def) - n)) / (2 * k) -
        (1 + 1 / (2 * k)) * ∑ n : Fin (k * (2 * F.pair_relation_def)), F.E.density_x (k * (2 * F.pair_relation_def) - n) := by
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    field_simp
    ring
  rw [heq]
  have two_pow_k_bound : 1 / (2 * (k : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hm : 1 / (2 * (k : ℝ)) * ∑ n : Fin (k * (2 * F.pair_relation_def)), F.E.density_x (k * (2 * F.pair_relation_def) - n) ≤
      1 / 2 * ∑ n : Fin (k * (2 * F.pair_relation_def)), F.E.density_x (k * (2 * F.pair_relation_def) - n) :=
    mul_le_mul_of_nonneg_right two_pow_k_bound hS0
  have r_nonneg : (0 : ℝ) ≤ (k : ℝ) * (2 * F.pair_relation_def) := by positivity
  push_cast
  nlinarith

end labeled_edge_structure

end spectral_character_approximation.arithmetic_geometry_heights

