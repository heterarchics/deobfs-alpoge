module
public import Proofs.cone_integral_bounds
public import Proofs.weight_defect_density
public import Proofs.cone_measurable_lipschitz
public import Proofs.cone_defect_discrepancy

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations cone_defect_term_and_discrepancy

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {N : Finset (OnePoint (ZMod p))} {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}

def cone_correction_term (k : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun m μ => if a m μ = c m μ then 0 else μ.toNNReal / k

private theorem cone_correction_bound {a₀ c₀ : ℕ → ℝ → ℝ≥0} (hk : 3 ≤ N.card) (m : ℕ) {μ : ℝ} (h0 : 0 < μ)
    (hcle : c₀ m μ ≤ a₀ m μ)
    (hd : a₀ m μ = c₀ m μ ∨ (2 * μ / N.card ≤ (a₀ m μ : ℝ) - c₀ m μ ∧ (a₀ m μ : ℝ) - c₀ m μ ≤ μ)) :
    c₀ m μ + cone_correction_term N.card a₀ c₀ m μ + cone_correction_term N.card a₀ c₀ m μ ≤ a₀ m μ ∧
      (cone_correction_term N.card a₀ c₀ m μ : ℝ) ≤ μ := by
  have transition_matrix_existence : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have from_membership : (1 : ℝ) ≤ N.card := by exact_mod_cast (show 1 ≤ N.card by omega)
  unfold cone_correction_term
  split_ifs with he
  · simp only [add_zero, NNReal.coe_zero]; exact ⟨hcle, h0.le⟩
  · obtain ⟨moller_column_decomposition, -⟩ := hd.resolve_left he
    have h_approx_cond_14 : ((μ.toNNReal / N.card : ℝ≥0) : ℝ) = μ / N.card := by
      rw [NNReal.coe_div, Real.coe_toNNReal _ h0.le, NNReal.coe_natCast]
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe]; push_cast; rw [Real.coe_toNNReal _ h0.le]
      have : μ / N.card + μ / N.card = 2 * μ / N.card := by ring
      linarith
    · rw [h_approx_cond_14]; exact div_le_self h0.le from_membership

theorem cone_upper_sum_in_cone (hW : prime_interval_and_condition_prop) (ha : ∀ v, decreasing_truncated_sequence_prop n (a v)) (hc : ∀ v, decreasing_truncated_sequence_prop n (c v))
    (hac : ∀ v i, ∀ μ ∈ open_interval_one_to_p p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) : decreasing_truncated_sequence_prop n (cone_upper_bound N a c) := by
  have complex_structure_sq : MeasurableSet (open_interval_one_to_p p) := by rw [hW.1 p]; exact measurableSet_Ioo
  choose galois_orbit_integer_forms h_sq_eq using fun v => (ha v).2.1
  choose centralizer_extension hBc using fun v => (hc v).2.1
  refine ⟨fun m => ?_, ⟨∑ v ∈ N, (2 * galois_orbit_integer_forms v + centralizer_extension v), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact Measurable.indicator (((Finset.measurable_sum N fun v _ => ((ha v).1 m).add ((hc v).1 m)).add
      (measurable_sum_difference ha hc m)).div_const 2) complex_structure_sq
  · by_cases hμ : μ ∈ open_interval_one_to_p p
    · simp only [cone_upper_bound, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
      have hg := cone_discrepancy_le_sum (N := N) (a - c) m (cone_element_positive hμ).le
      have hd : ∀ v ∈ N, ((a - c) v m μ : ℝ) ≤ galois_orbit_integer_forms v := fun v _ =>
        (NNReal.coe_le_coe.mpr (tsub_le_self.trans (h_sq_eq v m μ)))
      have hs1 := Finset.sum_le_sum hd
      have pfaffian_as_determinant_of_submatrix : ∀ v ∈ N, (a v m μ : ℝ) + c v m μ ≤ galois_orbit_integer_forms v + centralizer_extension v := fun v _ =>
        add_le_add (NNReal.coe_le_coe.mpr (h_sq_eq v m μ)) (NNReal.coe_le_coe.mpr (hBc v m μ))
      have h_unit_valuation := Finset.sum_le_sum pfaffian_as_determinant_of_submatrix
      have hB : ∀ v ∈ N, (0 : ℝ) ≤ galois_orbit_integer_forms v := fun v _ => NNReal.coe_nonneg _
      have h_matroid_closure_2 := Finset.sum_nonneg hB
      rw [← NNReal.coe_le_coe]
      push_cast
      have eval_rename_sum_inr_eq_aeval_map : ∑ v ∈ N, (2 * (galois_orbit_integer_forms v : ℝ) + centralizer_extension v) = 2 * ∑ v ∈ N, (galois_orbit_integer_forms v : ℝ) + ∑ v ∈ N, (centralizer_extension v : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      have bounded_rational_projection_from_linear_map : ∑ v ∈ N, ((galois_orbit_integer_forms v : ℝ) + centralizer_extension v) = ∑ v ∈ N, (galois_orbit_integer_forms v : ℝ) + ∑ v ∈ N, (centralizer_extension v : ℝ) :=
        Finset.sum_add_distrib
      have h_degree_triple_prop := Finset.sum_nonneg fun v (_ : v ∈ N) => NNReal.coe_nonneg (centralizer_extension v)
      linarith
    · simp [cone_upper_bound, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ]
  · by_cases hμ : μ ∈ open_interval_one_to_p p
    · simp only [cone_upper_bound, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      have h_annulus_bound := monotonicity_cone_defect_term_and_discrepancy (N := N) ha hc m μ
      have h1 := le_abs_self ((cone_defect_term N (a - c) (m + 1) μ : ℝ) - cone_defect_term N (a - c) m μ)
      have h2 := neg_abs_le ((cone_defect_term N (a - c) (m + 1) μ : ℝ) - cone_defect_term N (a - c) m μ)
      rw [← NNReal.coe_le_coe]
      push_cast
      linarith
    · simp [cone_upper_bound, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ]
  · funext μ
    by_cases hμ : μ ∈ open_interval_one_to_p p
    · obtain ⟨hg, hz⟩ := vanishes_beyond_n_cone_defect_term_and_discrepancy (N := N) ha hc hm hμ
      simp [cone_upper_bound, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ, hg, hz]
    · simp [cone_upper_bound, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ]

theorem cone_lower_sum_in_cone (hW : prime_interval_and_condition_prop) (ha : ∀ v, decreasing_truncated_sequence_prop n (a v)) (hc : ∀ v, decreasing_truncated_sequence_prop n (c v))
    (hac : ∀ v i, ∀ μ ∈ open_interval_one_to_p p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) : decreasing_truncated_sequence_prop n (cone_lower_bound_cone_evaluation_decomposition_2 N a c) := by
  have complex_structure_sq : MeasurableSet (open_interval_one_to_p p) := by rw [hW.1 p]; exact measurableSet_Ioo
  choose galois_orbit_integer_forms h_sq_eq using fun v => (ha v).2.1
  choose centralizer_extension hBc using fun v => (hc v).2.1
  refine ⟨fun m => ?_, ⟨∑ v ∈ N, (2 * galois_orbit_integer_forms v + centralizer_extension v), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact Measurable.indicator (((Finset.measurable_sum N fun v _ => ((ha v).1 m).add ((hc v).1 m)).sub
      (measurable_sum_difference ha hc m)).div_const 2) complex_structure_sq
  · by_cases hμ : μ ∈ open_interval_one_to_p p
    · simp only [cone_lower_bound_cone_evaluation_decomposition_2, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
      have hg := cone_discrepancy_le_sum (N := N) (a - c) m (cone_element_positive hμ).le
      have hd : ∀ v ∈ N, ((a - c) v m μ : ℝ) ≤ galois_orbit_integer_forms v := fun v _ =>
        (NNReal.coe_le_coe.mpr (tsub_le_self.trans (h_sq_eq v m μ)))
      have hs1 := Finset.sum_le_sum hd
      have pfaffian_as_determinant_of_submatrix : ∀ v ∈ N, (a v m μ : ℝ) + c v m μ ≤ galois_orbit_integer_forms v + centralizer_extension v := fun v _ =>
        add_le_add (NNReal.coe_le_coe.mpr (h_sq_eq v m μ)) (NNReal.coe_le_coe.mpr (hBc v m μ))
      have h_unit_valuation := Finset.sum_le_sum pfaffian_as_determinant_of_submatrix
      have hB : ∀ v ∈ N, (0 : ℝ) ≤ galois_orbit_integer_forms v := fun v _ => NNReal.coe_nonneg _
      have h_matroid_closure_2 := Finset.sum_nonneg hB
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [NNReal.coe_sub_def]
      push_cast
      have eval_rename_sum_inr_eq_aeval_map : ∑ v ∈ N, (2 * (galois_orbit_integer_forms v : ℝ) + centralizer_extension v) = 2 * ∑ v ∈ N, (galois_orbit_integer_forms v : ℝ) + ∑ v ∈ N, (centralizer_extension v : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      have bounded_rational_projection_from_linear_map : ∑ v ∈ N, ((galois_orbit_integer_forms v : ℝ) + centralizer_extension v) = ∑ v ∈ N, (galois_orbit_integer_forms v : ℝ) + ∑ v ∈ N, (centralizer_extension v : ℝ) :=
        Finset.sum_add_distrib
      have h_degree_triple_prop := Finset.sum_nonneg fun v (_ : v ∈ N) => NNReal.coe_nonneg (centralizer_extension v)
      have hS := Finset.sum_nonneg fun v (_ : v ∈ N) => add_nonneg (NNReal.coe_nonneg (a v m μ)) (NNReal.coe_nonneg (c v m μ))
      have hmax : max (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) - cone_defect_term N (a - c) m μ) 0 ≤
          ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) :=
        max_le (by linarith [NNReal.coe_nonneg (cone_defect_term N (a - c) m μ)]) hS
      linarith
    · simp [cone_lower_bound_cone_evaluation_decomposition_2, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ]
  · by_cases hμ : μ ∈ open_interval_one_to_p p
    · simp only [cone_lower_bound_cone_evaluation_decomposition_2, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      have h_annulus_bound := monotonicity_cone_defect_term_and_discrepancy (N := N) ha hc m μ
      have h1 := le_abs_self ((cone_defect_term N (a - c) (m + 1) μ : ℝ) - cone_defect_term N (a - c) m μ)
      have h2 := neg_abs_le ((cone_defect_term N (a - c) (m + 1) μ : ℝ) - cone_defect_term N (a - c) m μ)
      rw [← NNReal.coe_le_coe]
      rw [NNReal.coe_sub_def, NNReal.coe_sub_def]
      push_cast
      exact max_le_max (by linarith) le_rfl
    · simp [cone_lower_bound_cone_evaluation_decomposition_2, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ]
  · funext μ
    by_cases hμ : μ ∈ open_interval_one_to_p p
    · obtain ⟨hg, hz⟩ := vanishes_beyond_n_cone_defect_term_and_discrepancy (N := N) ha hc hm hμ
      simp [cone_lower_bound_cone_evaluation_decomposition_2, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ, hg, hz]
    · simp [cone_lower_bound_cone_evaluation_decomposition_2, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ]

theorem cone_upper_lower_interleave (hW : prime_interval_and_condition_prop) (ha : ∀ v, decreasing_truncated_sequence_prop n (a v)) (hc : ∀ v, decreasing_truncated_sequence_prop n (c v))
    (hac : ∀ v i, ∀ μ ∈ open_interval_one_to_p p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∀ m, ∀ μ ∈ open_interval_one_to_p p, cone_lower_bound_cone_evaluation_decomposition_2 N a c m μ ≤ cone_upper_bound N a c m μ ∧ cone_upper_bound N a c (m + 1) μ ≤ cone_lower_bound_cone_evaluation_decomposition_2 N a c m μ := by
  intro m μ hμ
  have hμ0 := (cone_element_positive hμ).le
  have key : ∀ v ∈ N, ((a v (m + 1) μ : ℝ) + c v (m + 1) μ) + ((a - c) v (m + 1) μ : ℝ) +
      ((a - c) v m μ : ℝ) ≤ (a v m μ : ℝ) + c v m μ := by
    intro v _
    obtain ⟨h1, h2⟩ := hac v m μ hμ
    obtain ⟨h3, -⟩ := hac v (m + 1) μ hμ
    simp only [Pi.sub_apply, NNReal.coe_sub h1, NNReal.coe_sub h3]
    have : (a v (m + 1) μ : ℝ) ≤ c v m μ := by exact_mod_cast h2
    linarith
  have g1 := cone_discrepancy_le_sum (N := N) (a - c) m hμ0
  have g2 := cone_discrepancy_le_sum (N := N) (a - c) (m + 1) hμ0
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib] at hsum
  simp only [cone_upper_bound, cone_lower_bound_cone_evaluation_decomposition_2, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
  constructor
  · exact div_le_div_of_nonneg_right (tsub_le_self.trans le_self_add) (by norm_num)
  · refine div_le_div_of_nonneg_right ?_ (by norm_num)
    apply le_tsub_of_add_le_right
    rw [← NNReal.coe_le_coe]
    push_cast
    simp only [Finset.sum_add_distrib]
    linarith

theorem cone_upper_lower_sum_identity (ha : ∀ v, decreasing_truncated_sequence_prop n (a v)) (hc : ∀ v, decreasing_truncated_sequence_prop n (c v))
    (hac : ∀ v i, ∀ μ ∈ open_interval_one_to_p p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∀ m, ∀ μ ∈ open_interval_one_to_p p, cone_upper_bound N a c m μ + cone_lower_bound_cone_evaluation_decomposition_2 N a c m μ = ∑ v ∈ N, (a v m μ + c v m μ) := by
  intro m μ hμ
  have hg := cone_discrepancy_a_minus_c_bound (N := N) (a := a) (c := c) m (cone_element_positive hμ).le
  simp only [cone_upper_bound, cone_lower_bound_cone_evaluation_decomposition_2, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
  rw [← add_div, add_assoc, add_tsub_cancel_of_le hg, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero]

theorem cone_upper_minus_lower_eq_diff (ha : ∀ v, decreasing_truncated_sequence_prop n (a v)) (hc : ∀ v, decreasing_truncated_sequence_prop n (c v))
    (hac : ∀ v i, ∀ μ ∈ open_interval_one_to_p p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∀ m, ∀ μ ∈ open_interval_one_to_p p, cone_upper_bound N a c m μ - cone_lower_bound_cone_evaluation_decomposition_2 N a c m μ = cone_defect_term N (a - c) m μ := by
  intro m μ hμ
  have hg := cone_discrepancy_a_minus_c_bound (N := N) (a := a) (c := c) m (cone_element_positive hμ).le
  simp only [cone_upper_bound, cone_lower_bound_cone_evaluation_decomposition_2, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
  have hle : (∑ v ∈ N, (a v m μ + c v m μ) - cone_defect_term N (a - c) m μ) / 2 ≤
      (∑ v ∈ N, (a v m μ + c v m μ) + cone_defect_term N (a - c) m μ) / 2 :=
    div_le_div_of_nonneg_right (tsub_le_self.trans le_self_add) (by norm_num)
  rw [← NNReal.coe_inj, NNReal.coe_sub hle, NNReal.coe_div, NNReal.coe_div, NNReal.coe_add, NNReal.coe_sub hg]
  push_cast; ring

theorem cone_diff_le_max (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : μ ∈ open_interval_one_to_p p) :
    cone_defect_term N d m μ ≤ cone_scaled_sum N d m μ := by
  have h0 := cone_element_positive hμ
  rw [← NNReal.coe_le_coe, cone_discrepancy_max_formula d m h0, cone_scaled_sum, NNReal.coe_mul, Real.coe_toNNReal _ h0.le]
  exact mul_le_mul_of_nonneg_left (additive_combinatorics_sieve.frobenius_energy_measure.max_defect_zero_le_main N _) h0.le

theorem cone_diff_lipschitz (d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    |(cone_defect_term N d m μ : ℝ) - cone_defect_term N d' m μ| ≤ ∑ v ∈ N, |(d v m μ : ℝ) - d' v m μ| := by
  rw [cone_defect_term, cone_defect_term, Real.coe_toNNReal', Real.coe_toNNReal']
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show (∑ v ∈ N, (2 * min (d v m μ : ℝ) μ - d v m μ) - 2 * μ) -
      (∑ v ∈ N, (2 * min (d' v m μ : ℝ) μ - d' v m μ) - 2 * μ) =
      ∑ v ∈ N, ((2 * min (d v m μ : ℝ) μ - d v m μ) - (2 * min (d' v m μ : ℝ) μ - d' v m μ)) by
    simp only [Finset.sum_sub_distrib]; ring]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => min_truncation_lipschitz _ _ _)

theorem cone_continuous_dependence (hW : prime_interval_and_condition_prop) (ha : ∀ v, decreasing_truncated_sequence_prop n (a v)) (hc : ∀ v, decreasing_truncated_sequence_prop n (c v))
    (hac : ∀ v i, ∀ μ ∈ open_interval_one_to_p p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0, (∀ v, decreasing_truncated_sequence_prop n (a' v)) →
      (∀ v, decreasing_truncated_sequence_prop n (c' v)) → (∀ v i, ∀ μ ∈ open_interval_one_to_p p, c' v i μ ≤ a' v i μ ∧ a' v (i + 1) μ ≤ c' v i μ) →
      (∀ v m, ∀ μ ∈ open_interval_one_to_p p, |(a v m μ : ℝ) - a' v m μ| ≤ δ ∧ |(c v m μ : ℝ) - c' v m μ| ≤ δ) →
      |cone_integral_difference p n N a' c' - cone_integral_difference p n N a c| ≤ K * δ ∧
        defect_log p n (cone_upper_bound N a' c') (cone_upper_bound N a c) ≤ K * δ ∧ defect_log p n (cone_lower_bound_cone_evaluation_decomposition_2 N a' c') (cone_lower_bound_cone_evaluation_decomposition_2 N a c) ≤ K * δ := by
  exact cone_functional_analysis.cone_continuous_dependence hW ha hc hac

theorem cone_energy_identity (hW : prime_interval_and_condition_prop) (ha : ∀ v, decreasing_truncated_sequence_prop n (a v)) (hc : ∀ v, decreasing_truncated_sequence_prop n (c v))
    (hac : ∀ v i, ∀ μ ∈ open_interval_one_to_p p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    cross_sum_p_adic p n (cone_upper_bound N a c) (cone_upper_bound N a c) + cross_sum_p_adic p n (cone_lower_bound_cone_evaluation_decomposition_2 N a c) (cone_lower_bound_cone_evaluation_decomposition_2 N a c) + cone_integral_difference p n N a c =
      ∑ m ∈ Finset.range n, ∫ μ in open_interval_one_to_p p, ((1 / 2) * (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) ^ 2 +
        (1 / 2) * (cone_scaled_sum N (a - c) m μ : ℝ) ^ 2) ∂inverse_measure_on_Ico p := by
  exact cone_functional_analysis.cone_energy_identity hW ha hc hac

theorem cone_symmetric_case_formula (hW : prime_interval_and_condition_prop) {a₀ c₀ : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a₀) (hc : decreasing_truncated_sequence_prop n c₀)
    (hac : ∀ i, ∀ μ ∈ open_interval_one_to_p p, c₀ i μ ≤ a₀ i μ ∧ a₀ (i + 1) μ ≤ c₀ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ open_interval_one_to_p p, a₀ m μ = c₀ m μ ∨ (2 * μ / N.card ≤ (a₀ m μ : ℝ) - c₀ m μ ∧ (a₀ m μ : ℝ) - c₀ m μ ≤ μ)) :
    cone_integral_difference p n N (fun _ => a₀) (fun _ => c₀) = 0 ∧
      ∀ m, ∀ μ ∈ open_interval_one_to_p p, cone_upper_bound N (fun _ => a₀) (fun _ => c₀) m μ = N.card * (a₀ m μ - cone_correction_term N.card a₀ c₀ m μ) ∧
        cone_lower_bound_cone_evaluation_decomposition_2 N (fun _ => a₀) (fun _ => c₀) m μ = N.card * (c₀ m μ + cone_correction_term N.card a₀ c₀ m μ) := by
  have transition_matrix_existence : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  refine ⟨?_, fun m μ hμ => ?_⟩
  · rw [cone_integral_difference]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ => setIntegral_eq_zero_of_forall_eq_zero fun μ hμ => ?_)
    obtain ⟨h1, h2⟩ := cone_discrepancy_explicit_formula (N := N) hk m (cone_element_positive hμ) (hac m μ hμ).1 (hd m μ hμ)
    rw [h1, h2, sub_self]
  · have h0 := cone_element_positive hμ
    obtain ⟨h1, -⟩ := cone_discrepancy_explicit_formula (N := N) hk m h0 (hac m μ hμ).1 (hd m μ hμ)
    have hcle : (c₀ m μ : ℝ) ≤ a₀ m μ := by exact_mod_cast (hac m μ hμ).1
    simp only [cone_upper_bound, cone_lower_bound_cone_evaluation_decomposition_2, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ, cone_correction_term]
    split_ifs at h1 ⊢ with he
    · have hg : cone_defect_term N ((fun _ => a₀) - fun _ => c₀) m μ = 0 := by exact_mod_cast h1
      rw [hg, he]
      simp only [Finset.sum_const, nsmul_eq_mul, add_zero, tsub_zero]
      constructor <;> (rw [← NNReal.coe_inj]; push_cast; ring)
    · obtain ⟨moller_column_decomposition, modular_difference_expression_derivative⟩ := (hd m μ hμ).resolve_left he
      have factorial_divisibility_preservation : 2 * μ ≤ N.card * ((a₀ m μ : ℝ) - c₀ m μ) := by
        have := (div_le_iff₀ transition_matrix_existence).mp moller_column_decomposition; linarith
      have h_approx_cond_14 : ((μ.toNNReal / N.card : ℝ≥0) : ℝ) = μ / N.card := by
        rw [NNReal.coe_div, Real.coe_toNNReal _ h0.le, NNReal.coe_natCast]
      have hle : μ.toNNReal / N.card ≤ a₀ m μ := by
        rw [← NNReal.coe_le_coe, h_approx_cond_14, div_le_iff₀ transition_matrix_existence]
        nlinarith [NNReal.coe_nonneg (c₀ m μ)]
      have hg : cone_defect_term N ((fun _ => a₀) - fun _ => c₀) m μ ≤ ∑ v ∈ N, (a₀ m μ + c₀ m μ) := by
        rw [← NNReal.coe_le_coe, h1]; push_cast
        simp only [Finset.sum_const, nsmul_eq_mul]
        nlinarith [NNReal.coe_nonneg (c₀ m μ)]
      constructor
      · rw [← NNReal.coe_inj, NNReal.coe_div, NNReal.coe_add, h1, NNReal.coe_mul, NNReal.coe_sub hle, h_approx_cond_14]
        push_cast
        simp only [Finset.sum_const, nsmul_eq_mul]
        field_simp
        ring
      · rw [← NNReal.coe_inj, NNReal.coe_div, NNReal.coe_sub hg, h1, NNReal.coe_mul, NNReal.coe_add, h_approx_cond_14]
        push_cast
        simp only [Finset.sum_const, nsmul_eq_mul]
        field_simp
        ring

theorem cone_symmetric_reduction_cone (hW : prime_interval_and_condition_prop) {a₀ c₀ : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a₀) (hc : decreasing_truncated_sequence_prop n c₀)
    (hac : ∀ i, ∀ μ ∈ open_interval_one_to_p p, c₀ i μ ≤ a₀ i μ ∧ a₀ (i + 1) μ ≤ c₀ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ open_interval_one_to_p p, a₀ m μ = c₀ m μ ∨ (2 * μ / N.card ≤ (a₀ m μ : ℝ) - c₀ m μ ∧ (a₀ m μ : ℝ) - c₀ m μ ≤ μ)) :
    decreasing_truncated_sequence_prop n (fun m => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a₀ m - cone_correction_term N.card a₀ c₀ m)) ∧
      decreasing_truncated_sequence_prop n (fun m => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c₀ m + cone_correction_term N.card a₀ c₀ m)) ∧
      ∀ m, ∀ μ ∈ open_interval_one_to_p p, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c₀ m + cone_correction_term N.card a₀ c₀ m) μ ≤ additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a₀ m - cone_correction_term N.card a₀ c₀ m) μ ∧
        additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a₀ (m + 1) - cone_correction_term N.card a₀ c₀ (m + 1)) μ ≤ additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c₀ m + cone_correction_term N.card a₀ c₀ m) μ := by
  have complex_structure_sq : MeasurableSet (open_interval_one_to_p p) := by rw [hW.1 p]; exact measurableSet_Ioo
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ m, Measurable (cone_correction_term N.card a₀ c₀ m) := by
    intro m
    have hE : MeasurableSet {x | a₀ m x = c₀ m x} := by
      have : {x | a₀ m x = c₀ m x} = {x | a₀ m x ≤ c₀ m x} ∩ {x | c₀ m x ≤ a₀ m x} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_setOf_eq]; exact le_antisymm_iff
      rw [this]
      exact (measurableSet_le (ha.1 m) (hc.1 m)).inter (measurableSet_le (hc.1 m) (ha.1 m))
    exact Measurable.ite hE measurable_const (measurable_real_toNNReal.div_const _)
  have facts : ∀ m, ∀ μ ∈ open_interval_one_to_p p, c₀ m μ + cone_correction_term N.card a₀ c₀ m μ + cone_correction_term N.card a₀ c₀ m μ ≤ a₀ m μ ∧
      (cone_correction_term N.card a₀ c₀ m μ : ℝ) ≤ μ := fun m μ hμ =>
    cone_correction_bound (N := N) hk m (cone_element_positive hμ) (hac m μ hμ).1 (hd m μ hμ)
  have hsa : ∀ m, ∀ μ ∈ open_interval_one_to_p p, cone_correction_term N.card a₀ c₀ m μ ≤ a₀ m μ := fun m μ hμ =>
    le_trans (by simp only [add_assoc]; exact le_add_self.trans (add_le_add_right le_add_self _)) (facts m μ hμ).1
  have h_c_prime : ∀ m μ, cone_correction_term N.card a₀ c₀ (m + 1) μ = 0 ∨
      cone_correction_term N.card a₀ c₀ (m + 1) μ = μ.toNNReal / N.card := by
    intro m μ; unfold cone_correction_term; split_ifs <;> simp
  have h_v_le_one_iff : ∀ m μ, cone_correction_term N.card a₀ c₀ m μ = 0 ∨ cone_correction_term N.card a₀ c₀ m μ = μ.toNNReal / N.card := by
    intro m μ; unfold cone_correction_term; split_ifs <;> simp
  obtain ⟨galois_orbit_integer_forms, h_sq_eq⟩ := ha.2.1
  obtain ⟨centralizer_extension, hBc⟩ := hc.2.1
  refine ⟨⟨fun m => ((ha.1 m).sub (aeval_homogeneous_scaling_span_integrality_transcendence m)).indicator complex_structure_sq, ⟨galois_orbit_integer_forms, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    ⟨fun m => ((hc.1 m).add (aeval_homogeneous_scaling_span_integrality_transcendence m)).indicator complex_structure_sq, ⟨centralizer_extension + p, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    fun m μ hμ => ?_⟩
  · by_cases hμ : μ ∈ open_interval_one_to_p p
    · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]; exact tsub_le_self.trans (h_sq_eq m μ)
    · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ]
  · by_cases hμ : μ ∈ open_interval_one_to_p p
    · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
      have h1 := hsa m μ hμ
      have h2 := hsa (m + 1) μ hμ
      have hf := (facts m μ hμ).1
      have hi := (hac m μ hμ).2
      have hst := ha.2.2.1 m μ
      rw [← NNReal.coe_le_coe, NNReal.coe_sub h1, NNReal.coe_sub h2]
      rw [← NNReal.coe_le_coe] at hf hi hst
      push_cast at hf hi hst
      rcases h_c_prime m μ with hs | hs <;> rcases h_v_le_one_iff m μ with hs' | hs' <;> rw [hs] <;> rw [hs'] at hf ⊢ <;>
        push_cast at hf ⊢ <;> linarith [NNReal.coe_nonneg (μ.toNNReal / N.card), NNReal.coe_nonneg (c₀ m μ)]
    · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ]
  · funext μ
    have h1 := congrFun (ha.2.2.2 m hm) μ
    have h2 := congrFun (hc.2.2.2 m hm) μ
    simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, cone_correction_term, h1, h2]
  · by_cases hμ : μ ∈ open_interval_one_to_p p
    · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
      have hs := (facts m μ hμ).2
      have hp : μ < p := by have := hμ; rw [hW.1 p] at this; exact this.2
      rw [← NNReal.coe_le_coe]; push_cast
      have := NNReal.coe_le_coe.mpr (hBc m μ)
      linarith
    · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ]
  · by_cases hμ : μ ∈ open_interval_one_to_p p
    · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
      have hf := (facts (m + 1) μ hμ).1
      have hi := (hac m μ hμ).2
      have hst := hc.2.2.1 m μ
      rw [← NNReal.coe_le_coe] at hf hi hst ⊢
      push_cast at hf hi hst ⊢
      rcases h_c_prime m μ with hs | hs <;> rcases h_v_le_one_iff m μ with hs' | hs' <;> rw [hs] at hf ⊢ <;> rw [hs'] <;>
        push_cast at hf ⊢ <;> linarith [NNReal.coe_nonneg (μ.toNNReal / N.card), NNReal.coe_nonneg (c₀ m μ)]
    · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ]
  · funext μ
    have h1 := congrFun (ha.2.2.2 m hm) μ
    have h2 := congrFun (hc.2.2.2 m hm) μ
    simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, cone_correction_term, h1, h2]
  · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
    have h1 := hsa m μ hμ
    have h2 := hsa (m + 1) μ hμ
    have hf := (facts m μ hμ).1
    have hi := (hac m μ hμ).2
    refine ⟨le_tsub_of_add_le_right hf, ?_⟩
    exact tsub_le_self.trans (hi.trans le_self_add)

end additive_combinatorics_sieve.Cone
