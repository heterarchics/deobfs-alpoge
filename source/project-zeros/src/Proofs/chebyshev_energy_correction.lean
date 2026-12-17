module
public import Proofs.tensor_solution_construction

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.lattice_approximation_constructions.chebyshev_energy_correction_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds spectral_character_approximation.lattice_approximation_constructions

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem scalar_mul_preserves_bound {integral_closure_level_bounds : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : additive_combinatorics_sieve.decreasing_truncated_sequence_prop integral_closure_level_bounds b) (h_prime_2 : integral_closure_level_bounds ≤ n) (t : ℝ≥0) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (t • b) := by
  obtain ⟨hm, ⟨B, hB⟩, ha, hz⟩ := hb
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) zero_le'
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (ha m μ) zero_le'
  · simp only [Pi.smul_apply]
    rw [hz m (h_prime_2.trans hm'), _root_.smul_zero]

theorem nonneg_chebyshev_energy_correction_bounds_3 (a : ℝ) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : 0 ≤ correction_term_lattice_approximation_constructions a b j μ := le_max_left _ _

theorem upper_bound_chebyshev_energy_correction_bounds_3 {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : correction_term_lattice_approximation_constructions a b j μ ≤ 3 * a * b j μ := by
  unfold correction_term_lattice_approximation_constructions
  have hb : (0 : ℝ) ≤ b j μ := NNReal.coe_nonneg _
  have h1 := min_le_left (a * b j μ) μ
  have h2 := min_le_right (a * b j μ) μ
  have h3 : 0 ≤ a * b j μ := mul_nonneg ha hb
  refine max_le (by positivity) ?_
  nlinarith

theorem max_min_expression_lipschitz_chebyshev_energy_correction_bounds {a : ℝ} (ha : 0 ≤ a) {x y : ℝ} (hxy : x ≤ y) (μ : ℝ) :
    |max 0 (6 * min (a * x) μ - 3 * a * x - 2 * μ) - max 0 (6 * min (a * y) μ - 3 * a * y - 2 * μ)| ≤
      3 * a * (y - x) := by
  have hax : a * x ≤ a * y := mul_le_mul_of_nonneg_left hxy ha
  have h_linear_map_2 : |(6 * min (a * x) μ - 3 * a * x - 2 * μ) - (6 * min (a * y) μ - 3 * a * y - 2 * μ)| ≤
      3 * a * (y - x) := by
    rw [abs_le]
    rcases min_cases (a * x) μ with ⟨h1, h_coeff_eq_5⟩ | ⟨h1, h_coeff_eq_5⟩ <;>
      rcases min_cases (a * y) μ with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> rw [h1, h2] <;> constructor <;> linarith
  calc _ = |max (6 * min (a * x) μ - 3 * a * x - 2 * μ) 0 - max (6 * min (a * y) μ - 3 * a * y - 2 * μ) 0| := by
        rw [max_comm 0, max_comm 0]
    _ ≤ _ := abs_max_sub_max_le_abs _ _ _
    _ ≤ _ := h_linear_map_2

theorem combined_expression_monotone {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) {j j' : ℕ} {μ : ℝ} (hb : b j' μ ≤ b j μ) {ρ : ℝ}
    (hρ : |ρ| ≤ r / 2) :
    3 * a * r * (b j' μ : ℝ) / 2 + correction_term_lattice_approximation_constructions a b j' μ * ρ ≤ 3 * a * r * (b j μ : ℝ) / 2 + correction_term_lattice_approximation_constructions a b j μ * ρ := by
  have hb' : (b j' μ : ℝ) ≤ b j μ := by exact_mod_cast hb
  have h := max_min_expression_lipschitz_chebyshev_energy_correction_bounds ha hb' μ
  have hpos : 0 ≤ 3 * a * ((b j μ : ℝ) - b j' μ) := mul_nonneg (by positivity) (by linarith)
  have hm : (correction_term_lattice_approximation_constructions a b j' μ - correction_term_lattice_approximation_constructions a b j μ) * ρ ≤ 3 * a * ((b j μ : ℝ) - b j' μ) * (r / 2) := by
    calc _ ≤ |(correction_term_lattice_approximation_constructions a b j' μ - correction_term_lattice_approximation_constructions a b j μ) * ρ| := le_abs_self _
      _ = |correction_term_lattice_approximation_constructions a b j' μ - correction_term_lattice_approximation_constructions a b j μ| * |ρ| := abs_mul _ _
      _ ≤ _ := mul_le_mul h hρ (abs_nonneg _) hpos
  nlinarith

theorem root_of_unity_bound (i : Fin (r + 1)) : |cone_evaluation_bounds.density_x r i| ≤ r / 2 := by
  unfold cone_evaluation_bounds.density_x
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  rw [abs_le]
  constructor <;> linarith

theorem succ_decrement (i : Fin r) : cone_evaluation_bounds.density_x r i.succ = cone_evaluation_bounds.density_x r i.castSucc - 1 := by
  unfold cone_evaluation_bounds.density_x
  simp only [Fin.val_succ, Fin.coe_castSucc]
  push_cast
  ring

theorem transformed_lattice_is_chebyshev_energy_correction_bounds_2 (L : tensor_parameter_structure p n) : all_satisfy_predicate n (tensor_entry_construction r L.a L.b L.c) := by
  obtain ⟨main_result_assembled_ultrametric_germ_davenport, ⟨q_expansion_image_ball, h_extra_bound_3⟩, hba, hbz⟩ := L.valuation_growth_b
  obtain ⟨preservation, ⟨centralizer_extension, hBc⟩, hca, hcz⟩ := L.truncated_sequence_prop
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  intro i
  refine ⟨fun m => ?_, ⟨(3 * (L.a : ℝ) * (centralizer_extension + r / 2) + 6 * L.a * r).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · have hb := main_result_assembled_ultrametric_germ_davenport m
    have hc := preservation m
    refine Measurable.indicator ?_ (measurableSet_Ici : MeasurableSet (Set.Ici (0.76 * (L.a : ℝ))))
    unfold correction_term_lattice_approximation_constructions
    fun_prop
  · simp only [tensor_entry_construction, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (L.c m μ : ℝ) ≤ centralizer_extension := by exact_mod_cast hBc m μ
      have hb1 : (L.b m μ : ℝ) ≤ 1 := by exact_mod_cast L.b_le_one m μ
      have corollary_Q : (0 : ℝ) ≤ L.b m μ := NNReal.coe_nonneg _
      have hg0 := nonneg_chebyshev_energy_correction_bounds_3 (L.a : ℝ) L.b m μ
      have hg := upper_bound_chebyshev_energy_correction_bounds_3 ha L.b m μ
      have hρ := (abs_le.mp (root_of_unity_bound (r := r) i)).2
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      have h1 : correction_term_lattice_approximation_constructions L.a L.b m μ * cone_evaluation_bounds.density_x r i ≤ correction_term_lattice_approximation_constructions L.a L.b m μ * (r / 2) := mul_le_mul_of_nonneg_left hρ hg0
      have h2 : correction_term_lattice_approximation_constructions L.a L.b m μ * (r / 2) ≤ 3 * L.a * (r / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
      have h3 : (L.a : ℝ) * L.c m μ ≤ L.a * centralizer_extension := mul_le_mul_of_nonneg_left hc ha
      have h4 : (L.a : ℝ) * r * L.b m μ ≤ L.a * r * 1 := mul_le_mul_of_nonneg_left hb1 (mul_nonneg ha hr)
      have h5 : (0 : ℝ) ≤ L.a * r := mul_nonneg ha hr
      linarith
    · exact zero_le'
  · simp only [tensor_entry_construction, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hcf : (L.b m μ : ℝ) + L.c (m + 1) μ ≤ L.c m μ := by exact_mod_cast L.b_plus_c_le_c m μ
      have corollary_Q : (0 : ℝ) ≤ L.b m μ := NNReal.coe_nonneg _
      have h := combined_expression_monotone (r := r) ha L.b (hba m μ) (root_of_unity_bound i)
      nlinarith
    · exact le_refl _
  · funext μ
    have corollary_Q : L.b m μ = 0 := by simp [hbz m (L.valuation_le_n.trans hm)]
    have hc0 : L.c m μ = 0 := by simp [hcz m (L.valuation_le_n.trans hm)]
    have hg : correction_term_lattice_approximation_constructions L.a L.b m μ = 0 := by
      unfold correction_term_lattice_approximation_constructions
      rw [corollary_Q]
      simp only [NNReal.coe_zero, mul_zero, sub_zero]
      apply max_eq_left
      have := min_le_left (0 : ℝ) μ
      have := min_le_right (0 : ℝ) μ
      linarith
    simp only [tensor_entry_construction, Set.indicator, Pi.zero_apply]
    rw [hg, corollary_Q, hc0]
    simp

theorem transformed_lattice_is_chebyshev_energy_correction_bounds_3 (L : tensor_parameter_structure p n) : nondecreasing_with_shifted_j p (tensor_entry_construction r L.a L.b L.c) := by
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · simp only [tensor_entry_construction, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      rw [succ_decrement]
      have := nonneg_chebyshev_energy_correction_bounds_3 (L.a : ℝ) L.b j μ
      nlinarith
    · exact le_refl _
  · simp only [tensor_entry_construction, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      rw [succ_decrement]
      have hcf : (L.b j μ : ℝ) + L.c (j + 1) μ ≤ L.c j μ := by exact_mod_cast L.b_plus_c_le_c j μ
      have hb := L.valuation_growth_b.2.2.1 j μ
      have h := combined_expression_monotone (r := r) ha L.b hb (root_of_unity_bound i.castSucc)
      have hg := upper_bound_chebyshev_energy_correction_bounds_3 ha L.b j μ
      have h3 : 3 * (L.a : ℝ) * ((L.b j μ : ℝ) + L.c (j + 1) μ) ≤ 3 * L.a * L.c j μ :=
        mul_le_mul_of_nonneg_left hcf (by positivity)
      nlinarith
    · exact le_refl _

end spectral_character_approximation.lattice_approximation_constructions.chebyshev_energy_correction_bounds
