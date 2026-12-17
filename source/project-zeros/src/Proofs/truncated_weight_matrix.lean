module

public import Proofs.tensor_solution_construction
public import Proofs.closure_monotone_and_measurable

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.lattice_approximation_constructions

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def truncated_scaled_indicator (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (μ : ℝ) : ℝ≥0 := U.indicator (fun μ => (min (a : ℝ) (e' * μ)).toNNReal) μ

def weight_matrix_lower (r : ℕ) (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (b : ℕ → ℝ → ℝ≥0) : mono_data r := fun i j μ =>
  ((r - (i : ℕ) : ℕ) : ℝ≥0) * truncated_scaled_indicator a U e' μ * b j μ

def weight_matrix_upper (r : ℕ) (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (b c : ℕ → ℝ → ℝ≥0) : mono_data r := fun i j μ =>
  ((r - (i : ℕ) : ℕ) : ℝ≥0) * (a - truncated_scaled_indicator a U e' μ) * b j μ + a * c j μ

end spectral_character_approximation.lattice_approximation_constructions

namespace spectral_character_approximation.lattice_approximation_constructions.truncated_indicator_construction

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds spectral_character_approximation.lattice_approximation_constructions

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem truncated_indicator_le_a (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (μ : ℝ) : truncated_scaled_indicator a U e' μ ≤ a := by
  classical
  unfold truncated_scaled_indicator
  by_cases hμ : μ ∈ U
  · simp only [Set.indicator_apply, if_pos hμ]
    exact Real.toNNReal_le_iff_le_coe.2 (min_le_left _ _)
  · simp [Set.indicator_apply, hμ]

theorem truncated_indicator_le_scaled (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (μ : ℝ) : truncated_scaled_indicator a U e' μ ≤ ((e' : ℝ) * μ).toNNReal := by
  classical
  unfold truncated_scaled_indicator
  by_cases hμ : μ ∈ U
  · simp only [Set.indicator_apply, if_pos hμ]
    exact Real.toNNReal_le_toNNReal (min_le_right _ _)
  · simp [Set.indicator_apply, hμ]

theorem truncated_indicator_measurable (a : ℝ≥0) {U : Set ℝ} (hU : MeasurableSet U) (e' : ℕ) : Measurable (truncated_scaled_indicator a U e') := by
  unfold truncated_scaled_indicator
  exact (Measurable.real_toNNReal (measurable_const.min (measurable_const.mul measurable_id))).indicator hU

theorem weight_matrix_satisfies_condition (L : tensor_parameter_structure p n) {U : Set ℝ} (hU : MeasurableSet U) (r e' : ℕ) :
    all_satisfy_predicate n (weight_matrix_lower r L.a U e' L.b) := by
  intro i
  refine ⟨fun j => ?_, ⟨(r : ℝ≥0) * L.a, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact (measurable_const.mul (truncated_indicator_measurable L.a hU e')).mul (L.valuation_growth_b.1 j)
  · simp only [weight_matrix_lower]
    calc ((r - (i : ℕ) : ℕ) : ℝ≥0) * truncated_scaled_indicator L.a U e' μ * L.b j μ ≤ (r : ℝ≥0) * L.a * 1 :=
          mul_le_mul' (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le r i)) (truncated_indicator_le_a _ _ _ _)) (L.b_le_one j μ)
      _ = (r : ℝ≥0) * L.a := mul_one _
  · simp only [weight_matrix_lower]
    exact mul_le_mul' le_rfl (L.valuation_growth_b.2.2.1 j μ)
  · funext μ
    simp [weight_matrix_lower, L.valuation_growth_b.2.2.2 j (L.valuation_le_n.trans hj)]

theorem measurable_set_construction_property (L : tensor_parameter_structure p n) {U : Set ℝ} (hU : MeasurableSet U) (r e' : ℕ) :
    all_satisfy_predicate n (weight_matrix_upper r L.a U e' L.b L.c) := by
  intro i
  obtain ⟨centralizer_extension, hBc⟩ := L.truncated_sequence_prop.2.1
  refine ⟨fun j => ?_, ⟨(r : ℝ≥0) * L.a + L.a * centralizer_extension, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact ((measurable_const.mul (measurable_const.sub (truncated_indicator_measurable L.a hU e'))).mul
      (L.valuation_growth_b.1 j)).add (measurable_const.mul (L.truncated_sequence_prop.1 j))
  · simp only [weight_matrix_upper]
    refine add_le_add ?_ (mul_le_mul' le_rfl (hBc j μ))
    calc ((r - (i : ℕ) : ℕ) : ℝ≥0) * (L.a - truncated_scaled_indicator L.a U e' μ) * L.b j μ ≤ (r : ℝ≥0) * L.a * 1 :=
          mul_le_mul' (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le r i)) tsub_le_self) (L.b_le_one j μ)
      _ = (r : ℝ≥0) * L.a := mul_one _
  · simp only [weight_matrix_upper]
    exact add_le_add (mul_le_mul' le_rfl (L.valuation_growth_b.2.2.1 j μ)) (mul_le_mul' le_rfl (L.truncated_sequence_prop.2.2.1 j μ))
  · funext μ
    simp [weight_matrix_upper, L.valuation_growth_b.2.2.2 j (L.valuation_le_n.trans hj), L.truncated_sequence_prop.2.2.2 j (L.valuation_le_n.trans hj)]

theorem succ_decrement (r : ℕ) (i : Fin r) : spectral_character_approximation.cone_evaluation_bounds.density_x r i.succ = spectral_character_approximation.cone_evaluation_bounds.density_x r i.castSucc - 1 := by
  simp only [spectral_character_approximation.cone_evaluation_bounds.density_x, Fin.val_succ, Fin.coe_castSucc]
  push_cast
  ring

end spectral_character_approximation.lattice_approximation_constructions.truncated_indicator_construction

namespace spectral_character_approximation.lattice_approximation_constructions

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem lattice_construction_multi_property (L : tensor_parameter_structure p n) {B : Set ℝ} (hB : measurable_set_condition_lattice_approximation_constructions L B) {r : ℕ} (hrp : r < p) {e : ℕ} (he : Odd e)
    (e' : ℕ) :
    all_satisfy_predicate n (weight_matrix_lower r L.a (exceptional_mu_set L.a B e) e' L.b) ∧ all_satisfy_predicate n (weight_matrix_upper r L.a (exceptional_mu_set L.a B e) e' L.b L.c) ∧
      modulus_growth_condition_sieve_constructions p (weight_matrix_lower r L.a (exceptional_mu_set L.a B e) e' L.b) ∧ modulus_growth_condition_sieve_constructions p (weight_matrix_upper r L.a (exceptional_mu_set L.a B e) e' L.b L.c) ∧
      (weight_matrix_lower r L.a (exceptional_mu_set L.a B e) e' L.b + weight_matrix_upper r L.a (exceptional_mu_set L.a B e) e' L.b L.c = L.a • weight_function_linear r L.b L.c) ∧
      (e' = 0 → weight_matrix_lower r L.a (exceptional_mu_set L.a B e) e' L.b = 0) ∧
      (∀ (i : Fin r) (j : ℕ), ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p,
        weight_matrix_lower r L.a (exceptional_mu_set L.a B e) e' L.b i.castSucc j μ ≤
          weight_matrix_lower r L.a (exceptional_mu_set L.a B e) e' L.b i.succ j μ + ((e' : ℝ) * μ).toNNReal) ∧
      nondecreasing_with_shifted_j p (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) := by
  classical
  have hU : MeasurableSet (exceptional_mu_set L.a B e) := measurable_set_closure_properties.measurable_set_transform _ hB.1 e
  refine ⟨truncated_indicator_construction.weight_matrix_satisfies_condition L hU r e', truncated_indicator_construction.measurable_set_construction_property L hU r e', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j μ _
    simp only [weight_matrix_lower]
    refine mul_le_mul' (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le_sub_left ?_ r)) le_rfl) le_rfl
    simp [Fin.val_succ]
  · intro i j μ _
    simp only [weight_matrix_upper]
    refine add_le_add (mul_le_mul' (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le_sub_left ?_ r)) le_rfl) le_rfl) le_rfl
    simp [Fin.val_succ]
  · funext i j μ
    have h := add_tsub_cancel_of_le (truncated_indicator_construction.truncated_indicator_le_a L.a (exceptional_mu_set L.a B e) e' μ)
    simp only [weight_matrix_lower, weight_matrix_upper, weight_function_linear, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc _ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * (truncated_scaled_indicator L.a (exceptional_mu_set L.a B e) e' μ + (L.a - truncated_scaled_indicator L.a (exceptional_mu_set L.a B e) e' μ)) *
          L.b j μ + L.a * L.c j μ := by ring
      _ = _ := by rw [h]; ring
  · rintro rfl
    funext i j μ
    simp [weight_matrix_lower, truncated_scaled_indicator, Set.indicator_apply, min_eq_right L.a.coe_nonneg]
  · intro i j μ _
    simp only [weight_matrix_lower]
    have hi : r - (i.castSucc : ℕ) = r - (i.succ : ℕ) + 1 := by
      have := i.isLt
      simp only [Fin.val_succ, Fin.coe_castSucc]
      omega
    rw [hi, Nat.cast_add, Nat.cast_one, add_mul, add_mul, one_mul, add_le_add_iff_left]
    calc truncated_scaled_indicator L.a (exceptional_mu_set L.a B e) e' μ * L.b j μ ≤ truncated_scaled_indicator L.a (exceptional_mu_set L.a B e) e' μ * 1 :=
          mul_le_mul' le_rfl (L.b_le_one j μ)
      _ = truncated_scaled_indicator L.a (exceptional_mu_set L.a B e) e' μ := mul_one _
      _ ≤ _ := truncated_indicator_construction.truncated_indicator_le_scaled _ _ _ _
  · refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
    · by_cases hμ : μ ∈ exceptional_mu_set (L.a : ℝ) B e
      · by_cases hj : j < L.integral_closure_level_bounds
        · simp only [indicator_weighted_function, Set.indicator_apply, if_pos hμ, if_pos hj]
          refine Real.toNNReal_le_toNNReal (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (le_max_left _ _)))
          rw [truncated_indicator_construction.succ_decrement]
          linarith
        · simp [indicator_weighted_function, Set.indicator_apply, hμ, hj]
      · simp [indicator_weighted_function, Set.indicator_apply, hμ]
    · by_cases hμ : μ ∈ exceptional_mu_set (L.a : ℝ) B e
      · by_cases hj1 : j + 1 < L.integral_closure_level_bounds
        · have hj : j < L.integral_closure_level_bounds := by omega
          simp only [indicator_weighted_function, Set.indicator_apply, if_pos hμ, if_pos hj, if_pos hj1]
          apply Real.toNNReal_le_toNNReal
          have hB' : μ ∈ B := hμ.1.1
          have hhi : μ ∉ large_mu_set (L.a    : ℝ) := hμ.1.2
          have hb1 : L.b j μ = 1 :=      by rw [hB.2 j μ hhi, if_pos ⟨hj, hB'⟩]
          have max_reverse_upper_2 := L.b_plus_c_le_c j μ
          rw [hb1] at max_reverse_upper_2
          have hc : (1 : ℝ) + (L.c (j    + 1) μ : ℝ) ≤ (L.c j μ : ℝ) := by exact_mod_cast max_reverse_upper_2
          have hlt : μ < 0.76 * (L.a     : ℝ) := by
            simp only [large_mu_set, Set.mem_setOf_eq, not_le] at hhi
            exact hhi
          have ha : (0 : ℝ) < L.a :=     L.a_pos
          have hg : defect_function (L.a : ℝ) e μ ≤ 3 * L.a := by
            refine max_le (by positivity) ?_
            have := abs_nonneg ((L.a     : ℝ) - e * μ)
            linarith
          rw [truncated_indicator_construction.succ_decrement]
          nlinarith
        · simp [indicator_weighted_function, Set.indicator_apply, hμ, hj1]
      · simp [indicator_weighted_function, Set.indicator_apply, hμ]

end spectral_character_approximation.lattice_approximation_constructions
