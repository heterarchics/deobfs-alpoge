module
public import Proofs.approximation_map_existence_3
public import Proofs.combined_jacobian_construction
public import Proofs.projection_contraction_props
public import Proofs.equivariant_approximation_existence
public import Proofs.weighted_prime_exception_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.addition_approximation_distance
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L}

theorem addition_preserves_approximation_and_distance_bound (sc : sieve_parameter_context) (hω : w.tendsto_to_zero_transverse_tendsto sc.ω) (hc : w.supported_by_K_only ≤ sc.T) {x y : w.W.M.F} (hx0 : x.step_mean = 0)
    (hy0 : y.step_mean = 0) (hx : w.approximation_sequence x sc.G sc.G (sc.e / sc.T ^ 2)) (hy : w.approximation_sequence y sc.G sc.G (sc.e / sc.T ^ 2)) :
    w.approximation_sequence (x ⊞₂ y) (5 * sc.G) (100 * sc.G ^ 5 / sc.e) (sc.e / sc.T) ∧
      sc.ω.weight_exception_sum_bound sc.e fun P => dist (w.residual_map P (x ⊞₂ y)) (w.residual_map P x ⊞₂ w.residual_map P y) ≤ 2 * sc.e := by
  have hT := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have he := sc.chain_edge_lengths_positive
  have h_t_pos_2 : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := sc.linear_log_cubic_bound.trans (by rw [div_le_one h_t_pos_2]; linarith)
  have hG : 100 ≤ sc.G := hT.trans h_ideal_gen_prop
  have h_min_spec : 0 < sc.G := by linarith
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  have power_series_homogenized_eval : w.supported_by_K_only ≤ sc.G := hc.trans h_ideal_gen_prop
  have hc0 : 0 ≤ w.supported_by_K_only := by linarith
  set e₀ := sc.e / sc.T ^ 2 with e_zero_def
  set S : ℝ := 2 * (sc.G + 2) with h_s_def_2
  have he₀ : 0 < e₀ := by positivity
  have iterated_tower_bounds_2 : 10000 ≤ sc.T ^ 2 := by nlinarith
  have h_one_le_half_div : e₀ ≤ 1 := by rw [e_zero_def, div_le_one (by positivity)]; linarith
  have hS0 : 0 < S := by rw [h_s_def_2]; positivity
  have h_iter_le : 2 * S ≤ 5 * sc.G := by rw [h_s_def_2]; linarith
  have det_diophantine : S ≤ 3 * sc.G := by rw [h_s_def_2]; linarith
  have integral_valued_implies_bounded_denominator : 1 ≤ 2 * S / e₀ := by rw [le_div_iff₀ he₀]; nlinarith
  have h_log_nonneg_59 : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg integral_valued_implies_bounded_denominator
  have nonvanishing_log_representation : Real.log (2 * S / e₀) ≤ 5 * sc.G ^ 3 / sc.e := by
    have h1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos integral_valued_implies_bounded_denominator)
    have h2 : 2 * S / e₀ = 2 * S * sc.T ^ 2 / sc.e := by rw [e_zero_def, div_div_eq_mul_div]
    have h_indep_family_2 : sc.T ^ 2 ≤ sc.G ^ 2 := pow_le_pow_left₀ h_t_pos_2.le h_ideal_gen_prop 2
    have h3 : 2 * S * sc.T ^ 2 ≤ 5 * sc.G ^ 3 := by
      calc 2 * S * sc.T ^ 2 ≤ (5 * sc.G) * sc.G ^ 2 :=
            mul_le_mul h_iter_le h_indep_family_2 (by positivity) (by positivity)
        _ = 5 * sc.G ^ 3 := by ring
    have h4 : 2 * S * sc.T ^ 2 / sc.e ≤ 5 * sc.G ^ 3 / sc.e := div_le_div_of_nonneg_right h3 he.le
    linarith
  set H : ℝ := 2 * sc.G + w.supported_by_K_only * 2 * S * Real.log (2 * S / e₀) with h_height_def
  have h_alg_indep_apply : 0 ≤ H := by rw [h_height_def]; positivity
  have hH : H ≤ 27 * sc.G ^ 5 / sc.e := by
    have implication_chain_2 : sc.G ≤ sc.G ^ 5 / sc.e := by
      rw [le_div_iff₀ he]
      have : sc.G ≤ sc.G ^ 5 := by
        calc sc.G = sc.G ^ 1 := (pow_one _).symm
          _ ≤ sc.G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    have hm : w.supported_by_K_only * 2 * S ≤ sc.G * (5 * sc.G) := by
      calc w.supported_by_K_only * 2 * S = w.supported_by_K_only * (2 * S) := by ring
        _ ≤ sc.G * (5 * sc.G) := mul_le_mul power_series_homogenized_eval       h_iter_le (by positivity) h_min_spec.le
    have hb : w.supported_by_K_only * 2 * S * Real.log (2 * S / e₀) ≤ sc.G * (5 * sc.G) * (5 * sc.G ^ 3 / sc.e) :=
      mul_le_mul hm nonvanishing_log_representation h_log_nonneg_59 (by positivity)
    have hb' : sc.G * (5 * sc.G) * (5 * sc.G ^ 3 / sc.e) = 25 * (sc.G ^ 5 / sc.e) := by ring
    have : 27 * sc.G ^ 5 / sc.e = 27 * (sc.G ^ 5 / sc.e) := by ring
    rw [h_height_def]; linarith
  have hΛ : (Fintype.card w.D : ℝ) * (8 * S * (2 : ℝ) ^ 3 * H) / sc.e ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.scale_bound
    have hy : 100 ≤ sc.G / sc.e := hG.trans (le_div_self h_min_spec.le he he1)
    have hnum : (Fintype.card w.D : ℝ) * (8 * S * (2 : ℝ) ^ 3 * H) ≤
        sc.G * (8 * (3 * sc.G) * 8 * (27 * sc.G ^ 5 / sc.e)) := by
      have opaque_X_property_from_group_data : 8 * S * (2 : ℝ) ^ 3 * H ≤ 8 * (3 * sc.G) * 8 * (27 * sc.G ^ 5 / sc.e) := by
        have : 8 * S * (2 : ℝ) ^ 3 * H = 8 * S * 8 * H := by norm_num
        rw [this]
        have z_sub_x_ne_zero : 8 * S * 8 ≤ 8 * (3 * sc.G) * 8 := by linarith
        exact mul_le_mul z_sub_x_ne_zero hH h_alg_indep_apply (by positivity)
      exact mul_le_mul (hdc.trans power_series_homogenized_eval) opaque_X_property_from_group_data (by positivity) h_min_spec.le
    have heq : sc.G * (8 * (3 * sc.G) * 8 * (27 * sc.G ^ 5 / sc.e)) / sc.e ^ 3 =
        5184 * (sc.G ^ 7 / sc.e ^ 4) := by ring
    have h7 : sc.G ^ 7 / sc.e ^ 4 ≤ (sc.G / sc.e) ^ 7 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_of_le_one he.le he1 (by norm_num))
    have h_pow_le_pow_48 : 5184 * (sc.G / sc.e) ^ 7 ≤ (sc.G / sc.e) ^ 20 := by
      have hy0 : 0 ≤ sc.G / sc.e := by linarith
      have h13 : (5184 : ℝ) ≤ (sc.G / sc.e) ^ 13 := by
        calc (5184 : ℝ) ≤ 100 ^ 13 := by norm_num
          _ ≤ (sc.G / sc.e) ^ 13 := pow_le_pow_left₀ (by norm_num) hy 13
      calc 5184 * (sc.G / sc.e) ^ 7 ≤ (sc.G / sc.e) ^ 13 * (sc.G / sc.e) ^ 7 :=
            mul_le_mul_of_nonneg_right h13 (pow_nonneg hy0 7)
        _ = (sc.G / sc.e) ^ 20 := by ring
    calc (Fintype.card w.D : ℝ) * (8 * S * (2 : ℝ) ^ 3 * H) / sc.e ^ 3
        ≤ sc.G * (8 * (3 * sc.G) * 8 * (27 * sc.G ^ 5 / sc.e)) / sc.e ^ 3 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 5184 * (sc.G ^ 7 / sc.e ^ 4) := heq
      _ ≤ 5184 * (sc.G / sc.e) ^ 7 := by linarith
      _ ≤ _ := h_pow_le_pow_48
  have hsum := w.approximate_linear_combination_bound (ι := Fin 2) Finset.univ (N := 2) (by simp) (by norm_num) ![x, y]
    (fun _ => 1) sc.ω hω (R₀ := sc.G) (B₀ := sc.G) (e₀ := e₀) (e₁ := sc.e) (S := S)
    (fun i _ => by fin_cases i <;> simpa) (fun i _ => by fin_cases i <;> simpa)
    (fun _ _ => le_rfl) (by linarith) h_min_spec.le he₀ h_one_le_half_div he (by rw [h_s_def_2]; push_cast; ring)
    (by push_cast; exact hΛ)
  have height_product_bound_height_invariance_and_dependence : (span_of_finset_pairwise Finset.univ fun i : Fin 2 => (1 : ℝ≥0) • (![x, y] : Fin 2 → w.W.M.F) i) = x ⊞₂ y := by
    rw [additive_combinatorics_sieve.binary_sum_eq_add]; simp
  have h_box_sum_2 : ∀ P, (span_of_finset_pairwise Finset.univ fun i : Fin 2 => (1 : ℝ≥0) • w.residual_map P ((![x, y] : Fin 2 → w.W.M.F) i)) =
      w.residual_map P x ⊞₂ w.residual_map P y := fun P => by rw [additive_combinatorics_sieve.binary_sum_eq_add]; simp
  obtain ⟨h1, h2⟩ := hsum
  push_cast at h1 h2
  have h_ratio_le_one : 40 / sc.T ≤ 1 := by rw [div_le_one h_t_pos_2]; linarith
  have hE : 40 * e₀ ≤ sc.e / sc.T := by
    rw [e_zero_def, show 40 * (sc.e / sc.T ^ 2) = sc.e / sc.T * (40 / sc.T) by ring]
    exact mul_le_of_le_one_right (by positivity) h_ratio_le_one
  have h_k_exists_2 : 40 * e₀ ≤ sc.e := hE.trans (div_le_self he.le (by linarith))
  have h_apply_3 := hH
  rw [h_height_def] at h_apply_3
  have hfin : 27 * sc.G ^ 5 / sc.e ≤ 100 * sc.G ^ 5 / sc.e :=
    div_le_div_of_nonneg_right (by nlinarith [pow_pos h_min_spec 5]) he.le
  refine ⟨?_, ?_⟩
  · rw [height_product_bound_height_invariance_and_dependence] at h1
    exact additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w h1 (by linarith) (by linarith) (by linarith)
  · refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω h2 le_rfl fun P _ hP => ?_
    rw [height_product_bound_height_invariance_and_dependence, h_box_sum_2] at hP
    linarith
end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.addition_approximation_distance
