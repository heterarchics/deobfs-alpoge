module

public import Proofs.zmod_tuple_bijections
public import Proofs.bijective_action_lattice_bound
public import Proofs.scaling_approximation_error
public import Proofs.shift_weight_algebra

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

private theorem fiber_eq_of_Y_eq {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] {y y' : approximation_data_field_sieve_construction w Γ} (h : y.Y = y'.Y) : y = y' := by
  obtain ⟨Y, e, m, f⟩ := y
  obtain ⟨Y', e', m', f'⟩ := y'
  dsimp only at h
  subst h
  rfl

private theorem approx_dist_smul_scaling {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] {y y' : approximation_data_field_sieve_construction w Γ} {e : ℝ}
    (h : matrix_word_data.corner_distance_structure y y' e) (c : ℝ≥0) : matrix_word_data.corner_distance_structure (approximation_data_field_sieve_construction.smul c y) (approximation_data_field_sieve_construction.smul c y') (c * e) := by
  intro X hX
  show dist (c • y.Y X) (c • y'.Y X) ≤ c * e
  rw [normed_smul_metric_space.dist_smul_nnreal]
  exact mul_le_mul_of_nonneg_left (h X hX) c.2

private theorem approx_dist_map_preservation {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ Θ : Type} [Fintype Γ] [Fintype Θ] {y y' : approximation_data_field_sieve_construction w Γ} {e : ℝ}
    (h : matrix_word_data.corner_distance_structure y y' e) (c : ℝ≥0) (φ : Γ → Θ) : matrix_word_data.corner_distance_structure (matrix_word_data.perturbed_element_construction c φ y) (matrix_word_data.perturbed_element_construction c φ y') e := by
  intro X hX
  show dist (y.Y X ⊞₂ c • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => φ (X o))
    (y'.Y X ⊞₂ c • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => φ (X o)) ≤ e
  refine (normed_smul_metric_space.op_lipschitz _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact h X hX

private theorem approx_dist_smul_commute {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) {ρ : ℝ≥0} (hρ : ρ ≠ 0)
    (y : Fin k → approximation_data_field_sieve_construction w Γ) :
    matrix_word_data.to_multilinear_map hν pt t R (fun v => approximation_data_field_sieve_construction.smul ρ (y v)) = approximation_data_field_sieve_construction.smul ρ (matrix_word_data.to_multilinear_map hν pt (t * ρ) R y) := by
  apply fiber_eq_of_Y_eq
  funext X
  have hd : matrix_word_data.construct_approximating_family hν t R (fun v => approximation_data_field_sieve_construction.smul ρ (y v)) X = matrix_word_data.construct_approximating_family hν (t * ρ) R y X := by
    simp only [matrix_word_data.construct_approximating_family, approximation_data_field_sieve_construction.smul, smul_smul]
  show ((k : ℝ≥0) * t)⁻¹ • ((matrix_word_data.construct_approximating_family hν t R (fun v => approximation_data_field_sieve_construction.smul ρ (y v)) X).mk_step_function_data.support_pair
      ((pt.1 : ℚ), (pt.2 : ℚ))).is_rat_of
    = ρ • (((k : ℝ≥0) * (t * ρ))⁻¹ • ((matrix_word_data.construct_approximating_family hν (t * ρ) R y X).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))).is_rat_of)
  rw [hd, smul_smul]
  congr 1
  rw [show (k : ℝ≥0) * (t * ρ) = ρ * ((k : ℝ≥0) * t) by ring, mul_inv ρ, ← mul_assoc, mul_inv_cancel₀ hρ, one_mul]

theorem main_covering_bound_sieve_constructions : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (R : ℕ), 1 ≤ ϖ → (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (act : Γ → Δ → Γ) (z : option_int_type → approximation_data_field_sieve_construction w Γ) (ρ : ℝ≥0) (δ : ℝ),
      (∀ v, Le act (z v) (approximation_data_field_sieve_construction.scaled_cycle ρ) δ) → 0 ≤ δ → sc.T ≤ ϖ →
      ∀ o : ℝ, 0 ≤ o → o * sc.T ≤ 1 →
      (∀ v, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (z v)) (R / ϖ) o) →
      (∃ R₀ : ℕ, ∀ v, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := Δ) ρ)) (R₀ / ϖ) o) →
      Le act (matrix_word_data.scale_tower (5 * ρ) (scaled_combination_filter ϖ R z)) (approximation_data_field_sieve_construction.scaled_cycle (5 * ρ)) (C * δ + zmod_equidistribution_main.sieve_decay_power sc 5) := by
  refine ⟨12, 1, ?_⟩
  intro w sc g h_infimum_bound_2 Θ hΘ h_scaled_bound_le_threshold ϖ R deficiency_eq_one decomposition_x h_radius_bound_2 Γ Δ _ _ act z ρ δ hz hδ h_open_condition o ho h_bound_127 h_coord_3 h_ring
  obtain ⟨R₀, hF⟩ := h_ring
  have h_varpi_ne_zero : (0 : ℝ≥0) < ϖ := lt_of_lt_of_le one_pos deficiency_eq_one
  have existence_special_eigenvector : matrix_word_data.good_point_condition_predicate_height_bounds (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by decide, fun v => by simp⟩
  have h1 : ∀ i : Fin 3, Le act (approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (z (example_values i)))
      (approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := Δ) ρ)) (4 * δ) := by
    intro i
    refine matrix_word_data.le_monotone_in_delta (matrix_word_data.smul_le_mono (hz (example_values i)) (mk_renaming_perm (example_values i))) ?_
    have : (mk_renaming_perm (example_values i) : ℝ) ≤ 4 := by
      cases h : example_values i <;> simp [mk_renaming_perm]
      norm_num
    nlinarith
  have h2 := matrix_word_data.lattice_distance_bound_predicate_height_bounds fin3_embedding_injective (pt := (1, 0)) ⟨by decide, fun v => by simp⟩ (by norm_num) h_varpi_ne_zero (R := R) (R' := R₀) h1
    (fun i => h_coord_3 (example_values i)) (fun i => hF (example_values i))
  have h3 : Le act (scaled_combination_filter ϖ R z) (approximation_data_field_sieve_construction.smul 3 (matrix_word_data.to_multilinear_map fin3_embedding_injective (1, 0) ϖ R₀
      fun i => approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := Δ) ρ)))
      (3 * (4 * δ + 20 * o + 100 / ϖ)) := by
    rw [scaled_combination_filter]
    convert matrix_word_data.smul_le_mono h2 3 using 1
    push_cast
    ring
  have h4 : matrix_word_data.corner_distance_structure (approximation_data_field_sieve_construction.smul 3 (matrix_word_data.to_multilinear_map fin3_embedding_injective (1, 0) ϖ R₀
      fun i => approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := Δ) ρ)))
      (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := Δ) (10 * ρ)) (400 * o + 4000 / ϖ) := by
    rcases eq_zero_or_pos ρ with hρ | hρ
    · subst hρ
      have int_mv_polynomial_eval : (fun i : Fin 3 => approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := Δ) 0))
          = fun _ => (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w Δ) := by
        funext i
        apply fiber_eq_of_Y_eq
        funext X
        show mk_renaming_perm (example_values i) • (0 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X = (0 : w.A.M.F)
        rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3]
      have bounded_complexity_in_range : approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := Δ) (10 * 0) = approximation_data_field_sieve_construction.smul 3 (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w Δ) := by
        apply fiber_eq_of_Y_eq
        funext X
        show (10 * 0 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X = (3 : ℝ≥0) • (0 : w.A.M.F)
        rw [mul_zero, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3]
      rw [int_mv_polynomial_eval, bounded_complexity_in_range]
      have norm_nonneg_z : matrix_word_data.approximable_by_ball (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w Δ) (R₀ / ϖ) o := by
        intro X hX
        obtain ⟨u, hu, -⟩ := hF (example_values 0) X hX
        refine ⟨(0 : ℝ≥0) • u, (hu.smul 0).mono (by simp; positivity), ?_⟩
        show dist ((0 : ℝ≥0) • u) (0 : w.A.M.F) ≤ o
        rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, dist_self]
        exact ho
      have hc := matrix_word_data.approximation_bound_single fin3_embedding_injective existence_special_eigenvector (by norm_num) h_varpi_ne_zero (R := R₀) (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w Δ) norm_nonneg_z
      refine spectral_character_approximation.pairing_pattern_structure.shift_weight_algebra.approx_error_monotone (approx_dist_smul_scaling hc 3) ?_
      have hp : (0 : ℝ) ≤ 1 / (ϖ : ℝ) := by positivity
      have e1 : (22 : ℝ) / ϖ = 22 * (1 / ϖ) := by ring
      have e2 : (4000 : ℝ) / ϖ = 4000 * (1 / ϖ) := by ring
      rw [e1, e2]
      push_cast
      nlinarith
    · have h_delta_bound_3 : ρ ≠ 0 := hρ.ne'
      have hρr : (0 : ℝ) < ρ := hρ
      set n : Fin 3 → ℕ := ![4, 3, 3] with hn
      have el : (fun i : Fin 3 => approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := Δ) ρ))
          = fun i => approximation_data_field_sieve_construction.smul ρ (matrix_word_data.perturbed_element_construction (n i : ℝ≥0) id (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w Δ)) := by
        funext i
        apply fiber_eq_of_Y_eq
        funext X
        show mk_renaming_perm (example_values i) • ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X
          = ρ • ((0 : w.A.M.F) ⊞₂ (n i : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => id (X o))
        rw [normed_smul_metric_space.midpoint_zero_left, smul_smul, smul_smul]
        congr 1
        fin_cases i <;> simp [n, mk_renaming_perm, example_values, mul_comm]
      rw [el, approx_dist_smul_commute fin3_embedding_injective (1, 0) ϖ R₀ h_delta_bound_3]
      have ht : (0 : ℝ≥0) < ϖ * ρ := mul_pos h_varpi_ne_zero hρ
      have h_varpi_pos_2 : (0 : ℝ) < ϖ := h_varpi_ne_zero
      have hz : matrix_word_data.approximable_by_ball (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w Δ) (R₀ / ((ϖ * ρ : ℝ≥0) : ℝ)) (o / ρ) := by
        intro X hX
        obtain ⟨u, hu, -⟩ := hF (example_values 0) X hX
        refine ⟨(0 : ℝ≥0) • u, (hu.smul 0).mono (by simp; positivity), ?_⟩
        show dist ((0 : ℝ≥0) • u) (0 : w.A.M.F) ≤ o / ρ
        rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, dist_self]
        positivity
      have h_factorization_2 : ∀ v, matrix_word_data.approximable_by_ball (matrix_word_data.perturbed_element_construction (n v : ℝ≥0) id (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w Δ))
          (R₀ / ((ϖ * ρ : ℝ≥0) : ℝ)) (o / ρ) := by
        intro v X hX
        obtain ⟨u, hu, hd⟩ := hF (example_values v) X hX
        have eval_mv_poly_map : (matrix_word_data.perturbed_element_construction (n v : ℝ≥0) id (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w Δ)).Y X
            = ρ⁻¹ • (approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values v)) (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := Δ) ρ)).Y X := by
          have := congrArg (fun y : approximation_data_field_sieve_construction w Δ => y.Y X) (congrFun el v)
          rw [this]
          show _ = ρ⁻¹ • ρ • _
          rw [smul_smul, inv_mul_cancel₀ h_delta_bound_3, one_smul]
        refine ⟨ρ⁻¹ • u, ?_, ?_⟩
        · have := hu.smul ρ⁻¹
          convert this using 1
          push_cast
          field_simp
        · rw [eval_mv_poly_map, normed_smul_metric_space.dist_smul_nnreal]
          push_cast
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left hd (by positivity)
      have spectrum_map_composition_2 : matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := Δ) 1) (R₀ / ((ϖ * ρ : ℝ≥0) : ℝ)) (o / ρ) := by
        intro X hX
        obtain ⟨u, hu, hd⟩ := hF (example_values 0) X hX
        have eval_mv_poly_map : (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := Δ) 1).Y X
            = (4 * ρ)⁻¹ • (approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values 0)) (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := Δ) ρ)).Y X := by
          show (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X = (4 * ρ)⁻¹ • mk_renaming_perm (example_values 0) • ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X
          rw [smul_smul, smul_smul]
          congr 1
          simp only [example_values, mk_renaming_perm, Matrix.cons_val_zero]
          field_simp
        refine ⟨(4 * ρ)⁻¹ • u, ?_, ?_⟩
        · refine (hu.smul (4 * ρ)⁻¹).mono ?_
          have h1 : (0 : ℝ) ≤ R₀ / ϖ := by positivity
          rw [show (R₀ : ℝ) / ((ϖ * ρ : ℝ≥0) : ℝ) = (ρ : ℝ)⁻¹ * (R₀ / ϖ) by push_cast; field_simp]
          refine mul_le_mul_of_nonneg_right ?_ h1
          push_cast
          rw [inv_le_inv₀ (by positivity) hρr]
          linarith
        · rw [eval_mv_poly_map, normed_smul_metric_space.dist_smul_nnreal]
          push_cast
          have : ((4 : ℝ) * ρ)⁻¹ * dist u _ ≤ ((4 : ℝ) * ρ)⁻¹ * o :=
            mul_le_mul_of_nonneg_left hd (by positivity)
          refine this.trans ?_
          rw [div_eq_inv_mul]
          refine mul_le_mul_of_nonneg_right ?_ ho
          rw [inv_le_inv₀ (by positivity) hρr]; linarith
      have hB := sieve_equidistribution.composite_approximation_error_bound_sieve_equidistribution fin3_embedding_injective existence_special_eigenvector (by norm_num) ht n (fun _ => (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w Δ))
        (fun _ => hz) h_factorization_2 spectrum_map_composition_2
      have hC := matrix_word_data.approximation_bound_single fin3_embedding_injective existence_special_eigenvector (by norm_num) ht (R := R₀) (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w Δ) hz
      have hD := approx_dist_map_preservation hC (((∑ v, n v : ℕ) : ℝ≥0) / 3) id
      have hE := spectral_character_approximation.pairing_pattern_structure.shift_weight_algebra.distance_triangle hB hD
      have hG := approx_dist_smul_scaling (approx_dist_smul_scaling hE ρ) 3
      have cylinder_indicator : approximation_data_field_sieve_construction.smul 3 (approximation_data_field_sieve_construction.smul ρ (matrix_word_data.perturbed_element_construction (((∑ v, n v : ℕ) : ℝ≥0) / 3) id (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w Δ)))
          = approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := Δ) (10 * ρ) := by
        apply fiber_eq_of_Y_eq
        funext X
        show (3 : ℝ≥0) • ρ • ((0 : w.A.M.F) ⊞₂ (((∑ v, n v : ℕ) : ℝ≥0) / 3) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => id (X o))
          = (10 * ρ) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X
        rw [normed_smul_metric_space.midpoint_zero_left, smul_smul, smul_smul]
        congr 1
        simp [n, Fin.sum_univ_three]
        ring
      rw [cylinder_indicator] at hG
      refine spectral_character_approximation.pairing_pattern_structure.shift_weight_algebra.approx_error_monotone hG ?_
      have hs : (∑ v, (n v : ℝ)) = 10 := by
        simp [n, Fin.sum_univ_three]; norm_num
      rw [hs]
      have partial_diag_product : (ρ : ℝ) * (10 * (1 + 10) * (o / ρ) + 100 * (1 + 10) / ((ϖ : ℝ) * ρ)
          + (2 * (o / ρ) + 22 / ((ϖ : ℝ) * ρ))) = 112 * o + 1122 * (1 / ϖ) := by
        field_simp
        ring
      have hp : (0 : ℝ) ≤ 1 / (ϖ : ℝ) := by positivity
      have e2 : (4000 : ℝ) / ϖ = 4000 * (1 / ϖ) := by ring
      push_cast
      rw [partial_diag_product, e2]
      nlinarith
  have h5 := matrix_word_data.le_approximate_triangle_y h3 h4
  have reduction_coordinate_height_dichotomy := matrix_word_data.le_truncation h5 (5 * ρ)
  have h7 : matrix_word_data.corner_distance_structure (matrix_word_data.scale_tower (5 * ρ) (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := Δ) (10 * ρ)))
      (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := Δ) (5 * ρ)) 0 := by
    rcases eq_zero_or_pos ρ with hρ | hρ
    · subst hρ
      have key := spectral_character_approximation.Filter.filter_operator_projection.smul_add_triangle_inequality (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := Δ) 0) 0
      have idempotent_commutes_with_a : approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := Δ) (10 * 0) =
          matrix_word_data.add (approximation_data_field_sieve_construction.smul 0 (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := Δ) 0)) (approximation_data_field_sieve_construction.scaled_cycle 0) := by
        apply fiber_eq_of_Y_eq
        funext X
        show (10 * 0 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X = (0 : ℝ≥0) • (0 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X ⊞₂ (0 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X
        simp
      have matrix_dim : approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := Δ) (5 * 0) = approximation_data_field_sieve_construction.smul 0 (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := Δ) 0) := by
        apply fiber_eq_of_Y_eq
        funext X
        show (5 * 0 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X = (0 : ℝ≥0) • (0 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X
        simp
      rw [idempotent_commutes_with_a, matrix_dim, mul_zero]
      exact key
    · have key := spectral_character_approximation.pairing_pattern_structure.shift_weight_algebra.split_shift_decomposition (w := w) (5 * ρ) (10 * ρ) (by positivity)
        (by rw [show (10 : ℝ≥0) * ρ = 5 * ρ + 5 * ρ by ring]; exact le_add_of_nonneg_left (by positivity))
        (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w Δ)
      have idempotent_commutes_with_a : approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := Δ) (10 * ρ) = matrix_word_data.perturbed_element_construction (10 * ρ) id (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w Δ) := by
        apply fiber_eq_of_Y_eq
        funext X
        show (10 * ρ) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X = (0 : w.A.M.F) ⊞₂ (10 * ρ) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => id (X o))
        simp
      have matrix_dim : approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := Δ) (5 * ρ) = matrix_word_data.perturbed_element_construction (10 * ρ - 5 * ρ) id (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w Δ) := by
        apply fiber_eq_of_Y_eq
        funext X
        show (5 * ρ) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X = (0 : w.A.M.F) ⊞₂ (10 * ρ - 5 * ρ) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => id (X o))
        rw [show (10 : ℝ≥0) * ρ - 5 * ρ = 5 * ρ by
          rw [show (10 : ℝ≥0) * ρ = 5 * ρ + 5 * ρ by ring]; exact add_tsub_cancel_right _ _]
        simp
      rw [idempotent_commutes_with_a, matrix_dim]
      exact key
  have z_sub_x_ne_zero := matrix_word_data.le_approximate_triangle_y reduction_coordinate_height_dichotomy h7
  refine matrix_word_data.le_monotone_in_delta z_sub_x_ne_zero ?_
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := h_infimum_bound_2.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have analytic_approx : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hsq : (9160 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 2) := by
    have z_sub_x_ne_zero : (9160 : ℝ) ^ 2 ≤ 10 ^ 8 := by norm_num
    have h_sub_ne_zero : (10 : ℝ) ^ 8 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) valuation_subring_integral.le]
    exact z_sub_x_ne_zero.trans (h_sub_ne_zero.trans hT)
  have house_pow_le_pow_house : sc.T ^ ((1 : ℝ) / 2) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5) + 1) :=
    Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have key : 9160 / sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [div_le_iff₀ valuation_subring_integral, ← Real.rpow_add_one valuation_subring_integral.ne']
    linarith
  have h_le_inv_t : o ≤ 1 / sc.T := by rw [le_div_iff₀ valuation_subring_integral]; linarith
  have h_aux_2 : 1 / (ϖ : ℝ) ≤ 1 / sc.T := one_div_le_one_div_of_le valuation_subring_integral h_open_condition
  have e1 : (9160 : ℝ) / sc.T = 9160 * (1 / sc.T) := by ring
  have e2 : (100 : ℝ) / ϖ = 100 * (1 / ϖ) := by ring
  have eval_rename_sum_inr_eq_aeval_map : (4000 : ℝ) / ϖ = 4000 * (1 / ϖ) := by ring
  rw [e2, eval_rename_sum_inr_eq_aeval_map]
  rw [e1] at key
  push_cast
  linarith

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem le_monotone_radius {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : approximation_data_field_sieve_construction w Γ}
    {ρ ρ' : ℝ≥0} {δ : ℝ} (h : Le act ξ (approximation_data_field_sieve_construction.scaled_cycle (Γ := Δ) ρ) δ) (hρ : ρ ≤ ρ') :
    Le act ξ (approximation_data_field_sieve_construction.scaled_cycle (Γ := Δ) ρ') δ := by
  have h2 := matrix_word_data.le_monotone_under_add_right h (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := Δ) (ρ' - ρ))
  have he : matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := Δ) ρ) (approximation_data_field_sieve_construction.scaled_cycle (ρ' - ρ)) = approximation_data_field_sieve_construction.scaled_cycle ρ' := by
    apply fiber_eq_of_Y_eq
    funext X
    show ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X ⊞₂ (ρ' - ρ) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X = ρ' • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X
    rw [normed_smul_metric_space.op_smul_add, add_tsub_cancel_of_le hρ]
  rwa [he] at h2

end spectral_character_approximation.Filter
