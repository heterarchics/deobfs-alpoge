module
public import Proofs.galois_field_data_construction
public import Proofs.rational_approximation_sum
public import Proofs.reduction_map_commutes

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem polynomial_upper_bounds_field_galois_approximation {c S T n cartan_matrix_condition : ℝ} (hS : 100 ≤ S) (hc0 : 0 ≤ c) (hc : c ≤ S) (valuation_subring_integral : 0 ≤ T) (hT : T ≤ S ^ 2)
    (quadratic_form_real_part_nonnegativity : 0 ≤ n) (hn : n ≤ S) (hBs : cartan_matrix_condition ≤ n * S) :
    S ≤ S ^ 7 ∧ T + 1 ≤ S ^ 7 ∧ cartan_matrix_condition + n * (70 * c * (T + 2) * Real.log S) ≤ S ^ 7 := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have h_log_nonneg_29 : 0 ≤ Real.log S := Real.log_nonneg hS1
  have nonvanishing_log_representation : Real.log S ≤ S := by
    have := Real.log_le_sub_one_of_pos hS0
    linarith
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by
    calc (10 : ℝ) ^ 4 = 100 ^ 2 := by norm_num
      _ ≤ S ^ 2 := by gcongr
  have h1 : S ≤ S ^ 2 := by nlinarith
  have linear_bound_sq : S ^ 2 ≤ S ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have h_iterate_product_bound_2 : S ^ 3 ≤ S ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have h5 : 0 ≤ S ^ 5 := by positivity
  have h7 : 10 ^ 4 * S ^ 5 ≤ S ^ 7 := by
    rw [show S ^ 7 = S ^ 2 * S ^ 5 by ring]
    exact mul_le_mul_of_nonneg_right h2 h5
  have hK0 : 0 ≤ 70 * c * (T + 2) * Real.log S :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc0) (by linarith)) h_log_nonneg_29
  have reduce_polynomial_identity_to_S : n * (70 * c * (T + 2) * Real.log S) ≤ S * (70 * S * (S ^ 2 + 2) * S) := by
    apply mul_le_mul hn _ hK0 hS0.le
    exact mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)) nonvanishing_log_representation h_log_nonneg_29
      (by positivity)
  have h_rat_expansion : cartan_matrix_condition ≤ S ^ 2 := by
    calc cartan_matrix_condition ≤ n * S := hBs
      _ ≤ S * S := mul_le_mul_of_nonneg_right hn hS0.le
      _ = S ^ 2 := by ring
  have exp_nilpotent_intertiner : S * (70 * S * (S ^ 2 + 2) * S) = 70 * S ^ 5 + 140 * S ^ 3 := by ring
  rw [exp_nilpotent_intertiner] at reduce_polynomial_identity_to_S
  refine ⟨by linarith, by linarith, by linarith⟩

private theorem discriminant_nonneg_field_galois_approximation_3 (w : main_construction_data_additive_combinatorics_sieve L) : 0 ≤ w.supported_by_K_only :=
  le_trans (Nat.cast_nonneg _) w.entropy_admissible.norm_le_total_norm

private theorem reduction_commutes_nnreal_smul (w : main_construction_data_additive_combinatorics_sieve L) (P : Nat.Primes) (c : ℝ≥0) (y : w.W.M.F) :
    w.truncated_composition_in_kernel P (c • y) = c • w.truncated_composition_in_kernel P y := by
  unfold main_construction_data_additive_combinatorics_sieve.truncated_composition_in_kernel
  split_ifs with hP
  · exact reduction_data_field_valuation_galois.proj_smul_x _ c y
  · first
    | exact (normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3 c).symm
    | exact (_root_.smul_zero_eq_zero_normed_cone_structure_3 c).symm

theorem distance_nonpositive (w : main_construction_data_additive_combinatorics_sieve L) (P : Nat.Primes) : dist (w.truncated_composition_in_kernel P 0) 0 ≤ 0 := by
  unfold main_construction_data_additive_combinatorics_sieve.truncated_composition_in_kernel
  split_ifs with hP
  · show p_adic_norm_formula (w.field_map _ 0) ≤ 0
    rw [(masking_structure.map_preserves_lattice_configuration_box_element_3 w.tomasking_structure _ 0).2, norm_zero_normed_cone_structure_3]
  · simp

theorem partial_sum_approximation (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (hω : w.monotone_predicate_le ω) {S δ T : ℝ} (hS : 100 ≤ S)
    (hc : w.supported_by_K_only ≤ S) (hδ : 1 / S ^ 7 ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN : (N : ℝ) ≤ S) (h_power_bound_4 : N * δ ≤ 1)
    {u : ℕ → w.W.M.F} {R B : ℕ → ℝ} (hu : ∀ i < N, w.IsRat (u i) (R i) (B i)) (hR : ∀ i < N, R i ≤ S)
    (hB : ∀ i < N, B i ≤ S) (hT : ∑ i ∈ Finset.range N, R i ≤ T) (iterated_tower_bounds_3 : T ≤ S ^ 2) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∀ j ≤ N, ∃ y, w.IsRat y (∑ i ∈ Finset.range j, R i + j * δ)
        (∑ i ∈ Finset.range j, B i + j * (70 * w.supported_by_K_only * (T + 2) * Real.log S)) ∧
      dist y (probabilistic_independence_bounds.average_in_convex_set u j) ≤ j * δ ∧
      ω.weight_exception_sum_bound (j * δ) fun P => dist (w.truncated_composition_in_kernel P y) (probabilistic_independence_bounds.average_in_convex_set (fun i => w.truncated_composition_in_kernel P (u i)) j) ≤ j * δ := by
  have hS0 : 0 < S := by linarith
  have h_delta_nonneg_3 : 0 ≤ δ := le_trans (by positivity) hδ
  have hc0 := discriminant_nonneg_field_galois_approximation_3 w
  have r_nonneg : ∀ i < N, 0 ≤ R i := fun i hi => (hu i hi).range.power_six_bound w.W.mass
  have valuation_subring_integral : 0 ≤ T := le_trans (Finset.sum_nonneg fun i hi => r_nonneg i (Finset.mem_range.1 hi)) hT
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using Ext.IsRat.integrable_zero_2 (h := w.toExt)
    · simp [probabilistic_independence_bounds.average_in_convex_set]
    · simpa [probabilistic_independence_bounds.average_in_convex_set] using
        prime_weight_structure.zero_of_all ω (Q := fun P => dist (w.truncated_composition_in_kernel P 0) 0 ≤ 0) fun P _ => distance_nonpositive w P
  | succ j ih =>
    intro hj
    obtain ⟨v, boolean_component_weight, hd, hm⟩ := ih (by omega)
    have h_power_eq_2 : j < N := by omega
    have h_mem_filter_10 : (j : ℝ) ≤ S := le_trans (by exact_mod_cast h_power_eq_2.le) hN
    have h_boundedness : (j : ℝ) * δ ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ j).trans hj) h_delta_nonneg_3) h_power_bound_4
    have hsub : ∑ i ∈ Finset.range (j + 1), R i ≤ T :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
        fun i hi _ => r_nonneg i (Finset.mem_range.1 hi)) hT
    rw [Finset.sum_range_succ] at hsub
    have h_applied_13 := r_nonneg j h_power_eq_2
    have hBs : ∑ i ∈ Finset.range j, B i ≤ j * S := by
      have := Finset.sum_le_sum fun i (hi : i ∈ Finset.range j) => hB i ((Finset.mem_range.1 hi).trans h_power_eq_2)
      simpa using this
    obtain ⟨main_implication_13, analytic_approx_3, h_lin_form_bound⟩ := polynomial_upper_bounds_field_galois_approximation hS hc0 hc valuation_subring_integral iterated_tower_bounds_3 (Nat.cast_nonneg j) h_mem_filter_10 hBs
    have sum_abs_nonneg : 0 ≤ ∑ i ∈ Finset.range j, R i :=
      Finset.sum_nonneg fun i hi => r_nonneg i ((Finset.mem_range.1 hi).trans h_power_eq_2)
    obtain ⟨v', hv', hd', hm'⟩ := rational_approximation_sum_existence w ω hω (S := S ^ 7) (δ := δ) (by linarith) (by linarith) hδ hδ₁
      (R := ∑ i ∈ Finset.range j, R i + j * δ) (R' := R j)
      (B := ∑ i ∈ Finset.range j, B i + j * (70 * w.supported_by_K_only * (T + 2) * Real.log S)) (B' := B j)
      (by linarith) (by linarith [hR j h_power_eq_2]) h_lin_form_bound (by linarith [hB j h_power_eq_2]) (by calc (S ^ 7) ^ 10 = S ^ 70 := by ring
          _ ≤ ω.Λ := hΛ)
      boolean_component_weight (hu j h_power_eq_2)
    refine ⟨v', hv'.mono ?_ ?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ]; push_cast; linarith
    · rw [Finset.sum_range_succ, Real.log_pow]; push_cast
      have h_log_nonneg_29 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hX : ∑ i ∈ Finset.range j, R i + j * δ + R j + 1 ≤ T + 2 := by linarith
      have : 10 * w.supported_by_K_only * (∑ i ∈ Finset.range j, R i + j * δ + R j + 1) * (7 * Real.log S) ≤
          70 * w.supported_by_K_only * (T + 2) * Real.log S := by
        calc 10 * w.supported_by_K_only * (∑ i ∈ Finset.range j, R i + j * δ + R j + 1) * (7 * Real.log S)
            = (70 * w.supported_by_K_only * Real.log S) * (∑ i ∈ Finset.range j, R i + j * δ + R j + 1) := by ring
          _ ≤ (70 * w.supported_by_K_only * Real.log S) * (T + 2) :=
            mul_le_mul_of_nonneg_left hX (mul_nonneg (mul_nonneg (by norm_num) hc0) h_log_nonneg_29)
          _ = 70 * w.supported_by_K_only * (T + 2) * Real.log S := by ring
      linarith
    · calc dist v' (probabilistic_independence_bounds.average_in_convex_set u (j + 1)) ≤ dist v' (v ⊞₂ u j) + dist (v ⊞₂ u j) (probabilistic_independence_bounds.average_in_convex_set u j ⊞₂ u j) :=
            dist_triangle _ _ _
        _ ≤ δ + (dist v (probabilistic_independence_bounds.average_in_convex_set u j) + dist (u j) (u j)) := add_le_add hd' (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _)
        _ ≤ ((j + 1 : ℕ) : ℝ) * δ := by push_cast; simp only [dist_self]; linarith
    · refine prime_weight_structure.weight_exception_sum_bound.mono ω (prime_weight_structure.weight_exception_sum_bound.tower_le_prod ω hm hm') (by push_cast; linarith) ?_
      intro P _ hP
      calc dist (w.truncated_composition_in_kernel P v') (probabilistic_independence_bounds.average_in_convex_set (fun i => w.truncated_composition_in_kernel P (u i)) (j + 1))
          ≤ dist (w.truncated_composition_in_kernel P v') (w.truncated_composition_in_kernel P v ⊞₂ w.truncated_composition_in_kernel P (u j)) +
            dist (w.truncated_composition_in_kernel P v ⊞₂ w.truncated_composition_in_kernel P (u j)) (probabilistic_independence_bounds.average_in_convex_set (fun i => w.truncated_composition_in_kernel P (u i)) j ⊞₂ w.truncated_composition_in_kernel P (u j)) :=
            dist_triangle _ _ _
        _ ≤ δ + (dist (w.truncated_composition_in_kernel P v) (probabilistic_independence_bounds.average_in_convex_set (fun i => w.truncated_composition_in_kernel P (u i)) j) +
            dist (w.truncated_composition_in_kernel P (u j)) (w.truncated_composition_in_kernel P (u j))) := add_le_add hP.2.1 (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _)
        _ ≤ ((j + 1 : ℕ) : ℝ) * δ := by push_cast; simp only [dist_self]; linarith [hP.1]

theorem list_sum_approximation (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (hω : w.monotone_predicate_le ω) {S δ T : ℝ} (hS : 100 ≤ S) (hc : w.supported_by_K_only ≤ S)
    (hδ : 1 / S ^ 7 ≤ δ) (hδ₁ : δ ≤ 1) {σ : Type} {u : σ → w.W.M.F} {R B : σ → ℝ} (iterated_tower_bounds_3 : T ≤ S ^ 2)
    (hΛ : S ^ 70 ≤ ω.Λ) :
    ∀ l : List σ, (l.length : ℝ) ≤ S → (l.length : ℝ) * δ ≤ 1 →
      (∀ i ∈ l, w.IsRat (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S) → (l.map R).sum ≤ T →
      ∃ y, w.IsRat y ((l.map R).sum + l.length * δ)
          ((l.map B).sum + l.length * (70 * w.supported_by_K_only * (T + 2) * Real.log S)) ∧
        dist y ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * δ ∧
        ω.weight_exception_sum_bound (l.length * δ) fun P =>
          dist (w.truncated_composition_in_kernel P y) ((l.map fun i => w.truncated_composition_in_kernel P (u i)).foldr (· ⊞₂ ·) 0) ≤ l.length * δ := by
  have hS0 : 0 < S := by linarith
  have h_delta_nonneg_3 : 0 ≤ δ := le_trans (by positivity) hδ
  have hc0 := discriminant_nonneg_field_galois_approximation_3 w
  intro l
  induction l with
  | nil =>
    intro _ _ _ _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using Ext.IsRat.integrable_zero_2 (h := w.toExt)
    · simp
    · simpa using
        prime_weight_structure.zero_of_all ω (Q := fun P => dist (w.truncated_composition_in_kernel P 0) 0 ≤ 0) fun P _ => distance_nonpositive w P
  | cons a l ih =>
    intro hlen log_le_sub_one hl hsum
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.foldr_cons] at hlen log_le_sub_one hsum ⊢
    push_cast at hlen log_le_sub_one ⊢
    obtain ⟨hua, h_main_apply, h_sq_eq⟩ := hl a (List.mem_cons_self ..)
    have h_radius_nonneg : 0 ≤ R a := hua.range.power_six_bound w.W.mass
    have hl' : ∀ i ∈ l, w.IsRat (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S := fun i hi => hl i (List.mem_cons_of_mem a hi)
    have h_length_le_s : (l.length : ℝ) ≤ S := by linarith
    have length_delta_bound : (l.length : ℝ) * δ ≤ 1 := by nlinarith
    obtain ⟨v, boolean_component_weight, hd, hm⟩ := ih h_length_le_s length_delta_bound hl' (by linarith)
    have cons_inj_pair : 0 ≤ (l.map R).sum := List.sum_nonneg fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact (hl' i hi).1.range.power_six_bound w.W.mass
    have valuation_subring_integral : 0 ≤ T := by linarith
    have hBs : (l.map B).sum ≤ l.length * S := by
      have := List.sum_le_card_nsmul (l.map B) S fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        exact (hl' i hi).2.2
      simpa using this
    obtain ⟨main_implication_13, analytic_approx_3, h_lin_form_bound⟩ := polynomial_upper_bounds_field_galois_approximation hS hc0 hc valuation_subring_integral iterated_tower_bounds_3 (Nat.cast_nonneg _) h_length_le_s hBs
    have val_alg_map_ne_zero : 0 ≤ (l.map R).sum + l.length * δ := boolean_component_weight.range.power_six_bound w.W.mass
    obtain ⟨v', hv', hd', hm'⟩ := rational_approximation_sum_existence w ω hω (S := S ^ 7) (δ := δ) (by linarith) (by linarith) hδ hδ₁
      (R := R a) (R' := (l.map R).sum + l.length * δ) (B := B a)
      (B' := (l.map B).sum + l.length * (70 * w.supported_by_K_only * (T + 2) * Real.log S))
      (by linarith) (by nlinarith) (by linarith) h_lin_form_bound
      (by calc (S ^ 7) ^ 10 = S ^ 70 := by ring
          _ ≤ ω.Λ := hΛ) hua boolean_component_weight
    refine ⟨v', hv'.mono ?_ ?_, ?_, ?_⟩
    · linarith
    · rw [Real.log_pow]; push_cast
      have h_log_nonneg_29 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hX : R a + ((l.map R).sum + l.length * δ) + 1 ≤ T + 2 := by nlinarith
      have : 10 * w.supported_by_K_only * (R a + ((l.map R).sum + l.length * δ) + 1) * (7 * Real.log S) ≤
          70 * w.supported_by_K_only * (T + 2) * Real.log S := by
        calc 10 * w.supported_by_K_only * (R a + ((l.map R).sum + l.length * δ) + 1) * (7 * Real.log S)
            = (70 * w.supported_by_K_only * Real.log S) * (R a + ((l.map R).sum + l.length * δ) + 1) := by ring
          _ ≤ (70 * w.supported_by_K_only * Real.log S) * (T + 2) :=
            mul_le_mul_of_nonneg_left hX (mul_nonneg (mul_nonneg (by norm_num) hc0) h_log_nonneg_29)
          _ = 70 * w.supported_by_K_only * (T + 2) * Real.log S := by ring
      linarith
    · calc dist v' (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)
          ≤ dist v' (u a ⊞₂ v) + dist (u a ⊞₂ v) (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
        _ ≤ δ + (dist (u a) (u a) + dist v ((l.map u).foldr (· ⊞₂ ·) 0)) := add_le_add hd' (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _)
        _ ≤ (l.length + 1) * δ := by simp only [dist_self]; linarith
    · refine prime_weight_structure.weight_exception_sum_bound.mono ω (prime_weight_structure.weight_exception_sum_bound.tower_le_prod ω hm hm') (by linarith) ?_
      intro P _ hP
      calc dist (w.truncated_composition_in_kernel P v') (w.truncated_composition_in_kernel P (u a) ⊞₂ (l.map fun i => w.truncated_composition_in_kernel P (u i)).foldr (· ⊞₂ ·) 0)
          ≤ dist (w.truncated_composition_in_kernel P v') (w.truncated_composition_in_kernel P (u a) ⊞₂ w.truncated_composition_in_kernel P v) +
            dist (w.truncated_composition_in_kernel P (u a) ⊞₂ w.truncated_composition_in_kernel P v)
              (w.truncated_composition_in_kernel P (u a) ⊞₂ (l.map fun i => w.truncated_composition_in_kernel P (u i)).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
        _ ≤ δ + (dist (w.truncated_composition_in_kernel P (u a)) (w.truncated_composition_in_kernel P (u a)) +
            dist (w.truncated_composition_in_kernel P v) ((l.map fun i => w.truncated_composition_in_kernel P (u i)).foldr (· ⊞₂ ·) 0)) :=
            add_le_add hP.2.1 (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _)
        _ ≤ (l.length + 1) * δ := by simp only [dist_self]; linarith [hP.1]

theorem single_step_approximation (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (hω : w.monotone_predicate_le ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.supported_by_K_only ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN : (N : ℝ) ≤ S)
    {u : ℕ → w.W.M.F} {R B : ℕ → ℝ} (hu : ∀ i < N, w.IsRat (u i) (R i) (B i)) (hR : ∀ i < N, R i ≤ S)
    (hB : ∀ i < N, B i ≤ S) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ y, w.IsRat y (∑ i ∈ Finset.range N, R i + δ)
        (∑ i ∈ Finset.range N, B i + 200 * w.supported_by_K_only * N * (∑ i ∈ Finset.range N, R i + 1) * Real.log S) ∧
      dist y (probabilistic_independence_bounds.average_in_convex_set u N) ≤ δ ∧
      ω.weight_exception_sum_bound δ fun P => dist (w.truncated_composition_in_kernel P y) (probabilistic_independence_bounds.average_in_convex_set (fun i => w.truncated_composition_in_kernel P (u i)) N) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have h_delta_nonneg_3 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hc0 := discriminant_nonneg_field_galois_approximation_3 w
  have r_nonneg : ∀ i < N, 0 ≤ R i := fun i hi => (hu i hi).range.power_six_bound w.W.mass
  have hTS : ∑ i ∈ Finset.range N, R i ≤ S ^ 2 := by
    calc ∑ i ∈ Finset.range N, R i ≤ ∑ _i ∈ Finset.range N, S :=
          Finset.sum_le_sum fun i hi => hR i (Finset.mem_range.1 hi)
      _ = N * S := by simp
      _ ≤ S * S := mul_le_mul_of_nonneg_right hN hS0.le
      _ = S ^ 2 := by ring
  have h_log_nonneg_29 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_pair_data : 1 / S ^ 7 ≤ 1 / S ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  rcases Nat.eq_zero_or_pos N with valuation_bound_submodule_2 | valuation_bound_submodule_2
  · subst valuation_bound_submodule_2
    refine ⟨0, (Ext.IsRat.integrable_zero_2 (h := w.toExt)).mono (by simp; linarith) (by simp),
      by simp [probabilistic_independence_bounds.average_in_convex_set]; linarith, ?_⟩
    exact prime_weight_structure.weight_exception_sum_bound.mono ω
      (prime_weight_structure.zero_of_all ω (Q := fun P => dist (w.truncated_composition_in_kernel P 0) 0 ≤ 0) fun P _ => distance_nonpositive w P) h_delta_nonneg_3.le
      fun P _ h => show dist (w.truncated_composition_in_kernel P 0) 0 ≤ δ by linarith
  · have h_pos_n : (0 : ℝ) < N := by exact_mod_cast valuation_bound_submodule_2
    have h_delta_bound_6 : 1 / S ^ 7 ≤ δ / N := by
      calc 1 / S ^ 7 ≤ 1 / S ^ 2 :=   h_pair_data
        _ = (1 / S) / S := by ring
        _ ≤ δ / N := div_le_div₀ h_delta_nonneg_3.le hδ h_pos_n hN
    have delta_div_n_le_one : δ / N ≤ 1 := le_trans (div_le_self h_delta_nonneg_3.le (Nat.one_le_cast.2 valuation_bound_submodule_2)) hδ₁
    have h_power_bound_4 : (N : ℝ) * (δ / N) = δ := by field_simp
    obtain ⟨v, boolean_component_weight, hd, hm⟩ := partial_sum_approximation w ω hω hS hc h_delta_bound_6 delta_div_n_le_one hN (by rw [h_power_bound_4]; exact hδ₁) hu hR
      hB le_rfl hTS hΛ N le_rfl
    rw [h_power_bound_4] at hd hm
    refine ⟨v, boolean_component_weight.mono (by rw [h_power_bound_4]) ?_, hd, hm⟩
    have sum_abs_nonneg : 0 ≤ ∑ i ∈ Finset.range N, R i := Finset.sum_nonneg fun i hi => r_nonneg i (Finset.mem_range.1 hi)
    have h1 : 70 * w.supported_by_K_only * (∑ i ∈ Finset.range N, R i + 2) ≤ 200 * w.supported_by_K_only * (∑ i ∈ Finset.range N, R i + 1) := by
      nlinarith [mul_nonneg hc0 sum_abs_nonneg]
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg h_pos_n.le h_log_nonneg_29)
    nlinarith

theorem rat_approx_finite_set (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (hω : w.monotone_predicate_le ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.supported_by_K_only ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {σ : Type} (s : Finset σ)
    (hs : (s.card : ℝ) ≤ S) {u : σ → w.W.M.F} {R B : σ → ℝ} (hu : ∀ i ∈ s, w.IsRat (u i) (R i) (B i))
    (hR : ∀ i ∈ s, R i ≤ S) (hB : ∀ i ∈ s, B i ≤ S) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ y, w.IsRat y (∑ i ∈ s, R i + δ) (∑ i ∈ s, B i + 200 * w.supported_by_K_only * s.card * (∑ i ∈ s, R i + 1) * Real.log S) ∧
      dist y (span_of_finset_pairwise s u) ≤ δ ∧ ω.weight_exception_sum_bound δ fun P => dist (w.truncated_composition_in_kernel P y) (span_of_finset_pairwise s fun i => w.truncated_composition_in_kernel P (u i)) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have h_delta_nonneg_3 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hc0 := discriminant_nonneg_field_galois_approximation_3 w
  have r_nonneg : ∀ i ∈ s, 0 ≤ R i := fun i hi => (hu i hi).range.power_six_bound w.W.mass
  have hTS : ∑ i ∈ s, R i ≤ S ^ 2 := by
    calc ∑ i ∈ s, R i ≤ ∑ _i ∈ s, S := Finset.sum_le_sum hR
      _ = s.card * S := by simp
      _ ≤ S * S := mul_le_mul_of_nonneg_right hs hS0.le
      _ = S ^ 2 := by ring
  have h_log_nonneg_29 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_pair_data : 1 / S ^ 7 ≤ 1 / S ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hl : ∀ i ∈ s.toList, w.IsRat (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S := fun i hi => by
    rw [Finset.mem_toList] at hi
    exact ⟨hu i hi, hR i hi, hB i hi⟩
  have h_rs_bound : (s.toList.map R).sum = ∑ i ∈ s, R i := Finset.sum_map_toList s R
  have hsB : (s.toList.map B).sum = ∑ i ∈ s, B i := Finset.sum_map_toList s B
  have hlen : s.toList.length = s.card := Finset.length_toList s
  rcases Nat.eq_zero_or_pos s.card with hs0 | hs0
  · have orthogonal_bracket_yields_scalar : s = ∅ := Finset.card_eq_zero.1 hs0
    subst orthogonal_bracket_yields_scalar
    refine ⟨0, (Ext.IsRat.integrable_zero_2 (h := w.toExt)).mono (by simp; linarith) (by simp),
      by simp [probabilistic_independence_bounds.span_of_finset_pairwise]; linarith, ?_⟩
    exact prime_weight_structure.weight_exception_sum_bound.mono ω
      (prime_weight_structure.zero_of_all ω (Q := fun P => dist (w.truncated_composition_in_kernel P 0) 0 ≤ 0) fun P _ => distance_nonpositive w P) h_delta_nonneg_3.le
      fun P _ h => by simpa [probabilistic_independence_bounds.span_of_finset_pairwise] using h.trans h_delta_nonneg_3.le
  · have h_pos_n : (0 : ℝ) < s.card := by exact_mod_cast hs0
    have h_delta_bound_6 : 1 / S ^ 7 ≤ δ / s.card := by
      calc 1 / S ^ 7 ≤ 1 / S ^ 2 := h_pair_data
        _ = (1 / S) / S := by ring
        _ ≤ δ / s.card := div_le_div₀ h_delta_nonneg_3.le hδ h_pos_n hs
    have delta_div_n_le_one : δ / s.card ≤ 1 := le_trans (div_le_self h_delta_nonneg_3.le (Nat.one_le_cast.2 hs0)) hδ₁
    have h_power_bound_4 : (s.card : ℝ) * (δ / s.card) = δ := by field_simp
    obtain ⟨v, boolean_component_weight, hd, hm⟩ := list_sum_approximation w ω hω (u := u) (R := R) (B := B) hS hc h_delta_bound_6 delta_div_n_le_one hTS hΛ s.toList
      (by rw [hlen]; exact hs) (by rw [hlen, h_power_bound_4]; exact hδ₁) hl (by rw [h_rs_bound])
    rw [hlen, h_power_bound_4, h_rs_bound, hsB] at boolean_component_weight
    rw [hlen, h_power_bound_4] at hd hm
    refine ⟨v, boolean_component_weight.mono le_rfl ?_, hd, hm⟩
    have sum_abs_nonneg : 0 ≤ ∑ i ∈ s, R i := Finset.sum_nonneg r_nonneg
    have h1 : 70 * w.supported_by_K_only * (∑ i ∈ s, R i + 2) ≤ 200 * w.supported_by_K_only * (∑ i ∈ s, R i + 1) := by
      nlinarith [mul_nonneg hc0 sum_abs_nonneg]
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg h_pos_n.le h_log_nonneg_29)
    nlinarith

theorem rat_approx_nat_sequence (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (hω : w.monotone_predicate_le ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.supported_by_K_only ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN₀ : 0 < N) (hN : (N : ℝ) ≤ S)
    {u : ℕ → w.W.M.F} {R B : ℝ} (hu : ∀ i < N, w.IsRat (u i) R B) (hR : R ≤ S) (hB : B ≤ S)
    (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ y, w.IsRat y (R + δ) (B + 200 * w.supported_by_K_only * N * (R + 1) * Real.log S) ∧ dist y (probabilistic_independence_bounds.scaled_partial_sum_probabilistic_independence_bounds_3 u N) ≤ δ ∧
      ω.weight_exception_sum_bound δ fun P => dist (w.truncated_composition_in_kernel P y) (probabilistic_independence_bounds.scaled_partial_sum_probabilistic_independence_bounds_3 (fun i => w.truncated_composition_in_kernel P (u i)) N) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have h_delta_nonneg_3 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have h_log_nonneg_29 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hc0 := discriminant_nonneg_field_galois_approximation_3 w
  have h_pos_n : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN₀
  have r_nonneg : 0 ≤ R := (hu 0 hN₀).range.power_six_bound w.W.mass
  obtain ⟨v, boolean_component_weight, hd, hm⟩ := single_step_approximation w ω hω (R := fun _ => R) (B := fun _ => B) hS hc hδ hδ₁ hN hu
    (fun _ _ => hR) (fun _ _ => hB) hΛ
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at boolean_component_weight
  set c : ℝ≥0 := (N : ℝ≥0)⁻¹ with hc'
  have hcR : (c : ℝ) = (N : ℝ)⁻¹ := by rw [hc', NNReal.coe_inv, NNReal.coe_natCast]
  have hc1 : (c : ℝ) ≤ 1 := by rw [hcR]; exact inv_le_one_of_one_le₀ hN1
  have h_const_rank : (0 : ℝ) ≤ c := c.2
  refine ⟨c • v, (boolean_component_weight.smul c).mono ?_ ?_, ?_, ?_⟩
  · rw [hcR]
    have : (N : ℝ)⁻¹ * (N * R + δ) = R + δ / N := by field_simp
    rw [this]
    linarith [div_le_self h_delta_nonneg_3.le hN1]
  · rw [hcR]
    have : (N : ℝ)⁻¹ * (N * B + 200 * w.supported_by_K_only * N * (N * R + 1) * Real.log S) =
        B + 200 * w.supported_by_K_only * (N * R + 1) * Real.log S := by field_simp
    rw [this]
    have h1 : (N : ℝ) * R + 1 ≤ N * (R + 1) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 200 * w.supported_by_K_only * Real.log S)
    nlinarith
  · show dist (c • v) (c • probabilistic_independence_bounds.average_in_convex_set u N) ≤ δ
    rw [normed_smul_metric_space.dist_smul_nnreal]
    nlinarith [dist_nonneg (x := v) (y := probabilistic_independence_bounds.average_in_convex_set u N)]
  · refine prime_weight_structure.weight_exception_sum_bound.mono ω hm le_rfl fun P _ hP => ?_
    show dist (w.truncated_composition_in_kernel P (c • v)) (c • probabilistic_independence_bounds.average_in_convex_set (fun i => w.truncated_composition_in_kernel P (u i)) N) ≤ δ
    rw [reduction_commutes_nnreal_smul, normed_smul_metric_space.dist_smul_nnreal]
    nlinarith [dist_nonneg (x := w.truncated_composition_in_kernel P v) (y := probabilistic_independence_bounds.average_in_convex_set (fun i => w.truncated_composition_in_kernel P (u i)) N)]

end additive_combinatorics_sieve.Field.field_galois_approximation
