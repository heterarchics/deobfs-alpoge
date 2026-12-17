module
public import Proofs.combined_jacobian_sieve
public import Proofs.field_sieve_scaling
public import Proofs.covering_contraction_bounds
public import Proofs.trivial_element_convolution

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.concentration_distance_and_product_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

private theorem foldr_op_add_dist_bound {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {ι : Type}
    (a b : ι → X) (f : ι → ℝ) (c : ℝ) :
    ∀ l : List ι, (∀ i ∈ l, dist (a i) (b i) ≤ f i + c) →
      dist ((l.map a).foldr (· ⊞₂ ·) 0) ((l.map b).foldr (· ⊞₂ ·) 0) ≤ (l.map f).sum + l.length * c := by
  intro l
  induction l with
  | nil =>
    intro _
    simp
  | cons i l ih =>
    intro hl
    rw [List.map_cons, List.map_cons, List.foldr_cons, List.foldr_cons, List.map_cons, List.sum_cons,
      List.length_cons]
    have h1 := hl i List.mem_cons_self
    have h2 := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
    refine (entropy_decomposition_determinant.normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_
    push_cast
    linarith

theorem concentration_and_distance_bound {ι : Type} (l : List ι) {N : ℕ} (hl : l.length ≤ N) (hN : 1 ≤ N)
    (x : ι → w.W.M.F) (f : ι → ℝ) (ω : prime_weight_structure) (hω : w.monotone_predicate_le ω) {R₀ B₀ e₀ e₁ S : ℝ}
    (hx0 : ∀ i ∈ l, (x i).step_mean = 0) (hx : ∀ i ∈ l, w.approximation_sequence (x i) R₀ B₀ (f i))
    (hR₀ : 1 ≤ R₀) (hB₀ : 0 ≤ B₀) (he₀ : 0 < e₀) (h_one_le_half_div : e₀ ≤ 1) (he₁ : 0 < e₁) (hS : S = N * (R₀ + 2))
    (hΛ : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * B₀ + w.supported_by_K_only * N * S * Real.log (2 * S / e₀))) /
      e₁ ^ 3 ≤ ω.Λ) :
    w.approximation_sequence ((l.map x).foldr (· ⊞₂ ·) 0) (2 * S) (N * B₀ + w.supported_by_K_only * N * S * Real.log (2 * S / e₀))
        ((l.map f).sum + 20 * N * e₀) ∧
      ω.weight_exception_sum_bound e₁ fun P => dist (w.truncated_composition_in_kernel P ((l.map x).foldr (· ⊞₂ ·) 0))
        ((l.map fun i => w.truncated_composition_in_kernel P (x i)).foldr (· ⊞₂ ·) 0) ≤ 2 * (l.map f).sum + 20 * N * e₀ + e₁ := by
  classical
  obtain ⟨K, h_k_def_2⟩ : ∃ K : ℝ, K = e₁ ^ 2 / (8 * S * N ^ 2) := ⟨_, rfl⟩
  set H := (N : ℝ) * B₀ + w.supported_by_K_only * N * S * Real.log (2 * S / e₀) with h_height_def
  set m := w.supported_by_K_only * S * Real.log (2 * S / e₀) with h_m_def_2
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_ge_one
  have h_supported_by_k_2 : (1 : ℝ) ≤ w.supported_by_K_only := moller_column_decomposition.trans w.card_D_le_bound
  have valuation_bound_submodule_2 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_pos_n : (0 : ℝ) < N := by linarith
  have det_diophantine : 3 * (N : ℝ) ≤ S := by rw [hS]; nlinarith
  have hS0 : 0 < S := by linarith
  have h_e0_le_s : e₀ ≤ S := by linarith
  have hR₁ : 0 ≤ R₀ + 2 * e₀ := by linarith
  have h_reduction_bound : (N : ℝ) * (R₀ + 2 * e₀) ≤ S := by
    rw [hS]; exact mul_le_mul_of_nonneg_left (by linarith) h_pos_n.le
  have z_sub_x_ne_zero : 0 < 8 * S * (N : ℝ) ^ 2 := mul_pos (mul_pos (by norm_num) hS0) (pow_pos h_pos_n 2)
  have hK : 0 < K := by rw [h_k_def_2]; exact div_pos (pow_pos he₁ 2) z_sub_x_ne_zero
  have hm0 : 0 ≤ m := mul_nonneg (mul_nonneg (by linarith) hS0.le)
    (Real.log_nonneg ((le_div_iff₀ he₀).2 (by linarith)))
  have h_alg_indep_apply : 0 ≤ H := by
    have : (N : ℝ) * m = w.supported_by_K_only * N * S * Real.log (2 * S / e₀) := by rw [h_m_def_2]; ring
    rw [h_height_def]; nlinarith
  have hex : ∀ i, ∃ y : w.W.M.F, i ∈ l → (w.finite_step_range_condition y ∧ step_function_is_staircase y e₀ (R₀ + 2 * e₀) ∧ w.conductor_sum y ≤ B₀ ∧
      |y.step_mean| ≤ 2 * e₀ ∧ dist y (x i) ≤ f i + 2 * e₀) := by
    intro i
    by_cases hi : i ∈ l
    · obtain ⟨y, h1, h2, h3, h4, h5⟩ := w.exists_nearby_approximation (hx i hi) he₀
      exact ⟨y, fun _ => ⟨h1, h2, h3, h5, h4⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose z hz using hex
  have hcard : (l.length : ℝ) ≤ N := by exact_mod_cast hl
  have hlen0 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  have hle : (l.length : ℝ) * e₀ ≤ N * e₀ := mul_le_mul_of_nonneg_right hcard he₀.le
  have hNe : (0 : ℝ) ≤ N * e₀ := mul_nonneg h_pos_n.le he₀.le
  obtain ⟨threshold_bound_height_bound_thue_siegel, def_height_bounds_and_constructions_5, analytic_box_measure_dynamics, imaginary_part_det_2, -, imaginary_part_bound_2⟩ := w.sum_of_elements_bound ω hω z z (H := H) (K := K)
    (m := m) (B₀ := B₀) (e₀ := e₀) he₀ h_e0_le_s hR₁ h_reduction_bound hK rfl (le_of_eq (by rw [h_height_def, h_m_def_2]; ring)) l hl
    fun i hi => ⟨(hz i hi).1, (hz i hi).2.1, (hz i hi).2.2.1, (hz i hi).2.2.2.1, by
      rw [dist_self]; linarith⟩
  have h_subset_5 : dist ((l.map z).foldr (· ⊞₂ ·) 0) ((l.map x).foldr (· ⊞₂ ·) 0) ≤
      (l.map f).sum + l.length * (2 * e₀) :=
    foldr_op_add_dist_bound z x f (2 * e₀) l fun i hi => (hz i hi).2.2.2.2
  refine ⟨⟨((l.map z).foldr (· ⊞₂ ·) 0).is_rat_of, ?_, ?_⟩, ?_⟩
  · have hr : step_function_threshold_probabilistic_independence_bounds ((l.map z).foldr (· ⊞₂ ·) 0) (l.length * (R₀ + 2 * e₀)) := by
      unfold step_function_is_staircase at def_height_bounds_and_constructions_5
      unfold step_function_threshold_probabilistic_independence_bounds
      exact ⟨def_height_bounds_and_constructions_5.2.1, def_height_bounds_and_constructions_5.2.2⟩
    refine (Ext.IsRat.is_rat_of threshold_bound_height_bound_thue_siegel hr).mono ?_ ?_
    · have h1 : (l.length : ℝ) * (R₀ + 2 * e₀) ≤ S :=
        le_trans (mul_le_mul_of_nonneg_right hcard hR₁) h_reduction_bound
      have h2 : (l.length : ℝ) * (2 * e₀) ≤ S := by nlinarith
      linarith
    · calc _ ≤ (l.length : ℝ) * (B₀ + m) := analytic_box_measure_dynamics
        _ ≤ N * (B₀ + m) := mul_le_mul_of_nonneg_right hcard (by linarith)
        _ = H := by rw [h_height_def, h_m_def_2]; ring
  · calc _ ≤ dist ((l.map z).foldr (· ⊞₂ ·) 0).is_rat_of ((l.map z).foldr (· ⊞₂ ·) 0) +
          dist ((l.map z).foldr (· ⊞₂ ·) 0) ((l.map x).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
      _ ≤ l.length * (2 * e₀) + ((l.map f).sum + l.length * (2 * e₀)) := by
          refine add_le_add ?_ h_subset_5
          have top_val_eq : entropy_decomposition_determinant.lift_sum_formula (w.W.M.Sub Unit) = 1 := by rw [finite_strict_complete_distance.val_eq_M_val]; exact w.W.mass
          rw [symmetry_extension.dist_eq_abs_val top_val_eq]
          exact imaginary_part_det_2
      _ ≤ (l.map f).sum + 20 * N * e₀ := by nlinarith
  · have half_pow_sq : √(8 * S * K) = e₁ / N := by
      rw [h_k_def_2, show 8 * S * (e₁ ^ 2 / (8 * S * N ^ 2)) = (e₁ / N) ^ 2 by
        field_simp [hS0.ne', h_pos_n.ne']]
      exact Real.sqrt_sq (div_pos he₁ h_pos_n).le
    have key := (div_le_iff₀ (pow_pos he₁ 3)).1 hΛ
    have h_log_cubed_eq_3 : (l.length : ℝ) * ((Fintype.card w.D : ℝ) * H / (K * ω.Λ)) ≤ e₁ := by
      have h_compact : 0 < K * ω.Λ := mul_pos hK ω.h_lambda_positive
      refine le_trans (mul_le_mul_of_nonneg_right hcard
        (div_nonneg (mul_nonneg (by linarith) h_alg_indep_apply) h_compact.le)) ?_
      rw [← mul_div_assoc, div_le_iff₀ h_compact, h_k_def_2,
        show e₁ * (e₁ ^ 2 / (8 * S * N ^ 2) * ω.Λ) = e₁ ^ 3 * ω.Λ / (8 * S * N ^ 2) by ring, le_div_iff₀ z_sub_x_ne_zero]
      have : (N : ℝ) * ((Fintype.card w.D : ℝ) * H) * (8 * S * N ^ 2) =
          (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * H) := by ring
      rw [this]
      linarith
    refine prime_weight_structure.weight_exception_sum_bound.mono ω imaginary_part_bound_2 h_log_cubed_eq_3 fun P _ hP => ?_
    have h1 : dist (w.truncated_composition_in_kernel P ((l.map x).foldr (· ⊞₂ ·) 0)) (w.truncated_composition_in_kernel P ((l.map z).foldr (· ⊞₂ ·) 0)) ≤
        (l.map f).sum + l.length * (2 * e₀) := by
      refine (w.dist_bound_via_local_conditions P _ _).trans ?_
      rw [dist_comm]
      exact h_subset_5
    have h3 : dist ((l.map fun i => w.truncated_composition_in_kernel P (z i)).foldr (· ⊞₂ ·) 0)
        ((l.map fun i => w.truncated_composition_in_kernel P (x i)).foldr (· ⊞₂ ·) 0) ≤ (l.map f).sum + l.length * (2 * e₀) :=
      foldr_op_add_dist_bound (fun i => w.truncated_composition_in_kernel P (z i)) (fun i => w.truncated_composition_in_kernel P (x i)) f (2 * e₀) l
        fun i hi => (w.dist_bound_via_local_conditions P _ _).trans (hz i hi).2.2.2.2
    have h4 : (l.length : ℝ) * (e₁ / N) ≤ e₁ := by
      calc (l.length : ℝ) * (e₁ / N) ≤ N * (e₁ / N) :=
            mul_le_mul_of_nonneg_right hcard (div_pos he₁ h_pos_n).le
        _ = e₁ := by field_simp
    rw [half_pow_sq] at hP
    calc _ ≤ _ := dist_triangle4 _ (w.truncated_composition_in_kernel P ((l.map z).foldr (· ⊞₂ ·) 0))
          ((l.map fun i => w.truncated_composition_in_kernel P (z i)).foldr (· ⊞₂ ·) 0) _
      _ ≤ ((l.map f).sum + l.length * (2 * e₀)) + l.length * (e₁ / N) +
          ((l.map f).sum + l.length * (2 * e₀)) := add_le_add (add_le_add h1 hP) h3
      _ ≤ 2 * (l.map f).sum + 20 * N * e₀ + e₁ := by nlinarith

end additive_combinatorics_sieve.Field.field_galois_approximation.concentration_distance_and_product_bounds
