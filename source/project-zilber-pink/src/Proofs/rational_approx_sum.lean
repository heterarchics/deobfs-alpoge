module
public import Proofs.field_element_sum_def
public import Proofs.covering_contraction_bounds
public import Proofs.projection_module_properties
public import Proofs.field_galois_approximation_lipschitz
public import Proofs.step_function_degree_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem rational_approximation_finset_field_galois_approximation {σ : Type} (s : Finset σ) {N : ℕ} (hs : s.card ≤ N) (p : σ → w.W.M.F)
    (hp0 : ∀ i ∈ s, (p i).step_mean = 0) {R δ S E : ℝ} (B e : σ → ℝ) (hp : ∀ i ∈ s, w.approximation_sequence (p i) R (B i) (e i))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (hS : S = N * (R + 2)) (hE : E = ∑ i ∈ s, e i + 4 * N * δ) :
    ∃ v : w.W.M.F, w.IsRat v (2 * S) (∑ i ∈ s, B i + N * w.supported_by_K_only * S * Real.log (2 * S / δ)) ∧
      dist v (span_of_finset_pairwise s p) ≤ E ∧ ∀ ν : w.geometric_data,
        w.corrected_integral_def ν v ≤ ∑ i ∈ s, (B i - combine_integrals ν (p i)) + N * w.supported_by_K_only * S * Real.log (2 * S / δ) +
          E * w.weighted_log_distance ν := by
  classical
  have supported_by_k_3 : 0 ≤ w.supported_by_K_only := by linarith [w.entropy_admissible.hundred]
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have h_e_eq_zero : 0 ≤ E - ∑ i ∈ s, e i := by rw [hE]; simp only [add_sub_cancel_left]; positivity
  let w_measure : w.geometric_data := ⟨∅, fun _ => chain_of_boxes.o, fun q => (w.valuation_subring_from_prime_ideal_valuation_galois_descent q).rank_zero_eq_zero⟩
  have error_nonzero : ∀ y : w.W.M.F, w.corrected_integral_def w_measure y = w.conductor_sum y := fun y => by simp [masking_structure.corrected_integral_def, w_measure]
  rcases s.eq_empty_or_nonempty with rfl | kernel_nonzero
  · have hK : 0 ≤ (N : ℝ) * w.supported_by_K_only * S * Real.log (2 * S / δ) := by
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · simp [h0]
      · have hN : (1 : ℝ) ≤ N := by exact_mod_cast hpos
        have det_diophantine : R + 2 ≤ S := by rw [hS]; nlinarith
        have hl : 0 ≤ Real.log (2 * S / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
        positivity
    simp only [Finset.sum_empty] at h_e_eq_zero ⊢
    refine ⟨0, (Ext.IsRat.integrable_zero_2 (h := w.toExt)).mono (by linarith) (by linarith), ?_, fun ν => ?_⟩
    · simp [span_of_finset_pairwise]
      linarith
    · rw [w_function_at_zero]
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ E) (lipschitz_constant_nonneg ν)
      linarith
  · have hN1 : 1 ≤ N := le_trans (Finset.card_pos.mpr kernel_nonzero) hs
    have term_hjesdr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have det_diophantine : R + 2 ≤ S := by rw [hS]; nlinarith
    have hcard : (s.card : ℝ) ≤ N := by exact_mod_cast hs
    have hK : 0 ≤ w.supported_by_K_only * S * Real.log (2 * S / δ) :=
      mul_nonneg (mul_nonneg supported_by_k_3 hS0) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
    have key : ∀ i ∈ s, ∃ q : w.W.M.F, w.finite_step_range_condition q ∧ step_function_is_staircase q δ (R + 2) ∧ w.conductor_sum q ≤ B i ∧
        dist q (p i) ≤ e i + 2 * δ ∧ |q.step_mean| ≤ 2 * δ := fun i hi => approximation_existence_field_galois_approximation_3 w (hp i hi) hδ hδ1
    choose! q hq using key
    have h_foldr_zero := fold_sum_bound w hδ hδ1 hR hS (s.toList.map q) (by simpa using hs) (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [Finset.mem_toList] at hi
      exact ⟨(hq i hi).1, (hq i hi).2.1⟩)
    have hsum : ∀ f : w.W.M.F → ℝ, ((s.toList.map q).map f).sum = ∑ i ∈ s, f (q i) := fun f => by
      rw [List.map_map]
      exact Finset.sum_map_toList s _
    have hlen : (s.toList.map q).length = s.card := by simp
    have hne' : s.toList.map q ≠ [] := by simpa using kernel_nonzero.ne_empty
    have hy : (s.toList.map q).foldr (· ⊞₂ ·) 0 = span_of_finset_pairwise s q := rfl
    rw [hy, hlen] at h_foldr_zero
    obtain ⟨hfin, h_shifted_arg_fin, w_fin_result⟩ := h_foldr_zero
    have h_sieve_weight_2 : |(span_of_finset_pairwise s q).step_mean| ≤ 2 * N * δ := by
      rw [sum_component_equals_sum]
      calc |∑ i ∈ s, (q i).step_mean| ≤ ∑ i ∈ s, |(q i).step_mean| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ s, 2 * δ := Finset.sum_le_sum fun i hi => (hq i hi).2.2.2.2
        _ = s.card * (2 * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * N * δ := by nlinarith
    have h_q_in_omega_set : dist (span_of_finset_pairwise s q) (span_of_finset_pairwise s p) ≤ ∑ i ∈ s, e i + 2 * s.card * δ := by
      calc dist (span_of_finset_pairwise s q) (span_of_finset_pairwise s p) ≤ ∑ i ∈ s, dist (q i) (p i) := dist_weighted_avg_le_sum_dist s q p
        _ ≤ ∑ i ∈ s, (e i + 2 * δ) := Finset.sum_le_sum fun i hi => (hq i hi).2.2.2.1
        _ = ∑ i ∈ s, e i + 2 * s.card * δ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
    have forall_nu_i : ∀ ν : w.geometric_data, ∀ i ∈ s,
        w.corrected_integral_def ν (q i) ≤ B i - combine_integrals ν (p i) + (e i + 2 * δ) * w.weighted_log_distance ν := by
      intro ν i hi
      have h1 := (abs_le.mp (lipschitz_bound_on_w_function ν (q i) (p i))).1
      have h2 := mul_le_mul_of_nonneg_right (hq i hi).2.2.2.1 (lipschitz_constant_nonneg ν)
      have h3 := (hq i hi).2.2.1
      rw [map_decomposition_field_galois_approximation]
      linarith
    have hm := h_shifted_arg_fin hne'
    have hr : step_function_threshold_probabilistic_independence_bounds (span_of_finset_pairwise s q) S := step_function_threshold_probabilistic_independence_bounds.mono ⟨hm.2.1, hm.2.2⟩ (by nlinarith)
    have h_divisibility_4 : 2 * N * δ ≤ S := by rw [hS]; nlinarith
    have h4 : (s.card : ℝ) * (w.supported_by_K_only * S * Real.log (2 * S / δ)) ≤ N * (w.supported_by_K_only * S * Real.log (2 * S / δ)) :=
      mul_le_mul_of_nonneg_right hcard hK
    refine ⟨(span_of_finset_pairwise s q).is_rat_of, (Ext.IsRat.is_rat_of hfin hr).mono (by linarith) ?_, ?_, fun ν => ?_⟩
    · have h := w_fin_result w_measure
      rw [hsum] at h
      simp only [error_nonzero] at h
      have h2 : ∑ i ∈ s, w.conductor_sum (q i) ≤ ∑ i ∈ s, B i := Finset.sum_le_sum fun i hi => (hq i hi).2.2.1
      nlinarith
    · calc dist (span_of_finset_pairwise s q).is_rat_of (span_of_finset_pairwise s p) ≤ dist (span_of_finset_pairwise s q).is_rat_of (span_of_finset_pairwise s q) + dist (span_of_finset_pairwise s q) (span_of_finset_pairwise s p) :=
            dist_triangle _ _ _
        _ ≤ E := by
          rw [dist_eq_abs_of_projection, hE]
          nlinarith
    · rw [invariant_under_projection_field_galois_approximation_4]
      have h := w_fin_result ν
      rw [hsum] at h
      have h2 : ∑ i ∈ s, w.corrected_integral_def ν (q i) ≤
          ∑ i ∈ s, (B i - combine_integrals ν (p i) + (e i + 2 * δ) * w.weighted_log_distance ν) :=
        Finset.sum_le_sum fun i hi => forall_nu_i ν i hi
      rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h2
      have height_one_spectrum_of_maximal := lipschitz_constant_nonneg ν
      have h3 : (∑ i ∈ s, (e i + 2 * δ)) * w.weighted_log_distance ν ≤ E * w.weighted_log_distance ν := by
        refine mul_le_mul_of_nonneg_right ?_ height_one_spectrum_of_maximal
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hE]
        nlinarith
      nlinarith

theorem rational_approximation_pair {w₁ p : w.W.M.F} {R₁ B₁ R B e δ S E : ℝ} (h₁ : w.IsRat w₁ R₁ B₁) (hp0 : p.step_mean = 0)
    (hp : w.approximation_sequence p R B e) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR₁ : 1 ≤ R₁) (hR : 1 ≤ R) (hS : S = R₁ + R + 4)
    (hE : E = e + 8 * δ) :
    ∃ v : w.W.M.F, w.IsRat v (2 * S) (B₁ + B + w.supported_by_K_only * S * Real.log (2 * S / δ)) ∧ dist v (w₁ ⊞₂ p) ≤ E ∧
      ∀ ν : w.geometric_data,
        w.corrected_integral_def ν v ≤ w.corrected_integral_def ν w₁ + B - combine_integrals ν p + w.supported_by_K_only * S * Real.log (2 * S / δ) + E * w.weighted_log_distance ν := by
  have supported_by_k_3 : 0 ≤ w.supported_by_K_only := by linarith [w.entropy_admissible.hundred]
  let w_measure : w.geometric_data := ⟨∅, fun _ => chain_of_boxes.o, fun q => (w.valuation_subring_from_prime_ideal_valuation_galois_descent q).rank_zero_eq_zero⟩
  have error_nonzero : ∀ y : w.W.M.F, w.corrected_integral_def w_measure y = w.conductor_sum y := fun y => by simp [masking_structure.corrected_integral_def, w_measure]
  have hw₁ : w.approximation_sequence w₁ R₁ (w.conductor_sum w₁) 0 := ⟨w₁, ⟨h₁.fin, h₁.mean, h₁.range, le_rfl⟩, by simp⟩
  obtain ⟨a, ha, ham, h_a_le_d, block_sign_matrix, term_lmhsgo⟩ := approximation_existence_field_galois_approximation_3 w hw₁ hδ hδ1
  obtain ⟨b, hb, main_result_assembled_ultrametric_germ_davenport, h_derivative_2, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, h_approx_result⟩ := approximation_existence_field_galois_approximation_3 w hp hδ hδ1
  have h_pair_7 : R₁ + 2 ≤ S := by linarith
  have h_exists_bound : R + 2 ≤ S := by linarith
  have hK : 0 ≤ w.supported_by_K_only * S * Real.log (2 * S / δ) :=
    mul_nonneg (mul_nonneg supported_by_k_3 (by linarith)) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have height_product_bound_height_invariance_and_dependence : ∀ ν : w.geometric_data, w.corrected_integral_def ν (a ⊞₂ b) ≤
      w.corrected_integral_def ν a + w.corrected_integral_def ν b + w.supported_by_K_only * S * Real.log (2 * S / δ) := fun ν => by
    have h := w.entropy_admissible.box a b δ S hδ (by linarith) ha hb (step_function_is_staircase.mono' ham h_pair_7) (step_function_is_staircase.mono' main_result_assembled_ultrametric_germ_davenport h_exists_bound) ν ∅
      (by simp)
    simp only [Finset.sum_empty, add_zero] at h
    exact h
  have h_sieve_weight_2 : |(a ⊞₂ b).step_mean| ≤ 4 * δ := by
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v]
    calc |a.step_mean + b.step_mean| ≤ |a.step_mean| + |b.step_mean| := abs_add_le _ _
      _ ≤ 4 * δ := by linarith
  have obtain_extra_2 : w.conductor_sum w₁ ≤ B₁ := h₁.ht
  have hm := step_function_is_staircase.box hδ ham main_result_assembled_ultrametric_germ_davenport
  have hr : step_function_threshold_probabilistic_independence_bounds (a ⊞₂ b) S := step_function_threshold_probabilistic_independence_bounds.mono ⟨hm.2.1, hm.2.2⟩ (by linarith)
  refine ⟨(a ⊞₂ b).is_rat_of, (Ext.IsRat.is_rat_of (w.subadditivity_of_evaluation ha hb) hr).mono (by linarith) ?_, ?_, fun ν => ?_⟩
  · have h := height_product_bound_height_invariance_and_dependence w_measure
    simp only [error_nonzero] at h
    linarith
  · calc dist (a ⊞₂ b).is_rat_of (w₁ ⊞₂ p) ≤ dist (a ⊞₂ b).is_rat_of (a ⊞₂ b) + dist (a ⊞₂ b) (w₁ ⊞₂ p) :=
          dist_triangle _ _ _
      _ ≤ 4 * δ + (dist a w₁ + dist b p) := by
          rw [dist_eq_abs_of_projection]
          exact add_le_add h_sieve_weight_2 (shift_preserves_distance_orthogonal_shift_algebra a b w₁ p)
      _ ≤ E := by rw [hE]; linarith
  · rw [invariant_under_projection_field_galois_approximation_4]
    have h := height_product_bound_height_invariance_and_dependence ν
    have height_one_spectrum_of_maximal := lipschitz_constant_nonneg ν
    have imaginary_part_inequality := (abs_le.mp (lipschitz_bound_on_w_function ν a w₁)).1
    have hb1 := (abs_le.mp (lipschitz_bound_on_w_function ν b p)).1
    have main_implication_one_holds_number_theoretic_transfer := mul_le_mul_of_nonneg_right block_sign_matrix height_one_spectrum_of_maximal
    have hb2 := mul_le_mul_of_nonneg_right homogeneous_poly_eval_bound_galois_valuation_analytic_structure height_one_spectrum_of_maximal
    have implies_euclidean_plane : (0 + 2 * δ + (e + 2 * δ)) * w.weighted_log_distance ν ≤ E * w.weighted_log_distance ν :=
      mul_le_mul_of_nonneg_right (by rw [hE]; linarith) height_one_spectrum_of_maximal
    simp only [map_decomposition_field_galois_approximation] at h ⊢
    linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
