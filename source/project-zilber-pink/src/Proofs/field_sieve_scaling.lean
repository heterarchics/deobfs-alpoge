module
public import Proofs.projection_module_properties
public import Proofs.trivial_element_convolution
public import Proofs.submodule_validity_measure
public import Proofs.norm_scalar_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space additive_combinatorics_sieve.Field

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem at_zero_is_zero_field_sieve_construction (P : Nat.Primes) : w.truncated_composition_in_kernel P 0 = 0 :=
  w.projection_preserves_zero P

theorem scalar_mult_preserves_additive_combinatorics_sieve {x : w.W.M.F} {R B e : ℝ} (h : w.approximation_sequence x R B e) {c : ℝ≥0} (hc : c ≤ 1)
    (hR : 0 ≤ R) : w.approximation_sequence (c • x) R B e := by
  obtain ⟨y, hy, hd⟩ := h
  have hB : 0 ≤ B := (submodule_measure_validity.functional_nonneg _ hy.fin).trans hy.ht
  have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  refine ⟨c • y, submodule_measure_validity.mono (submodule_measure_validity.smul hy c) (mul_le_of_le_one_left hR hc')
    (mul_le_of_le_one_left hB hc'), ?_⟩
  rw [entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal]
  exact (mul_le_of_le_one_left dist_nonneg hc').trans hd

theorem sum_of_elements_bound {ι : Type} (ω : prime_weight_structure) (hω : w.monotone_predicate_le ω) (z u : ι → w.W.M.F) {N : ℕ}
    {δ R₁ S B₀ e₀ H K m : ℝ} (hδ : 0 < δ) (h_delta_le_s : δ ≤ S) (hR₁ : 0 ≤ R₁) (hS : N * R₁ ≤ S) (hK : 0 < K)
    (hm : m = w.supported_by_K_only * S * Real.log (2 * S / δ)) (hH : N * (B₀ + m) ≤ H) (l : List ι) (hl : l.length ≤ N)
    (hz : ∀ i ∈ l, w.finite_step_range_condition (z i) ∧ step_function_is_staircase (z i) δ R₁ ∧ w.conductor_sum (z i) ≤ B₀ ∧ |(z i).step_mean| ≤ 2 * δ ∧
      dist (z i) (u i) ≤ e₀ + 2 * δ) :
    w.finite_step_range_condition ((l.map z).foldr (· ⊞₂ ·) 0) ∧ step_function_is_staircase ((l.map z).foldr (· ⊞₂ ·) 0) δ (l.length * R₁) ∧
      w.conductor_sum ((l.map z).foldr (· ⊞₂ ·) 0) ≤ l.length * (B₀ + m) ∧
      |((l.map z).foldr (· ⊞₂ ·) 0).step_mean| ≤ l.length * (2 * δ) ∧
      dist ((l.map z).foldr (· ⊞₂ ·) 0) ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * (e₀ + 2 * δ) ∧
      ω.weight_exception_sum_bound (l.length * ((Fintype.card w.D : ℝ) * H / (K * ω.Λ))) fun P =>
        dist (w.truncated_composition_in_kernel P ((l.map z).foldr (· ⊞₂ ·) 0)) ((l.map fun i => w.truncated_composition_in_kernel P (z i)).foldr (· ⊞₂ ·) 0) ≤
          l.length * √(8 * S * K) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.foldr_nil, List.length_nil, Nat.cast_zero, zero_mul]
    refine ⟨submodule_measure_validity.zero_function_is_valid _, zero_approximation hδ, le_of_eq (submodule_measure_validity.functional_zero _), by simp [zero_element_has_zero_norm],
      (dist_self _).le, ω.zero_of_all fun P _ => by simp [w.at_zero_is_zero_field_sieve_construction]⟩
  | cons i l ih =>
    have hl' : l.length ≤ N := by simp only [List.length_cons] at hl; omega
    obtain ⟨frobenius_lift_degree_bound_result, lifting_with_ring_hom, h_structure, h_decode_integer_2, mk_derivative_from_leibniz⟩ := hz i List.mem_cons_self
    obtain ⟨threshold_bound_height_bound_thue_siegel, def_height_bounds_and_constructions_5, analytic_box_measure_dynamics, imaginary_part_det_2, imaginary_part_det, imaginary_part_bound_2⟩ := ih hl' fun j hj => hz j (List.mem_cons_of_mem _ hj)
    have hk : (l.length : ℝ) + 1 ≤ N := by
      have : l.length + 1 ≤ N := by simpa only [List.length_cons] using hl
      exact_mod_cast this
    have hlen : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    have r1_le_s : R₁ ≤ S := by nlinarith
    have h_local_property : (l.length : ℝ) * R₁ ≤ S := by nlinarith
    have hS0 : 0 < S := hδ.trans_le h_delta_le_s
    have hB₀ : 0 ≤ B₀ := (submodule_measure_validity.functional_nonneg _ frobenius_lift_degree_bound_result).trans h_structure
    have hm0 : 0 ≤ m := by
      rw [hm]
      refine mul_nonneg (mul_nonneg ?_ hS0.le) (Real.log_nonneg ?_)
      · exact (Nat.cast_nonneg _).trans w.card_D_le_bound
      · rw [le_div_iff₀ hδ]
        linarith
    obtain ⟨hD, hcol, h_main_bound_2⟩ :=
      w.sum_approximation_bounds hδ h_delta_le_s frobenius_lift_degree_bound_result threshold_bound_height_bound_thue_siegel (approximation_radius_monotone lifting_with_ring_hom r1_le_s) (approximation_radius_monotone def_height_bounds_and_constructions_5 h_local_property)
    simp only [List.map_cons, List.foldr_cons, List.length_cons, Nat.cast_succ]
    refine ⟨submodule_measure_validity.subadditivity_of_evaluation _ frobenius_lift_degree_bound_result threshold_bound_height_bound_thue_siegel, ?_, ?_, ?_, ?_, ?_⟩
    · have e1 : ((l.length : ℝ) + 1) * R₁ = R₁ + l.length * R₁ := by ring
      rw [e1]
      exact step_function_is_staircase.box hδ lifting_with_ring_hom def_height_bounds_and_constructions_5
    · have e1 : ((l.length : ℝ) + 1) * (B₀ + m) = l.length * (B₀ + m) + (B₀ + m) := by ring
      rw [e1]
      linarith
    · rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v]
      have e1 : ((l.length : ℝ) + 1) * (2 * δ) = 2 * δ + l.length * (2 * δ) := by ring
      rw [e1]
      exact (abs_add_le _ _).trans (add_le_add h_decode_integer_2 imaginary_part_det_2)
    · have e1 : ((l.length : ℝ) + 1) * (e₀ + 2 * δ) = (e₀ + 2 * δ) + l.length * (e₀ + 2 * δ) := by ring
      rw [e1]
      exact (entropy_decomposition_determinant.normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans (add_le_add mk_derivative_from_leibniz imaginary_part_det)
    · have hB : ∀ T : Finset (transcendental_witness L),
          ∑ q ∈ T, w.local_cross_term q (z i) ((l.map z).foldr (· ⊞₂ ·) 0) S * w.normalized_log_norm_field_ext_galois_submodule q ≤ H := by
        intro T
        refine (hcol T).trans ?_
        have h1 : ((l.length : ℝ) + 1) * (B₀ + m) ≤ N * (B₀ + m) :=
          mul_le_mul_of_nonneg_right hk (add_nonneg hB₀ hm0)
        have e1 : ((l.length : ℝ) + 1) * (B₀ + m) = l.length * (B₀ + m) + (B₀ + m) := by ring
        rw [← hm]
        linarith
      have hf : ∀ q, 0 ≤ w.local_cross_term q (z i) ((l.map z).foldr (· ⊞₂ ·) 0) S := fun q =>
        (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 8 * S)).mp ((sq_nonneg _).trans (h_main_bound_2 q))
      have hM := w.counting_bound_main hω (fun q => w.local_cross_term q (z i) ((l.map z).foldr (· ⊞₂ ·) 0) S) hf hB hK
      refine prime_weight_structure.weight_exception_sum_bound.mono ω (prime_weight_structure.weight_exception_sum_bound.tower_le_prod ω imaginary_part_bound_2 hM) (le_of_eq (by ring)) fun P h_weighted_homog_sum hP => ?_
      obtain ⟨h1, h2⟩ := hP
      have hSp : P ∈ w.multiplicative_submultiplicative := hω (Finset.mem_coe.mpr h_weighted_homog_sum)
      have h2' := h2 hSp
      have hsq : dist (w.truncated_composition_in_kernel P (z i ⊞₂ (l.map z).foldr (· ⊞₂ ·) 0))
          (w.truncated_composition_in_kernel P (z i) ⊞₂ w.truncated_composition_in_kernel P ((l.map z).foldr (· ⊞₂ ·) 0)) ≤ √(8 * S * K) := by
        simp only [w.rel_implies hSp]
        refine (le_abs_self _).trans (Real.abs_le_sqrt ((h_main_bound_2 _).trans ?_))
        have : 0 ≤ 8 * S := by linarith
        exact mul_le_mul_of_nonneg_left h2'.le this
      have h_approx_cond_3 : dist (w.truncated_composition_in_kernel P (z i) ⊞₂ w.truncated_composition_in_kernel P ((l.map z).foldr (· ⊞₂ ·) 0))
          (w.truncated_composition_in_kernel P (z i) ⊞₂ (l.map fun j => w.truncated_composition_in_kernel P (z j)).foldr (· ⊞₂ ·) 0) ≤
          l.length * √(8 * S * K) := by
        refine (entropy_decomposition_determinant.normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_
        rw [dist_self, zero_add]
        exact h1
      calc _ ≤ _ := dist_triangle _ (w.truncated_composition_in_kernel P (z i) ⊞₂ w.truncated_composition_in_kernel P ((l.map z).foldr (· ⊞₂ ·) 0)) _
        _ ≤ √(8 * S * K) + l.length * √(8 * S * K) := add_le_add hsq h_approx_cond_3
        _ = ((l.length : ℝ) + 1) * √(8 * S * K) := by ring

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
