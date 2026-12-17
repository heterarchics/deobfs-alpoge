module
public import Proofs.covering_contraction
public import Proofs.approximation_radius_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

private def trivial_field_element : w.geometric_data := ⟨∅, fun _ => filtration_data_field_galois_approximation.o, fun q => (w.pair_equiv_fin_mul q).rank_zero_eq_zero⟩

private theorem trivial_field_element_eval (x : w.W.M.F) : w.corrected_integral_def (trivial_field_element w) x = w.rat_integral_def x := by
  simp [masking_structure.corrected_integral_def, trivial_field_element]

theorem main_construction_data_additive_combinatorics_sieve.exists_nearby_approximation {x : w.W.M.F} {R B e δ : ℝ} (hx : w.approximation_sequence x R B e) (hδ : 0 < δ) :
    ∃ y : w.W.M.F, w.finite_step_range_condition y ∧ step_function_is_staircase y δ (R + 2 * δ) ∧ w.rat_integral_def y ≤ B ∧ dist y x ≤ e + 2 * δ ∧
      |y.step_mean| ≤ 2 * δ := by
  obtain ⟨y₀, hy₀, hd⟩ := hx
  obtain ⟨y, hf, hm, hD, hdy, h_sieve_weight_2⟩ := hy₀.quantize_step hδ le_rfl
  refine ⟨y, hf, ?_, hD, ?_, h_sieve_weight_2⟩
  · obtain ⟨h1, h2, h3⟩ := hm
    unfold step_function_is_staircase
    exact ⟨h1, h2, h3⟩
  · calc dist y x ≤ dist y y₀ + dist y₀ x := dist_triangle _ _ _
      _ ≤ 2 * δ + e := add_le_add hdy hd
      _ = e + 2 * δ := by ring

theorem main_construction_data_additive_combinatorics_sieve.sum_approximation_bounds {y z : w.W.M.F} {δ S : ℝ} (hδ : 0 < δ) (hS : δ ≤ S) (successor_x : w.finite_step_range_condition y)
    (cubic_polynomial_log_height_main_inequality : w.finite_step_range_condition z) (hy : step_function_is_staircase y δ S) (hz : step_function_is_staircase z δ S) :
    w.rat_integral_def (y ⊞₂ z) ≤ w.rat_integral_def y + w.rat_integral_def z + w.supported_by_K_only * S * Real.log (2 * S / δ) ∧
      (∀ s : Finset (place_type_measure_minkowski_constructions L), ∑ p ∈ s, w.local_cross_term p y z S * w.normalized_log_norm_field_ext_galois_submodule p ≤
        w.rat_integral_def y + w.rat_integral_def z + w.supported_by_K_only * S * Real.log (2 * S / δ)) ∧
      ∀ p : place_type_measure_minkowski_constructions L, dist (w.field_map p (y ⊞₂ z)) (w.field_map p y ⊞₂ w.field_map p z) ^ 2 ≤ 8 * S * w.local_cross_term p y z S := by
  have hS0 : 0 < S := hδ.trans_le hS
  have analyticity_hyp : ∀ s : Finset (place_type_measure_minkowski_constructions L), w.rat_integral_def (y ⊞₂ z) + ∑ p ∈ s, w.normalized_log_norm_field_ext_galois_submodule p * w.local_cross_term p y z S ≤
      w.rat_integral_def y + w.rat_integral_def z + w.supported_by_K_only * S * Real.log (2 * S / δ) := by
    intro s
    have h := w.entropy_admissible.box y z δ S hδ hS successor_x cubic_polynomial_log_height_main_inequality hy hz (trivial_field_element w) s (fun _ _ q hq => by simp [trivial_field_element] at hq)
    simpa only [trivial_field_element_eval] using h
  refine ⟨?_, fun s => ?_, fun p => ?_⟩
  · simpa using analyticity_hyp ∅
  · have h0 := Ext.functional_nonneg w.toExt (Ext.subadditivity_of_evaluation w.toExt successor_x cubic_polynomial_log_height_main_inequality)
    have h1 := analyticity_hyp s
    have h2 : ∑ p ∈ s, w.local_cross_term p y z S * w.normalized_log_norm_field_ext_galois_submodule p = ∑ p ∈ s, w.normalized_log_norm_field_ext_galois_submodule p * w.local_cross_term p y z S :=
      Finset.sum_congr rfl fun p _ => mul_comm _ _
    linarith
  · have e := masking_structure.parallelogram_law_bound w.tomasking_structure p successor_x cubic_polynomial_log_height_main_inequality hS0
    have i := masking_structure.monotonicity_under_prime_map w.tomasking_structure p y z
    linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
