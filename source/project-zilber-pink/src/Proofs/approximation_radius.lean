module
public import Proofs.rational_approximation
public import Proofs.step_function_degree_bounds
public import Proofs.entropy_step_convolution_2

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

theorem approximation_radius_monotone {L : Type} [valued_complete_lattice L] {y : step_function_structure_entropy_decomposition_determinant L} {δ R S : ℝ} (h : step_function_is_staircase y δ R) (hRS : R ≤ S) :
    step_function_is_staircase y δ S := by
  unfold step_function_is_staircase at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, top_unique ?_, fun a ha => h3 a (lt_of_le_of_lt hRS ha)⟩
  rw [← h2]
  exact y.anti (neg_le_neg hRS)

theorem zero_approximation {L : Type} [valued_complete_lattice L] {δ : ℝ} (hδ : 0 < δ) : step_function_is_staircase (0 : step_function_structure_entropy_decomposition_determinant L) δ 0 := by
  unfold step_function_is_staircase
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · have key : a ≤ 0 ↔ δ * ⌈a / δ⌉ ≤ 0 := by
      constructor
      · intro ha
        have : ⌈a / δ⌉ ≤ 0 := Int.ceil_le.2 (by simpa using div_nonpos_of_nonpos_of_nonneg ha hδ.le)
        exact mul_nonpos_of_nonneg_of_nonpos hδ.le (by exact_mod_cast this)
      · intro h
        have h' : (⌈a / δ⌉ : ℝ) ≤ 0 := by
          by_contra hc
          push_neg at hc
          linarith [mul_pos hδ hc]
        have : a / δ ≤ 0 := le_trans (Int.le_ceil _) h'
        by_contra ha
        push_neg at ha
        linarith [div_pos ha hδ]
    rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
    by_cases ha : a ≤ 0
    · rw [if_pos ha, if_pos (key.1 ha)]
    · rw [if_neg ha, if_neg (fun h => ha (key.2 h))]
  · rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, if_pos (by norm_num)]
  · rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, if_neg (not_le.2 ha)]

variable (w : main_construction_data_additive_combinatorics_sieve)

theorem main_construction_data_additive_combinatorics_sieve.exists_nearby_approximation {x : w.A.M.F} {R B e δ : ℝ} (hx : w.approximation_sequence x R B e) (hδ : 0 < δ) :
    ∃ y : w.A.M.F, w.A.finite_step_range_condition y ∧ step_function_is_staircase y δ (R + 2 * δ) ∧ w.d.D y ≤ B ∧ dist y x ≤ e + 2 * δ ∧
      |y.step_mean| ≤ 2 * δ := by
  obtain ⟨y₀, hy₀, hd⟩ := hx
  obtain ⟨y, hf, hm, hD, hdy, h_sieve_weight_2⟩ := hy₀.quantize_step w.f_prime_additive hδ le_rfl
  refine ⟨y, hf, ?_, hD, ?_, h_sieve_weight_2⟩
  · obtain ⟨h1, h2, h3⟩ := hm
    unfold step_function_is_staircase
    exact ⟨h1, h2, h3⟩
  · calc dist y x ≤ dist y y₀ + dist y₀ x := dist_triangle _ _ _
      _ ≤ 2 * δ + e := add_le_add hdy hd
      _ = e + 2 * δ := by ring

theorem main_construction_data_additive_combinatorics_sieve.sum_approximation_bounds {y z : w.A.M.F} {δ S : ℝ} (hδ : 0 < δ) (hS : δ ≤ S) (successor_x : w.A.finite_step_range_condition y)
    (frobenius_lift_degree_bound_result : w.A.finite_step_range_condition z) (hy : step_function_is_staircase y δ S) (hz : step_function_is_staircase z δ S) :
    w.d.D (y ⊞₂ z) ≤ w.d.D y + w.d.D z + 2000 * S * Real.log (2 * S / δ) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, w.A.vec_single_of_vanishing P y z * Real.log P ≤
        w.d.D y + w.d.D z + 2000 * S * Real.log (2 * S / δ)) ∧
      ∀ P, dist (w.A.field_map P (y ⊞₂ z)) (w.A.field_map P y ⊞₂ w.A.field_map P z) ^ 2 ≤ 8 * S * w.A.vec_single_of_vanishing P y z := by
  refine ⟨?_, ?_, fun P => (entropy_structure.projection_distance_and_join_bound w.d hδ successor_x frobenius_lift_degree_bound_result hy hz P).1⟩
  · have h := entropy_structure.height_subadditivity_with_log_correction w.d (matroid_structure_entropy_decomposition_determinant_3.geometric_data.triv w.A) w.f_prime_additive.box hδ hS successor_x frobenius_lift_degree_bound_result hy hz
    simpa only [entropy_structure.trivial_equals_D] using h
  · intro s
    have height_product_bound_height_invariance_and_dependence := w.f_prime_additive.box y z δ S hδ hS successor_x frobenius_lift_degree_bound_result hy hz
    have hsum := entropy_structure.summable_log_bilinear w.d hδ successor_x frobenius_lift_degree_bound_result hy hz
    have hD := entropy_structure.D_nonneg_witness_weighted_valuation w.d (successor_x.box frobenius_lift_degree_bound_result)
    have nonvanishing_log_representation : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
      Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have h1 : ∑ P ∈ s, Real.log P * w.A.vec_single_of_vanishing P y z ≤ ∑' P : Nat.Primes, Real.log P * w.A.vec_single_of_vanishing P y z :=
      hsum.sum_le_tsum s (fun P _ => mul_nonneg (nonvanishing_log_representation P) (matroid_structure_entropy_decomposition_determinant_3.nonneg_three_step_matrix_construction_2 P y z))
    have h2 : ∑ P ∈ s, w.A.vec_single_of_vanishing P y z * Real.log P = ∑ P ∈ s, Real.log P * w.A.vec_single_of_vanishing P y z :=
      Finset.sum_congr rfl fun P _ => mul_comm _ _
    unfold entropy_structure.joint_deficiency at height_product_bound_height_invariance_and_dependence
    linarith

end additive_combinatorics_sieve
