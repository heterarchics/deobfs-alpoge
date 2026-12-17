module
public import Proofs.sieve_truncated_sequence
public import Proofs.weighted_prime_exception
public import Proofs.approximation_within_radius
import Proofs.riemann_sum_norm_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A}

namespace rational_approximation_parametric

theorem norm_le_const_of_mem {L : Type} [valued_complete_lattice L] {x : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (h : step_function_threshold_probabilistic_independence_bounds x R) : x ≤ step_function_structure_entropy_decomposition_determinant.const R := by
  intro a
  rw [step_function_structure_entropy_decomposition_determinant.const_step_eq_ite]
  split_ifs with ha
  · exact le_top
  · exact le_of_eq (h.2 a (not_le.mp ha))

theorem neg_const_le_of_mem {L : Type} [valued_complete_lattice L] {x : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (h : step_function_threshold_probabilistic_independence_bounds x R) : step_function_structure_entropy_decomposition_determinant.const (-R) ≤ x := by
  intro a
  rw [step_function_structure_entropy_decomposition_determinant.const_step_eq_ite]
  split_ifs with ha
  · calc (⊤ : L) = x.step (-R) := h.1.symm
      _ ≤ x.step a := x.anti ha
  · exact bot_le

theorem d_invariant_under (y : A.M.F) (c : ℝ) : d.D (y.translate_step c) = d.D y := by
  simp only [entropy_structure.D, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate]
  rw [MeasureTheory.integral_sub_right_eq_self (fun a => d.deg (y.step a)) c]

theorem rational_approximation_below (hA : d.good_curve_structure 2000) {y : A.M.F} {R B δ : ℝ} (hy : IsRat d y R B) (hδ : 0 < δ) :
    ∃ y', A.finite_step_range_condition y' ∧ step_function_is_staircase y' δ (R + 2 * δ) ∧ d.D y' ≤ B ∧ dist y' y ≤ 2 * δ ∧ |y'.step_mean| ≤ 2 * δ ∧
      y.translate_step (-(2 * δ)) ≤ y' ∧ y' ≤ y := by
  have hm : lift_sum_formula (A.M.Sub Unit) = 1 := submodule_index_one A
  obtain ⟨θ, hθ, hD⟩ := d.exists_depth_n_exact_extension hy.fin hδ
  have hdist : dist ((y.quantize_step δ θ hδ).translate_step (-θ)) y ≤ 2 * δ := by
    have h1 := step_function_structure_entropy_decomposition_determinant.dist_translate_eq_abs_orthogonal_pair_lattice_steps_3 hm (y.quantize_step δ θ hδ) (-θ)
    have h2 := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (θ := θ) hδ y
    rw [hm, Real.sqrt_one, mul_one] at h2
    have h3 := dist_triangle ((y.quantize_step δ θ hδ).translate_step (-θ)) (y.quantize_step δ θ hδ) y
    rw [dist_comm (y.quantize_step δ θ hδ) y] at h3
    rw [h1, abs_neg, abs_of_nonneg hθ.1] at h3
    linarith [hθ.2]
  refine ⟨(y.quantize_step δ θ hδ).translate_step (-θ), (hy.fin.quantize_step θ hδ).translate_step _,
    ?_, ?_, hdist, ?_, ?_, ?_⟩
  · refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
    · simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, sub_neg_eq_add, add_sub_cancel_right]
      rw [mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
    · simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, sub_neg_eq_add, add_sub_cancel_right]
      refine top_le_iff.1 ?_
      calc (⊤ : A.M.Sub Unit) = y.step (-R) := hy.range.1.symm
        _ ≤ _ := y.anti ?_
      have h := Int.ceil_lt_add_one (-(R + 2 * δ) / δ)
      have h' : δ * ⌈-(R + 2 * δ) / δ⌉ < δ * (-(R + 2 * δ) / δ + 1) := mul_lt_mul_of_pos_left h hδ
      rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at h'
      linarith [hθ.2]
    · simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, sub_neg_eq_add, add_sub_cancel_right]
      apply hy.range.2
      have h := Int.le_ceil (a / δ)
      have h' : δ * (a / δ) ≤ δ * ⌈a / δ⌉ := mul_le_mul_of_nonneg_left h hδ.le
      rw [mul_div_cancel₀ _ hδ.ne'] at h'
      linarith [hθ.1]
  · rw [d_invariant_under]; exact hD.trans hy.ht
  · exact ((probabilistic_independence_bounds.proj_dist_le_dist hm _ hy.mean).2).trans hdist
  · intro a
    simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, sub_neg_eq_add, add_sub_cancel_right]
    apply y.anti
    have h := Int.ceil_lt_add_one (a / δ)
    have h' : δ * ⌈a / δ⌉ < δ * (a / δ + 1) := mul_lt_mul_of_pos_left h hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at h'
    linarith [hθ.2]
  · intro a
    simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, sub_neg_eq_add, add_sub_cancel_right]
    apply y.anti
    have h := Int.le_ceil (a / δ)
    have h' : δ * (a / δ) ≤ δ * ⌈a / δ⌉ := mul_le_mul_of_nonneg_left h hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at h'
    linarith [hθ.1]

theorem max_plus_delta_bound {S δ R R' : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (r_nonneg : 0 ≤ R) (expansion_zero_level : 0 ≤ R')
    (hR : R ≤ S) (hR' : R' ≤ S) :
    max R R' + 2 * (δ / 40) ≤ R + R' + 1 ∧ max R R' + 2 * (δ / 40) ≤ 2 * S ∧
      Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ 3 * Real.log S := by
  have hS0 : 0 < S := by linarith
  have h_delta_nonneg_3 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hmax : max R R' ≤ R + R' := max_le (by linarith) (by linarith)
  have h_max_le_s : max R R' ≤ S := max_le hR hR'
  have hm0 : 0 ≤ max R R' := le_trans r_nonneg (le_max_left R R')
  refine ⟨by linarith, by linarith, ?_⟩
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have h2 : 2 * (max R R' + 2 * (δ / 40)) / (δ / 40) ≤ S ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : 80 * S * 1 ≤ 80 * S * (S * δ) := mul_le_mul_of_nonneg_left hSd (by positivity)
    have h4 : S ^ 3 * (δ / 40) = S * (S * δ) * (S / 40) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hSd (by positivity : (0 : ℝ) ≤ S * (S / 40))]
  calc Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ Real.log (S ^ 3) :=
        Real.log_le_log (by positivity) h2
    _ = 3 * Real.log S := by rw [Real.log_pow]; norm_num


theorem ratio_bounded_by_delta {S δ ρ B B' L Λ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (h_delta_bound_3 : 0 < ρ) (has_retraction : ρ ≤ 2 * S)
    (hB0 : 0 ≤ B) (poly_eval_nonzero_2 : 0 ≤ B') (hB : B ≤ S) (hB' : B' ≤ S) (l_pos : 0 ≤ L) (hL : L ≤ 3 * Real.log S)
    (hΛ : S ^ 10 ≤ Λ) : (B + B' + 2000 * ρ * L) / (δ ^ 2 / (32 * ρ) * Λ) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have h_delta_nonneg_3 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have h_norm_nonzero : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_large_prime : Real.log S ≤ S := (Real.log_le_sub_one_of_pos hS0).trans (by linarith)
  have reduction_coordinate_height_dichotomy : ρ * L ≤ 2 * S * (3 * S) := mul_le_mul has_retraction (hL.trans (by linarith)) l_pos (by positivity)
  have main_implication_13 : S ≤ S ^ 2 := by nlinarith
  have hN : B + B' + 2000 * ρ * L ≤ 13000 * S ^ 2 := by nlinarith
  have h3 : 1 ≤ (S * δ) ^ 3 := one_le_pow₀ hSd
  have h4 : (100 : ℝ) ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) hS 4
  have a1 : 32 * ρ * (B + B' + 2000 * ρ * L) ≤ 32 * (2 * S) * (13000 * S ^ 2) :=
    mul_le_mul (by linarith) hN (by positivity) (by positivity)
  have a3 : 832000 * S ^ 3 ≤ S ^ 7 := by
    calc 832000 * S ^ 3 ≤ S ^ 4 * S ^ 3 := mul_le_mul_of_nonneg_right (by norm_num at h4; linarith) (by positivity)
      _ = S ^ 7 := by ring
  have a_le_t_minus_invR_times_J_with_Q : S ^ 7 ≤ δ ^ 3 * Λ := by
    calc S ^ 7 = S ^ 7 * 1 := by ring
      _ ≤ S ^ 7 * (S * δ) ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = S ^ 10 * δ ^ 3 := by ring
      _ ≤ Λ * δ ^ 3 := mul_le_mul_of_nonneg_right hΛ (by positivity)
      _ = δ ^ 3 * Λ := by ring
  rw [div_le_iff₀ (by positivity)]
  rw [show δ * (δ ^ 2 / (32 * ρ) * Λ) = δ ^ 3 * Λ / (32 * ρ) by field_simp, le_div_iff₀ (by positivity)]
  nlinarith

end rational_approximation_parametric

open rational_approximation_parametric in
set_option maxHeartbeats 400000 in
theorem rational_addition_approximation (hA : d.good_curve_structure 2000) (ω : prime_weight_structure) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ}
    (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S) (hB' : B' ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) {y z : A.M.F}
    (hy : IsRat d y R B) (hz : IsRat d z R' B') :
    ∃ w, IsRat d w (R + R' + δ) (B + B' + 10 ^ 4 * (R + R' + 1) * Real.log S) ∧ dist w (y ⊞₂ z) ≤ δ ∧
      approximates_within_radius (R' + δ) w y ∧
      ω.weight_exception_sum_bound δ fun P => dist (A.field_map P w) (A.field_map P y ⊞₂ A.field_map P z) ≤ δ ∧
        dist y z ≤ dist (A.field_map P y) (A.field_map P z) + δ := by
  classical
  have hS0 : 0 < S := by linarith
  have h_delta_nonneg_3 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hm : lift_sum_formula (A.M.Sub Unit) = 1 := submodule_index_one A
  have r_nonneg : 0 ≤ R := hy.range.power_six_bound hm
  have expansion_zero_level : 0 ≤ R' := hz.range.power_six_bound hm
  have hB0 : 0 ≤ B := (d.D_nonneg_witness_weighted_valuation hy.fin).trans hy.ht
  have poly_eval_nonzero_2 : 0 ≤ B' := (d.D_nonneg_witness_weighted_valuation hz.fin).trans hz.ht
  obtain ⟨rho_cont_diff, has_retraction, nonvanishing_log_representation⟩ := max_plus_delta_bound hS hδ hδ₁ r_nonneg expansion_zero_level hR hR'
  have moller_character_formula : 0 < δ / 40 := by positivity
  obtain ⟨y', successor_x, my, dyadic_divisibility, vanishing_on_invertible_R_matrices, eval_mv_poly_map, ly, uy⟩ := rational_approximation_below hA hy moller_character_formula
  obtain ⟨z', frobenius_lift_degree_bound_result, lifting_with_ring_hom, h_structure, mk_derivative_from_leibniz, int_weight_to_lie, scalar_mul_preserves_valuation, frobenius_good_unit_preserved⟩ := rational_approximation_below hA hz moller_character_formula
  have h_abs_m_eq := le_max_left R R'
  have h_m_eq_product := le_max_right R R'
  generalize h_rho_def_2 : max R R' + 2 * (δ / 40) = ρ at rho_cont_diff has_retraction nonvanishing_log_representation
  have step_function_staircase : step_function_is_staircase y' (δ / 40) ρ := ⟨my.1, top_le_iff.1 (my.2.1.symm.trans_le (y'.anti (by linarith))),
    fun a ha => my.2.2 a (by linarith)⟩
  have h_staircase : step_function_is_staircase z' (δ / 40) ρ := ⟨lifting_with_ring_hom.1, top_le_iff.1 (lifting_with_ring_hom.2.1.symm.trans_le (z'.anti (by linarith))),
    fun a ha => lifting_with_ring_hom.2.2 a (by linarith)⟩
  have hyr : step_function_threshold_probabilistic_independence_bounds y' (R + 2 * (δ / 40)) := ⟨my.2.1, my.2.2⟩
  have hzr : step_function_threshold_probabilistic_independence_bounds z' (R' + 2 * (δ / 40)) := ⟨lifting_with_ring_hom.2.1, lifting_with_ring_hom.2.2⟩
  have h_norm_bound_35 : δ / 40 ≤ ρ := by linarith
  have rho_pos : 0 < ρ := lt_of_lt_of_le moller_character_formula h_norm_bound_35
  have height_product_bound_height_invariance_and_dependence := hA.box y' z' (δ / 40) ρ moller_character_formula h_norm_bound_35 successor_x frobenius_lift_degree_bound_result step_function_staircase h_staircase
  have hsum := d.summable_log_bilinear moller_character_formula successor_x frobenius_lift_degree_bound_result step_function_staircase h_staircase
  have h_col_exists : ∀ P : Nat.Primes, 0 ≤ A.vec_single_of_vanishing P y' z' := fun P => matroid_structure_entropy_decomposition_determinant_3.nonneg_three_step_matrix_construction_2 P y' z'
  have log_witness_bound : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have h_sum_log_nonneg : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.vec_single_of_vanishing ℓ y' z' :=
    tsum_nonneg fun ℓ => mul_nonneg (log_witness_bound ℓ) (h_col_exists ℓ)
  have hD0 := d.D_nonneg_witness_weighted_valuation (successor_x.box frobenius_lift_degree_bound_result)
  have key : d.D (y' ⊞₂ z') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.vec_single_of_vanishing ℓ y' z' ≤
      B + B' + 2000 * ρ * Real.log (2 * ρ / (δ / 40)) := by
    unfold entropy_structure.joint_deficiency at height_product_bound_height_invariance_and_dependence; linarith
  have h_log_le_4 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have l_pos : 0 ≤ Real.log (2 * ρ / (δ / 40)) := Real.log_nonneg (by rw [le_div_iff₀ moller_character_formula]; linarith)
  have log_rho_bound : ρ * Real.log (2 * ρ / (δ / 40)) ≤ (R + R' + 1) * (3 * Real.log S) :=
    (mul_le_mul_of_nonneg_left nonvanishing_log_representation rho_pos.le).trans (mul_le_mul_of_nonneg_right rho_cont_diff (by positivity))
  have h_sieve_weight_2 : (y ⊞₂ z).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hy.mean, hz.mean]; ring
  have h_place_height : dist (y' ⊞₂ z') (y ⊞₂ z) ≤ 4 * (δ / 40) := by
    have := normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra y' z' y z; linarith
  have hwq : dist (y' ⊞₂ z').is_rat_of (y ⊞₂ z) ≤ 4 * (δ / 40) :=
    ((probabilistic_independence_bounds.proj_dist_le_dist hm (y' ⊞₂ z') h_sieve_weight_2).1).trans h_place_height
  have step_mean_eq_sum : |(y' ⊞₂ z').step_mean| ≤ 4 * (δ / 40) := by
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v]; have := abs_add_le y'.step_mean z'.step_mean; linarith
  have local_section_existence_consequence : z' ≤ step_function_structure_entropy_decomposition_determinant.const (R' + 2 * (δ / 40)) := norm_le_const_of_mem hzr
  have h_const_le_z : step_function_structure_entropy_decomposition_determinant.const (-(R' + 2 * (δ / 40))) ≤ z' := neg_const_le_of_mem hzr
  have h_val_ideal : (y' ⊞₂ z').is_rat_of = (y' ⊞₂ z').translate_step (-(y' ⊞₂ z').step_mean) := rfl
  have integrality_from_condition := abs_le.1 step_mean_eq_sum
  have hlo : y.translate_step (-(R' + δ)) ≤ (y' ⊞₂ z').is_rat_of := by
    rw [h_val_ideal]; intro a
    have h1 : y'.translate_step (-(R' + 2 * (δ / 40))) ≤ y' ⊞₂ z' := by
      rw [← step_function_structure_entropy_decomposition_determinant.convolution_with_constant]; exact step_function_structure_entropy_decomposition_determinant.sup_convolution_monotone le_rfl h_const_le_z
    have e1 := h1 (a + (y' ⊞₂ z').step_mean)
    have e2 := ly (a + (y' ⊞₂ z').step_mean + (R' + 2 * (δ / 40)))
    simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, sub_neg_eq_add] at e1 e2 ⊢
    calc y.step (a + (R' + δ))
        ≤ y.step (a + (y' ⊞₂ z').step_mean + (R' + 2 * (δ / 40)) + 2 * (δ / 40)) := y.anti (by linarith)
      _ ≤ y'.step (a + (y' ⊞₂ z').step_mean + (R' + 2 * (δ / 40))) := e2
      _ ≤ (y' ⊞₂ z').step (a + (y' ⊞₂ z').step_mean) := e1
  have hhi : (y' ⊞₂ z').is_rat_of ≤ y.translate_step (R' + δ) := by
    rw [h_val_ideal]; intro a
    have h1 : y' ⊞₂ z' ≤ y'.translate_step (R' + 2 * (δ / 40)) := by
      rw [← step_function_structure_entropy_decomposition_determinant.convolution_with_constant]; exact step_function_structure_entropy_decomposition_determinant.sup_convolution_monotone le_rfl local_section_existence_consequence
    have e1 := h1 (a + (y' ⊞₂ z').step_mean)
    have e2 := uy (a + (y' ⊞₂ z').step_mean - (R' + 2 * (δ / 40)))
    simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, sub_neg_eq_add] at e1 e2 ⊢
    calc (y' ⊞₂ z').step (a + (y' ⊞₂ z').step_mean)
        ≤ y'.step (a + (y' ⊞₂ z').step_mean - (R' + 2 * (δ / 40))) := e1
      _ ≤ y.step (a + (y' ⊞₂ z').step_mean - (R' + 2 * (δ / 40))) := e2
      _ ≤ y.step (a - (R' + δ)) := y.anti (by linarith)
  refine ⟨(y' ⊞₂ z').is_rat_of, ?_, by linarith, fun a => ⟨?_, ?_⟩, ?_⟩
  · refine (IsRat.is_rat_of hA (successor_x.box frobenius_lift_degree_bound_result) (hyr.box hzr)).mono ?_ ?_
    · linarith
    · nlinarith
  · have h := hlo a
    simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, sub_neg_eq_add] at h
    exact h
  · have h := hhi a
    simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate] at h
    exact h
  have abs_norm_pos_4 : 0 < δ ^ 2 / (32 * ρ) := by positivity
  have base_sieve_def : ∑ P ∈ ω.S, A.vec_single_of_vanishing P y' z' * Real.log P ≤ B + B' + 2000 * ρ * Real.log (2 * ρ / (δ / 40)) := by
    have hs : Summable fun P : Nat.Primes => A.vec_single_of_vanishing P y' z' * Real.log P :=
      hsum.congr fun P => mul_comm _ _
    calc ∑ P ∈ ω.S, A.vec_single_of_vanishing P y' z' * Real.log P ≤ ∑' P : Nat.Primes, A.vec_single_of_vanishing P y' z' * Real.log P :=
          hs.sum_le_tsum ω.S fun P _ => mul_nonneg (h_col_exists P) (log_witness_bound P)
      _ = ∑' ℓ : Nat.Primes, Real.log ℓ * A.vec_single_of_vanishing ℓ y' z' := tsum_congr fun P => mul_comm _ _
      _ ≤ _ := by linarith
  have main_conjunction_third_group_holds := ω.from_weighted_log_bound (fun P => A.vec_single_of_vanishing P y' z') h_col_exists abs_norm_pos_4 base_sieve_def
  have hε := ratio_bounded_by_delta hS hδ rho_pos has_retraction hB0 poly_eval_nonzero_2 hB hB' l_pos nonvanishing_log_representation hΛ
  refine prime_weight_structure.weight_exception_sum_bound.mono ω main_conjunction_third_group_holds hε fun P _ hP => ?_
  have hP' : A.vec_single_of_vanishing P y' z' < δ ^ 2 / (32 * ρ) := hP
  have hb := d.projection_distance_and_join_bound moller_character_formula successor_x frobenius_lift_degree_bound_result step_function_staircase h_staircase P
  have hfK : 8 * ρ * A.vec_single_of_vanishing P y' z' < δ ^ 2 / 4 := by
    have h1 := mul_lt_mul_of_pos_left hP' (by positivity : (0 : ℝ) < 8 * ρ)
    have h2 : 8 * ρ * (δ ^ 2 / (32 * ρ)) = δ ^ 2 / 4 := by field_simp; ring
    linarith
  have hhy_2 : dist (A.field_map P y') (A.field_map P y) ≤ 2 * (δ / 40) := (map_is_lipschitz_one_lattice_configuration_box_element P y' y).trans vanishing_on_invertible_R_matrices
  have h_log_deriv_eq : dist (A.field_map P z') (A.field_map P z) ≤ 2 * (δ / 40) := (map_is_lipschitz_one_lattice_configuration_box_element P z' z).trans mk_derivative_from_leibniz
  constructor
  · have h1 : dist (A.field_map P (y' ⊞₂ z').is_rat_of) (A.field_map P (y' ⊞₂ z')) ≤ 8 * (δ / 40) := by
      refine (map_is_lipschitz_one_lattice_configuration_box_element P _ _).trans ?_
      have := dist_triangle (y' ⊞₂ z').is_rat_of (y ⊞₂ z) (y' ⊞₂ z')
      have := dist_comm (y ⊞₂ z) (y' ⊞₂ z')
      linarith
    have h2 : dist (A.field_map P (y' ⊞₂ z')) (A.field_map P y' ⊞₂ A.field_map P z') < δ / 2 := by
      have hsq : dist (A.field_map P (y' ⊞₂ z')) (A.field_map P y' ⊞₂ A.field_map P z') ^ 2 < (δ / 2) ^ 2 := by
        nlinarith [hb.1]
      exact (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have h3 := normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra (A.field_map P y') (A.field_map P z') (A.field_map P y) (A.field_map P z)
    have := dist_triangle4 (A.field_map P (y' ⊞₂ z').is_rat_of) (A.field_map P (y' ⊞₂ z')) (A.field_map P y' ⊞₂ A.field_map P z')
      (A.field_map P y ⊞₂ A.field_map P z)
    linarith
  · have e1 := normed_smul_metric_space.dist_sq_expansion_normed_cone_structure y' z'
    have e2 := normed_smul_metric_space.dist_sq_expansion_normed_cone_structure (A.field_map P y') (A.field_map P z')
    rw [matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4] at e2
    have hD := dist_nonneg (x := A.field_map P y') (y := A.field_map P z')
    have hsq : dist y' z' ^ 2 < (dist (A.field_map P y') (A.field_map P z') + δ / 2) ^ 2 := by
      nlinarith [hb.2]
    have hle : dist y' z' < dist (A.field_map P y') (A.field_map P z') + δ / 2 :=
      (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have t1 := dist_triangle4 y y' z' z
    have t2 := dist_triangle4 (A.field_map P y') (A.field_map P y) (A.field_map P z) (A.field_map P z')
    have c1 := dist_comm y y'
    have c2 := dist_comm z' z
    have abs_le_one_cases := dist_comm (A.field_map P z) (A.field_map P z')
    linarith

end additive_combinatorics_sieve
