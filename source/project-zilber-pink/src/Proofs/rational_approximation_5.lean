module
public import Proofs.galois_field_data_construction
public import Proofs.weighted_prime_exception
public import Proofs.approximation_within_radius
public import Proofs.norm_distance_bounds
import Proofs.projection_orth_decomp
import Proofs.riemann_sum_norm_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation.norm_topology_distance

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace rational_approximation_parametric

theorem d_invariant_under (w : main_construction_data_additive_combinatorics_sieve L) (y : w.W.M.F) (c : ℝ) : w.conductor_sum (y.translate_step c) = w.conductor_sum y := by
  simp only [Ext.conductor_sum, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate]
  rw [MeasureTheory.integral_sub_right_eq_self (fun a => w.normalized_degree (y.step a)) c]

theorem rational_approximation_below (w : main_construction_data_additive_combinatorics_sieve L) {y : w.W.M.F} {R B δ : ℝ} (hy : w.IsRat y R B) (hδ : 0 < δ) :
    ∃ y', w.finite_step_range_condition y' ∧ step_function_is_staircase y' δ (R + 2 * δ) ∧ w.conductor_sum y' ≤ B ∧ dist y' y ≤ 2 * δ ∧ |y'.step_mean| ≤ 2 * δ ∧
      y.translate_step (-(2 * δ)) ≤ y' ∧ y' ≤ y := by
  have hm : lift_sum_formula (w.W.M.Sub Unit) = 1 := trivial_sub_count_one w
  obtain ⟨θ, hθ, hD⟩ := Ext.exists_depth_n_exact_extension (h := w.toExt) hy.fin hδ
  have hdist : dist ((y.quantize_step δ θ hδ).translate_step (-θ)) y ≤ 2 * δ := by
    have h1 := step_function_structure_entropy_decomposition_determinant.dist_translate_eq_abs_orthogonal_pair_lattice_steps_3 hm (y.quantize_step δ θ hδ) (-θ)
    have h2 := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (θ := θ) hδ y
    rw [hm, Real.sqrt_one, mul_one] at h2
    have h3 := dist_triangle ((y.quantize_step δ θ hδ).translate_step (-θ)) (y.quantize_step δ θ hδ) y
    rw [dist_comm (y.quantize_step δ θ hδ) y] at h3
    rw [h1, abs_neg, abs_of_nonneg hθ.1] at h3
    linarith [hθ.2]
  refine ⟨(y.quantize_step δ θ hδ).translate_step (-θ), scalar_mul_preserves_property_norm_topology_distance w (Ext.admissible_under_perturbation (h := w.toExt) hδ hy.fin) _,
    ?_, ?_, hdist, ?_, ?_, ?_⟩
  · refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
    · simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, sub_neg_eq_add, add_sub_cancel_right]
      rw [mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
    · simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, sub_neg_eq_add, add_sub_cancel_right]
      refine top_le_iff.1 ?_
      calc (⊤ : w.W.M.Sub Unit) = y.step (-R) := hy.range.1.symm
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

theorem parametric_inequality_bound_rational_approximation_parametric {S δ ρ B B' L c d Λ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (h_delta_bound_3 : 0 < ρ)
    (has_retraction : ρ ≤ 2 * S) (hB0 : 0 ≤ B) (poly_eval_nonzero_2 : 0 ≤ B') (hB : B ≤ S) (hB' : B' ≤ S) (l_pos : 0 ≤ L)
    (hL : L ≤ 3 * Real.log S) (hc0 : 0 ≤ c) (hc : c ≤ S) (moller_character_formula : 0 ≤ d) (hd : d ≤ S) (hΛ : S ^ 10 ≤ Λ) :
    d * (B + B' + c * ρ * L) / (δ ^ 2 / (32 * ρ) * Λ) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have h_delta_nonneg_3 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have h_norm_nonzero : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_large_prime : Real.log S ≤ S := (Real.log_le_sub_one_of_pos hS0).trans (by linarith)
  have h_rho_lower_bound : c * ρ ≤ S * (2 * S) := mul_le_mul hc has_retraction h_delta_bound_3.le hS0.le
  have coeff_bound : c * ρ * L ≤ S * (2 * S) * (3 * S) :=
    mul_le_mul h_rho_lower_bound (hL.trans (by linarith)) l_pos (by positivity)
  have main_implication_13 : S ≤ S ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have nonzero_weight_existence_main_implication_chains_2 : S * (2 * S) * (3 * S) = 6 * S ^ 3 := by ring
  have hN : B + B' + c * ρ * L ≤ 8 * S ^ 3 := by linarith
  have valuation_bound_submodule_2 : 0 ≤ B + B' + c * ρ * L := by positivity
  have term_vespqb : d * (B + B' + c * ρ * L) ≤ S * (8 * S ^ 3) := mul_le_mul hd hN valuation_bound_submodule_2 hS0.le
  have nonneg_product_4 : 0 ≤ d * (B + B' + c * ρ * L) := mul_nonneg moller_character_formula valuation_bound_submodule_2
  have a1 : 32 * ρ * (d * (B + B' + c * ρ * L)) ≤ 32 * (2 * S) * (S * (8 * S ^ 3)) :=
    mul_le_mul (by linarith) term_vespqb nonneg_product_4 (by positivity)
  have h2 : (100 : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by norm_num) hS 2
  have h3 : 1 ≤ (S * δ) ^ 3 := one_le_pow₀ hSd
  have a3 : 512 * S ^ 5 ≤ S ^ 7 := by
    calc 512 * S ^ 5 ≤ S ^ 2 * S ^ 5 := mul_le_mul_of_nonneg_right (by norm_num at h2; linarith) (by positivity)
      _ = S ^ 7 := by ring
  have a_le_t_minus_invR_times_J_with_Q : S ^ 7 ≤ δ ^ 3 * Λ := by
    calc S ^ 7 = S ^ 7 * 1 := by ring
      _ ≤ S ^ 7 * (S * δ) ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = S ^ 10 * δ ^ 3 := by ring
      _ ≤ Λ * δ ^ 3 := mul_le_mul_of_nonneg_right hΛ (by positivity)
      _ = δ ^ 3 * Λ := by ring
  have ackermann_bound_by_A : 32 * (2 * S) * (S * (8 * S ^ 3)) = 512 * S ^ 5 := by ring
  have iterate_ack_four_le_ack_six : d * (B + B' + c * ρ * L) * (32 * ρ) = 32 * ρ * (d * (B + B' + c * ρ * L)) := by ring
  rw [div_le_iff₀ (by positivity)]
  rw [show δ * (δ ^ 2 / (32 * ρ) * Λ) = δ ^ 3 * Λ / (32 * ρ) by field_simp, le_div_iff₀ (by positivity)]
  linarith

end rational_approximation_parametric

open rational_approximation_parametric in
set_option maxHeartbeats 400000 in
theorem rational_addition_approximation (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (hω : w.monotone_predicate_le ω) {S δ : ℝ} (hS : 100 ≤ S)
    (hc : w.supported_by_K_only ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ} (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S)
    (hB' : B' ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) {y z : w.W.M.F} (hy : w.IsRat y R B) (hz : w.IsRat z R' B') :
    ∃ v, w.IsRat v (R + R' + δ) (B + B' + 10 * w.supported_by_K_only * (R + R' + 1) * Real.log S) ∧ dist v (y ⊞₂ z) ≤ δ ∧
      approximates_within_radius (R' + δ) v y ∧
      ω.weight_exception_sum_bound δ fun P => dist (w.truncated_composition_in_kernel P v) (w.truncated_composition_in_kernel P y ⊞₂ w.truncated_composition_in_kernel P z) ≤ δ ∧
        dist y z ≤ dist (w.truncated_composition_in_kernel P y) (w.truncated_composition_in_kernel P z) + δ := by
  classical
  have hS0 : 0 < S := by linarith
  have h_delta_nonneg_3 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hm : lift_sum_formula (w.W.M.Sub Unit) = 1 := trivial_sub_count_one w
  have r_nonneg : 0 ≤ R := hy.range.power_six_bound hm
  have expansion_zero_level : 0 ≤ R' := hz.range.power_six_bound hm
  have hB0 : 0 ≤ B := (Ext.functional_nonneg (h := w.toExt) hy.fin).trans hy.ht
  have poly_eval_nonzero_2 : 0 ≤ B' := (Ext.functional_nonneg (h := w.toExt) hz.fin).trans hz.ht
  have hc0 : 0 ≤ w.supported_by_K_only := le_trans (by norm_num) w.entropy_admissible.hundred
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.entropy_admissible.norm_le_total_norm
  obtain ⟨rho_cont_diff, has_retraction, nonvanishing_log_representation⟩ := max_plus_delta_bound hS hδ hδ₁ r_nonneg expansion_zero_level hR hR'
  have moller_character_formula : 0 < δ / 40 := by positivity
  obtain ⟨y', successor_x, my, dyadic_divisibility, vanishing_on_invertible_R_matrices, eval_mv_poly_map, ly, uy⟩ := rational_approximation_below w hy moller_character_formula
  obtain ⟨z', frobenius_lift_degree_bound_result, lifting_with_ring_hom, h_structure, mk_derivative_from_leibniz, int_weight_to_lie, scalar_mul_preserves_valuation, frobenius_good_unit_preserved⟩ := rational_approximation_below w hz moller_character_formula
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
  have fb : w.finite_step_range_condition (y' ⊞₂ z') := Ext.subadditivity_of_evaluation (h := w.toExt) successor_x frobenius_lift_degree_bound_result
  have key : ∀ s : Finset (transcendental_witness L), w.conductor_sum (y' ⊞₂ z') + ∑ q ∈ s, w.normalized_log_norm_field_ext_galois_submodule q * w.local_cross_term q y' z' ρ ≤
      B + B' + w.supported_by_K_only * ρ * Real.log (2 * ρ / (δ / 40)) := by
    intro s
    have k := w.entropy_admissible.box y' z' (δ / 40) ρ moller_character_formula h_norm_bound_35 successor_x frobenius_lift_degree_bound_result step_function_staircase h_staircase (trivial_valuation_valuation_lipschitz_support_properties w) s
      (by intro _ _ _ hq; simp [trivial_valuation_valuation_lipschitz_support_properties] at hq)
    simp only [trivial_filter_eval] at k
    linarith
  have hD0 := Ext.functional_nonneg (h := w.toExt) fb
  have h_log_le_4 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have l_pos : 0 ≤ Real.log (2 * ρ / (δ / 40)) := Real.log_nonneg (by rw [le_div_iff₀ moller_character_formula]; linarith)
  have log_rho_bound : ρ * Real.log (2 * ρ / (δ / 40)) ≤ (R + R' + 1) * (3 * Real.log S) :=
    (mul_le_mul_of_nonneg_left nonvanishing_log_representation rho_pos.le).trans (mul_le_mul_of_nonneg_right rho_cont_diff (by positivity))
  have h_log_bound_38 : w.supported_by_K_only * ρ * Real.log (2 * ρ / (δ / 40)) ≤ w.supported_by_K_only * ((R + R' + 1) * (3 * Real.log S)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left log_rho_bound hc0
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
  · have k := key ∅
    rw [Finset.sum_empty, add_zero] at k
    refine (Ext.IsRat.is_rat_of (h := w.toExt) fb (hyr.box hzr)).mono ?_ ?_
    · linarith
    · have H_product_rule : 0 ≤ w.supported_by_K_only * ((R + R' + 1) * Real.log S) := by positivity
      linarith
  · have h := hlo a
    simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, sub_neg_eq_add] at h
    exact h
  · have h := hhi a
    simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate] at h
    exact h
  have abs_norm_pos_4 : 0 < δ ^ 2 / (32 * ρ) := by positivity
  set f : Nat.Primes → ℝ := fun P => if hP : P ∈ w.multiplicative_submultiplicative then w.local_cross_term (w.prime_index_pair P hP) y' z' ρ else 0 with hf
  have rational_in_zmultiples_implies_zero : ∀ P, 0 ≤ f P := by
    intro P
    simp only [hf]
    split_ifs with hP
    · exact (dist_bound_with_defect w _ successor_x frobenius_lift_degree_bound_result rho_pos).1
    · exact le_rfl
  have hSp : ∀ P ∈ ω.S, P ∈ w.multiplicative_submultiplicative := fun P hP => hω (Finset.mem_coe.2 hP)
  have hfP : ∀ P (hP : P ∈ w.multiplicative_submultiplicative), f P = w.local_cross_term (w.prime_index_pair P hP) y' z' ρ := by
    intro P hP; simp only [hf, dif_pos hP]
  have hcard0 : (0 : ℝ) < Fintype.card w.D := by
    have : 0 < Fintype.card w.D := Fintype.card_pos_iff.2 w.b.index_nonempty
    exact_mod_cast this
  let s : Finset (transcendental_witness L) := ω.S.attach.image fun P => w.prime_index_pair P.1 (hSp P.1 P.2)
  have hinj : ∀ a ∈ ω.S.attach, ∀ b ∈ ω.S.attach,
      w.prime_index_pair a.1 (hSp a.1 a.2) = w.prime_index_pair b.1 (hSp b.1 b.2) → a = b :=
    fun a _ b _ hab => Subtype.ext (congrArg (fun q : transcendental_witness L => q.1.P) hab)
  have h_matrix_2 : ∑ P ∈ ω.S, f P * Real.log P =
      (Fintype.card w.D : ℝ) * ∑ q ∈ s, w.normalized_log_norm_field_ext_galois_submodule q * w.local_cross_term q y' z' ρ := by
    calc ∑ P ∈ ω.S, f P * Real.log P = ∑ P ∈ ω.S.attach, f P.1 * Real.log P.1 :=
          (Finset.sum_attach ω.S (fun P => f P * Real.log P)).symm
      _ = ∑ P ∈ ω.S.attach, (Fintype.card w.D : ℝ) *
            (w.normalized_log_norm_field_ext_galois_submodule (w.prime_index_pair P.1 (hSp P.1 P.2)) * w.local_cross_term (w.prime_index_pair P.1 (hSp P.1 P.2)) y' z' ρ) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [hfP P.1 (hSp P.1 P.2)]
          have hw : w.normalized_log_norm_field_ext_galois_submodule (w.prime_index_pair P.1 (hSp P.1 P.2)) = Real.log ((P.1 : ℕ) : ℝ) / Fintype.card w.D := rfl
          rw [hw]
          field_simp
      _ = (Fintype.card w.D : ℝ) * ∑ q ∈ s, w.normalized_log_norm_field_ext_galois_submodule q * w.local_cross_term q y' z' ρ := by
          rw [Finset.sum_image hinj, Finset.mul_sum]
  have base_sieve_def : ∑ P ∈ ω.S, f P * Real.log P ≤
      (Fintype.card w.D : ℝ) * (B + B' + w.supported_by_K_only * ρ * Real.log (2 * ρ / (δ / 40))) := by
    rw [h_matrix_2]
    have k := key s
    exact mul_le_mul_of_nonneg_left (by linarith) hcard0.le
  have main_conjunction_third_group_holds := ω.from_weighted_log_bound f rational_in_zmultiples_implies_zero abs_norm_pos_4 base_sieve_def
  have hε := parametric_inequality_bound_rational_approximation_parametric hS hδ rho_pos has_retraction hB0 poly_eval_nonzero_2 hB hB' l_pos nonvanishing_log_representation hc0 hc hcard0.le (hdc.trans hc) hΛ
  refine prime_weight_structure.weight_exception_sum_bound.mono ω main_conjunction_third_group_holds hε fun P h_weighted_homog_sum hP => ?_
  have h_sp_apply := hSp P h_weighted_homog_sum
  have hP' : f P < δ ^ 2 / (32 * ρ) := hP
  rw [hfP P h_sp_apply] at hP'
  obtain ⟨-, hb1, hb2⟩ := dist_bound_with_defect w (w.prime_index_pair P h_sp_apply) successor_x frobenius_lift_degree_bound_result rho_pos
  simp only [rel_implies w h_sp_apply]
  have hfK : 8 * ρ * w.local_cross_term (w.prime_index_pair P h_sp_apply) y' z' ρ < δ ^ 2 / 4 := by
    have h1 := mul_lt_mul_of_pos_left hP' (by positivity : (0 : ℝ) < 8 * ρ)
    have h2 : 8 * ρ * (δ ^ 2 / (32 * ρ)) = δ ^ 2 / 4 := by field_simp; ring
    linarith
  have hhy_2 : dist (w.field_map (w.prime_index_pair P h_sp_apply) y') (w.field_map (w.prime_index_pair P h_sp_apply) y) ≤ 2 * (δ / 40) :=
    (masking_structure.map_is_lipschitz_one_lattice_configuration_box_element (h := w.tomasking_structure) (p := w.prime_index_pair P h_sp_apply) y' y).trans vanishing_on_invertible_R_matrices
  have h_log_deriv_eq : dist (w.field_map (w.prime_index_pair P h_sp_apply) z') (w.field_map (w.prime_index_pair P h_sp_apply) z) ≤ 2 * (δ / 40) :=
    (masking_structure.map_is_lipschitz_one_lattice_configuration_box_element (h := w.tomasking_structure) (p := w.prime_index_pair P h_sp_apply) z' z).trans mk_derivative_from_leibniz
  constructor
  · have h1 : dist (w.field_map (w.prime_index_pair P h_sp_apply) (y' ⊞₂ z').is_rat_of) (w.field_map (w.prime_index_pair P h_sp_apply) (y' ⊞₂ z')) ≤
        8 * (δ / 40) := by
      refine (masking_structure.map_is_lipschitz_one_lattice_configuration_box_element (h := w.tomasking_structure) (p := w.prime_index_pair P h_sp_apply) _ _).trans ?_
      have := dist_triangle (y' ⊞₂ z').is_rat_of (y ⊞₂ z) (y' ⊞₂ z')
      have := dist_comm (y ⊞₂ z) (y' ⊞₂ z')
      linarith
    have h2 : dist (w.field_map (w.prime_index_pair P h_sp_apply) (y' ⊞₂ z'))
        (w.field_map (w.prime_index_pair P h_sp_apply) y' ⊞₂ w.field_map (w.prime_index_pair P h_sp_apply) z') < δ / 2 := by
      have hsq : dist (w.field_map (w.prime_index_pair P h_sp_apply) (y' ⊞₂ z'))
          (w.field_map (w.prime_index_pair P h_sp_apply) y' ⊞₂ w.field_map (w.prime_index_pair P h_sp_apply) z') ^ 2 < (δ / 2) ^ 2 := by
        nlinarith [hb1]
      exact (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have h3 := normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra (w.field_map (w.prime_index_pair P h_sp_apply) y') (w.field_map (w.prime_index_pair P h_sp_apply) z')
      (w.field_map (w.prime_index_pair P h_sp_apply) y) (w.field_map (w.prime_index_pair P h_sp_apply) z)
    have := dist_triangle4 (w.field_map (w.prime_index_pair P h_sp_apply) (y' ⊞₂ z').is_rat_of) (w.field_map (w.prime_index_pair P h_sp_apply) (y' ⊞₂ z'))
      (w.field_map (w.prime_index_pair P h_sp_apply) y' ⊞₂ w.field_map (w.prime_index_pair P h_sp_apply) z')
      (w.field_map (w.prime_index_pair P h_sp_apply) y ⊞₂ w.field_map (w.prime_index_pair P h_sp_apply) z)
    have h_g3_fixed : dist (w.field_map (w.prime_index_pair P h_sp_apply) y' ⊞₂ w.field_map (w.prime_index_pair P h_sp_apply) z')
        (w.field_map (w.prime_index_pair P h_sp_apply) y ⊞₂ w.field_map (w.prime_index_pair P h_sp_apply) z) ≤
        dist (w.field_map (w.prime_index_pair P h_sp_apply) y') (w.field_map (w.prime_index_pair P h_sp_apply) y) +
          dist (w.field_map (w.prime_index_pair P h_sp_apply) z') (w.field_map (w.prime_index_pair P h_sp_apply) z) := h3
    show dist (w.field_map (w.prime_index_pair P h_sp_apply) (y' ⊞₂ z').is_rat_of)
      (w.field_map (w.prime_index_pair P h_sp_apply) y ⊞₂ w.field_map (w.prime_index_pair P h_sp_apply) z) ≤ δ
    linarith
  · have hD := dist_nonneg (x := w.field_map (w.prime_index_pair P h_sp_apply) y') (y := w.field_map (w.prime_index_pair P h_sp_apply) z')
    have hsq : dist y' z' ^ 2 < (dist (w.field_map (w.prime_index_pair P h_sp_apply) y') (w.field_map (w.prime_index_pair P h_sp_apply) z') + δ / 2) ^ 2 := by
      nlinarith [hb2]
    have hle : dist y' z' < dist (w.field_map (w.prime_index_pair P h_sp_apply) y') (w.field_map (w.prime_index_pair P h_sp_apply) z') + δ / 2 :=
      (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have t1 := dist_triangle4 y y' z' z
    have t2 := dist_triangle4 (w.field_map (w.prime_index_pair P h_sp_apply) y') (w.field_map (w.prime_index_pair P h_sp_apply) y)
      (w.field_map (w.prime_index_pair P h_sp_apply) z) (w.field_map (w.prime_index_pair P h_sp_apply) z')
    have c1 := dist_comm y y'
    have c2 := dist_comm z' z
    have abs_le_one_cases := dist_comm (w.field_map (w.prime_index_pair P h_sp_apply) z) (w.field_map (w.prime_index_pair P h_sp_apply) z')
    show dist y z ≤ dist (w.field_map (w.prime_index_pair P h_sp_apply) y) (w.field_map (w.prime_index_pair P h_sp_apply) z) + δ
    linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
