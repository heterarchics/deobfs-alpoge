module

public import Proofs.sieve_error_offset_bounds
public import Proofs.spectral_character_approx
import Proofs.submodule_measure_validity
import Proofs.projection_orth_decomp
import Proofs.group_action_independence
import Proofs.normed_cone_structure
import Proofs.equidistribution_sieve_bounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace height_evaluation_decomposition_and_log_bounds

variable {h : masking_structure L} {c : ext_group_action_structure h.toExt}

theorem weight_nonneg_counting_estimate_sieve (h : masking_structure L) (p : place_type_measure_minkowski_constructions L) : 0 ≤ h.normalized_log_norm_field_ext_galois_submodule p :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)

theorem nonneg_depth_threshold_counting_4 (S : ∀ p : place_type_measure_minkowski_constructions L, dense_embedding_data h c p) (s : Finset (place_type_measure_minkowski_constructions L)) : 0 ≤ average_gap S s :=
  Finset.sum_nonneg fun p _ => mul_nonneg (weight_nonneg_counting_estimate_sieve h p) (S p).approximation_bound_nonneg

theorem eval_well_defined_on_support {S : ∀ p : place_type_measure_minkowski_constructions L, dense_embedding_data h c p} (ν : finite_support_family S) (y : h.W.M.F) : ν.height_correction y.is_rat_of = ν.height_correction y := by
  have h_approx_bound_24 : h.rat_integral_def y.is_rat_of = h.rat_integral_def y := submodule_measure_validity.norm_of_shift_eq h.toExt (-y.step_mean) y
  have hs : ∑ p ∈ ν.supp, h.normalized_log_norm_field_ext_galois_submodule p * ((S p).off y.is_rat_of + (S p).b y.is_rat_of (ν.n p)) =
      ∑ p ∈ ν.supp, h.normalized_log_norm_field_ext_galois_submodule p * ((S p).off y + (S p).b y (ν.n p)) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have e := (S p).pair_equiv_fin_mul.b_scales_linearly 1 (-y.step_mean) y (ν.n p)
    rw [one_smul, NNReal.coe_one, one_mul] at e
    have e' : (S p).b y.is_rat_of (ν.n p) = (S p).b y (ν.n p) := e
    rw [← (S p).offset_factors_through_projection y, e']
  simp only [finite_support_family.height_correction]
  rw [h_approx_bound_24, hs]

theorem eval_decomposition_formula_height_evaluation_decomposition_and_log_bounds {S : ∀ p : place_type_measure_minkowski_constructions L, dense_embedding_data h c p} (ν : finite_support_family S) (y : h.W.M.F) :
    ν.height_correction y = lattice_reindexing_linear_maps S ν.supp y - ∑ p ∈ ν.supp, h.normalized_log_norm_field_ext_galois_submodule p * (S p).b y (ν.n p) := by
  simp only [finite_support_family.height_correction, lattice_reindexing_linear_maps, mul_add, Finset.sum_add_distrib]
  ring

open Classical in
theorem eval_split_support_formula {S : ∀ p : place_type_measure_minkowski_constructions L, dense_embedding_data h c p} (ν poly_eval_exists : finite_support_family S) {cn int_to_rat_coe : Finset (place_type_measure_minkowski_constructions L)} (hd : Disjoint cn int_to_rat_coe)
    (hQ : poly_eval_exists.supp = cn ∪ int_to_rat_coe) (cq_ne_zero : ∀ p ∈ int_to_rat_coe, poly_eval_exists.n p = ν.n p) (derivation_valuation_transfer_from_hypotheses : ∀ p ∈ cn, poly_eval_exists.n p = filtration_data_field_galois_approximation.o)
    (y : h.W.M.F) : poly_eval_exists.height_correction y = lattice_reindexing_linear_maps S (cn ∪ int_to_rat_coe) y - ∑ p ∈ int_to_rat_coe, h.normalized_log_norm_field_ext_galois_submodule p * (S p).b y (ν.n p) := by
  rw [eval_decomposition_formula_height_evaluation_decomposition_and_log_bounds poly_eval_exists y, hQ, Finset.sum_union hd]
  have e1 : ∑ p ∈ cn, h.normalized_log_norm_field_ext_galois_submodule p * (S p).b y (poly_eval_exists.n p) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [derivation_valuation_transfer_from_hypotheses p hp, show (S p).b y filtration_data_field_galois_approximation.o = 0 from (S p).pair_equiv_fin_mul.b_at_origin_is_zero y, mul_zero]
  have e2 : ∑ p ∈ int_to_rat_coe, h.normalized_log_norm_field_ext_galois_submodule p * (S p).b y (poly_eval_exists.n p) = ∑ p ∈ int_to_rat_coe, h.normalized_log_norm_field_ext_galois_submodule p * (S p).b y (ν.n p) :=
    Finset.sum_congr rfl fun p hp => by rw [cq_ne_zero p hp]
  rw [e1, e2, zero_add]

theorem eval_upper_bound_rational (S : ∀ p : place_type_measure_minkowski_constructions L, dense_embedding_data h c p) (s : Finset (place_type_measure_minkowski_constructions L)) {y : h.W.M.F} {R B δ₀ : ℝ}
    (hy : h.IsRat y R B) (hp : norm_from_origin (proj_onto_set y) ≤ δ₀) : lattice_reindexing_linear_maps S s y ≤ B + δ₀ * average_gap S s := by
  have key : ∀ p ∈ s, -(h.normalized_log_norm_field_ext_galois_submodule p * (S p).off y) ≤ h.normalized_log_norm_field_ext_galois_submodule p * (δ₀ * (S p).len) := by
    intro p _
    have e := (S p).offset_lower_bound y hy.mean
    have e2 : norm_from_origin (proj_onto_set y) * (S p).len ≤ δ₀ * (S p).len := mul_le_mul_of_nonneg_right hp (S p).approximation_bound_nonneg
    have eval_rename_sum_inr_eq_aeval_map : -(S p).off y ≤ δ₀ * (S p).len := by linarith
    calc -(h.normalized_log_norm_field_ext_galois_submodule p * (S p).off y) = h.normalized_log_norm_field_ext_galois_submodule p * (-(S p).off y) := by ring
      _ ≤ h.normalized_log_norm_field_ext_galois_submodule p * (δ₀ * (S p).len) := mul_le_mul_of_nonneg_left eval_rename_sum_inr_eq_aeval_map (weight_nonneg_counting_estimate_sieve h p)
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_neg_distrib] at hsum
  have ht : δ₀ * average_gap S s = ∑ p ∈ s, h.normalized_log_norm_field_ext_galois_submodule p * (δ₀ * (S p).len) := by
    unfold average_gap
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  unfold lattice_reindexing_linear_maps
  linarith [hy.ht]

theorem log_inequality_R_prime {R R' δ₀ A : ℝ} (hR : 1 ≤ R) (hδ₀ : 0 < δ₀) (h_pow_le_pow_48 : 20 * δ₀ ≤ 1) (hA : 1 ≤ A) (hR1 : 1 ≤ R')
    (hR' : R' ≤ 3 * R) :
    R' * Real.log (2 * R' / (δ₀ / A)) ≤ 6 * (R * Real.log (R * A / δ₀) ^ 2) := by
  have hRA : 1 ≤ R * A := by nlinarith
  have hX : 20 ≤ R * A / δ₀ := by
    rw [le_div_iff₀ hδ₀]
    nlinarith
  have h_pos_x : 0 < R * A / δ₀ := by linarith
  have e : 2 * R' / (δ₀ / A) = 2 * R' * A / δ₀ := by
    field_simp
  have h1 : 2 * R' / (δ₀ / A) ≤ 6 * (R * A / δ₀) := by
    rw [e, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by nlinarith) hδ₀.le
  have independent_on_Z : 1 ≤ 2 * R' / (δ₀ / A) := by
    rw [e, le_div_iff₀ hδ₀]
    nlinarith
  have hpos : 0 < 2 * R' / (δ₀ / A) := by linarith
  have h_log_nonneg_26 : Real.log (2 * R' / (δ₀ / A)) ≤ Real.log 6 + Real.log (R * A / δ₀) := by
    rw [← Real.log_mul (by norm_num) h_pos_x.ne']
    exact Real.log_le_log hpos h1
  have h_minkowski_approx : Real.log 6 ≤ Real.log (R * A / δ₀) := Real.log_le_log (by norm_num) (by linarith)
  have h_log_x_ge_one : 1 ≤ Real.log (R * A / δ₀) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (R * A / δ₀) := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have h_log_nonneg_59 : 0 ≤ Real.log (2 * R' / (δ₀ / A)) := Real.log_nonneg independent_on_Z
  calc R' * Real.log (2 * R' / (δ₀ / A)) ≤ (3 * R) * (2 * Real.log (R * A / δ₀)) :=
        mul_le_mul hR' (by linarith) h_log_nonneg_59 (by linarith)
    _ = 6 * (R * Real.log (R * A / δ₀)) := by ring
    _ ≤ 6 * (R * Real.log (R * A / δ₀) ^ 2) := by
        have hq : Real.log (R * A / δ₀) ≤ Real.log (R * A / δ₀) ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left hq (by linarith : (0 : ℝ) ≤ R)
        linarith

theorem log_squared_inequality_R2 {R R₂ δ₀ Θ W : ℝ} (hR : 1 ≤ R) (hδ₀ : 0 < δ₀) (h_pow_le_pow_48 : 20 * δ₀ ≤ 1) (hΘ : 0 ≤ Θ)
    (hW : 0 ≤ W) (hR1 : 1 ≤ R₂) (hR₂ : R₂ ≤ 6 * R) :
    R₂ * Real.log (2 * R₂ * (1 + Θ)) ^ 2 ≤ 6 * (R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2) := by
  have hpos : 0 < 2 * R₂ * (1 + Θ) := by positivity
  have hle : 2 * R₂ * (1 + Θ) ≤ R * (1 + Θ + W) / δ₀ := by
    rw [le_div_iff₀ hδ₀]
    calc 2 * R₂ * (1 + Θ) * δ₀ = R₂ * ((1 + Θ) * (2 * δ₀)) := by ring
      _ ≤ (6 * R) * ((1 + Θ) * (2 * δ₀)) := mul_le_mul_of_nonneg_right hR₂ (by positivity)
      _ = R * (1 + Θ) * (12 * δ₀) := by ring
      _ ≤ R * (1 + Θ) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ R * (1 + Θ + W) := by nlinarith
  have h_log_nonneg_59 : 0 ≤ Real.log (2 * R₂ * (1 + Θ)) := Real.log_nonneg (by nlinarith)
  have h_log_finrank_le : Real.log (2 * R₂ * (1 + Θ)) ≤ Real.log (R * (1 + Θ + W) / δ₀) := Real.log_le_log hpos hle
  have hsq : Real.log (2 * R₂ * (1 + Θ)) ^ 2 ≤ Real.log (R * (1 + Θ + W) / δ₀) ^ 2 := by nlinarith
  calc R₂ * Real.log (2 * R₂ * (1 + Θ)) ^ 2 ≤ (6 * R) * Real.log (R * (1 + Θ + W) / δ₀) ^ 2 :=
        mul_le_mul hR₂ hsq (sq_nonneg _) (by linarith)
    _ = 6 * (R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2) := by ring

end height_evaluation_decomposition_and_log_bounds

open Classical in
theorem dense_embedding_data.main_height_estimate_with_frobenius : ∃ C : ℝ, 0 < C ∧ ∀ (h : masking_structure L) (supported_by_K_only : ℝ) (m0 : ℕ), entropy_admissibility h supported_by_K_only m0 →
    ∀ (c : ext_group_action_structure h.toExt) (S : ∀ p : place_type_measure_minkowski_constructions L, dense_embedding_data h c p) (ν poly_eval_exists : finite_support_family S) (cn int_to_rat_coe : Finset (place_type_measure_minkowski_constructions L)),
    Disjoint cn int_to_rat_coe → ν.supp = cn ∪ int_to_rat_coe → poly_eval_exists.supp = cn ∪ int_to_rat_coe → (∀ p ∈ int_to_rat_coe, poly_eval_exists.n p = ν.n p) →
    (∀ p ∈ cn, poly_eval_exists.n p = filtration_data_field_galois_approximation.o) →
    ∀ (yp y_coord y₂ : h.W.M.F) (R B₁ B₂ B₃ δ₀ W : ℝ), 1 ≤ R → h.IsRat yp R B₁ → h.IsRat y_coord R B₂ →
    h.IsRat y₂ R B₃ → norm_from_origin (proj_onto_set yp) ≤ δ₀ → norm_from_origin (proj_onto_set y_coord) ≤ δ₀ → norm_from_origin (proj_onto_set y₂) ≤ δ₀ → 0 < δ₀ →
    20 * δ₀ * (1 + average_gap S (cn ∪ int_to_rat_coe)) ≤ 1 → 0 ≤ W →
    ∑ p ∈ cn ∪ int_to_rat_coe, h.normalized_log_norm_field_ext_galois_submodule p * dist (ν.n p) filtration_data_field_galois_approximation.o ≤ W →
    ∃ p₁ p₂ : h.W.M.F, p₁.step_mean = 0 ∧ p₂.step_mean = 0 ∧
      dist p₁ (yp ⊞₂ y_coord) ≤ 8 * (δ₀ / (1 + average_gap S (cn ∪ int_to_rat_coe) + W)) ∧
      dist p₂ (p₁ ⊞₂ y₂) ≤ 8 * (δ₀ / (1 + average_gap S (cn ∪ int_to_rat_coe) + W)) ∧
      ν.height_correction p₁ ≤ B₁ + B₂ - ∑ p ∈ cn ∪ int_to_rat_coe, h.normalized_log_norm_field_ext_galois_submodule p * ((S p).b yp (ν.n p) + (S p).b y_coord (ν.n p)) +
          (C * supported_by_K_only * R * Real.log (R * (1 + average_gap S (cn ∪ int_to_rat_coe) + W) / δ₀) ^ 2 + 10) ∧
      poly_eval_exists.height_correction p₁ = ν.height_correction p₁ + ∑ p ∈ cn, h.normalized_log_norm_field_ext_galois_submodule p * (S p).b p₁ (ν.n p) ∧
      -(C * supported_by_K_only * R * Real.log (R * (1 + average_gap S (cn ∪ int_to_rat_coe) + W) / δ₀) ^ 2 + 10) ≤
        poly_eval_exists.height_correction p₁ + B₃ - ∑ p ∈ int_to_rat_coe, h.normalized_log_norm_field_ext_galois_submodule p * (S p).b y₂ (ν.n p) +
          ∑ p ∈ int_to_rat_coe, h.normalized_log_norm_field_ext_galois_submodule p * (S p).b p₂ (ν.n p) := by
  obtain ⟨complex_valued_function, hCF, h_floor_le⟩ := dense_embedding_data.sigma_height_lower_bound_uniform (L := L)
  refine ⟨6 * complex_valued_function + 12, by positivity, ?_⟩
  intro h supported_by_K_only m0 hL c S ν poly_eval_exists cn int_to_rat_coe hdisj h_sum_bound_5 h_s_q_le_eta cq_ne_zero derivation_valuation_transfer_from_hypotheses yp y_coord y₂ R B₁ B₂ B₃ δ₀ W hR hyp hyA hy₂ hpp h_28 hp2
    hδ₀ h_j_bound_2 hW sum_erase_bound
  have hm := submodule_measure_validity.sub_unit_trivial h.toExt
  have supported_by_k_3 : 0 ≤ supported_by_K_only := by linarith [hL.hundred]
  have hΘ : 0 ≤ average_gap S (cn ∪ int_to_rat_coe) := height_evaluation_decomposition_and_log_bounds.nonneg_depth_threshold_counting_4 S _
  obtain ⟨Θ, theta_def⟩ : ∃ Θ, Θ = average_gap S (cn ∪ int_to_rat_coe) := ⟨_, rfl⟩
  rw [← theta_def] at h_j_bound_2 hΘ ⊢
  have hA : 1 ≤ 1 + Θ + W := by linarith
  obtain ⟨δ, h_det_eq_6⟩ : ∃ δ, δ = δ₀ / (1 + Θ + W) := ⟨_, rfl⟩
  rw [← h_det_eq_6]
  have h_delta_2 : 0 < δ := by rw [h_det_eq_6]; exact div_pos hδ₀ (by linarith)
  have h_delta_multiplicative : δ * (1 + Θ + W) = δ₀ := by rw [h_det_eq_6]; exact div_mul_cancel₀ δ₀ (by linarith)
  have h_delta_bound_5 : δ ≤ δ₀ := by rw [h_det_eq_6]; exact div_le_self hδ₀.le hA
  have h_pow_le_pow_48 : 20 * δ₀ ≤ 1 := by nlinarith
  have delta_theta_bound : δ₀ * Θ ≤ 1 / 20 := by nlinarith
  have h4 : ∀ x : ℝ, x ≤ W → 4 * δ * (Θ + x) ≤ 4 * δ₀ := by
    intro x hx
    nlinarith [mul_le_mul_of_nonneg_left hx h_delta_2.le]
  have hℓ : 0 ≤ supported_by_K_only * (R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2) := by positivity
  have h_mem_prime_factors : 0 ≤ complex_valued_function * (supported_by_K_only * (R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2)) := by positivity
  obtain ⟨def_delta_applied_term, bound_A_by_F, rescaled_y_flow, -, ad, am, ap, matrix_from_vector_analytic_approximation_and_hat_transform⟩ := dense_embedding_data.rational_point_approximation_spectral_character_approximation S hyp h_delta_2
  obtain ⟨yb, scaled_basis_function, bM, -, norm_cone_card_bound, measurable_bounded_implies_integrable_measurable_bounded_integrability, bp, weighted_j_derivative⟩ := dense_embedding_data.rational_point_approximation_spectral_character_approximation S hyA h_delta_2
  have h_subadditivity_bound := dense_embedding_data.subadditivity_bound_with_log ν hL.box h_delta_2 (by linarith only [hR, h_delta_2] : δ ≤ R + 2 * δ) bound_A_by_F scaled_basis_function rescaled_y_flow bM
  have intermediate_submodule_existence : |(def_delta_applied_term ⊞₂ yb).step_mean| ≤ 4 * δ := by
    have am' := abs_le.1 am
    have abs_bound := abs_le.1 measurable_bounded_implies_integrable_measurable_bounded_integrability
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v]
    exact abs_le.2 ⟨by linarith only [am'.1, abs_bound.1], by linarith only [am'.2, abs_bound.2]⟩
  have growth_bound_from_sequence_and_structure : dist (def_delta_applied_term ⊞₂ yb).is_rat_of (def_delta_applied_term ⊞₂ yb) = |(def_delta_applied_term ⊞₂ yb).step_mean| := symmetry_extension.dist_eq_abs_val hm _
  have d1 : dist (def_delta_applied_term ⊞₂ yb).is_rat_of (yp ⊞₂ y_coord) ≤ 8 * δ := by
    have t1 := dist_triangle (def_delta_applied_term ⊞₂ yb).is_rat_of (def_delta_applied_term ⊞₂ yb) (yp ⊞₂ y_coord)
    have t2 := op_lipschitz def_delta_applied_term yb yp y_coord
    linarith only [t1, t2, growth_bound_from_sequence_and_structure, intermediate_submodule_existence, ad, norm_cone_card_bound]
  have eval_well_defined_3 := height_evaluation_decomposition_and_log_bounds.eval_well_defined_on_support ν (def_delta_applied_term ⊞₂ yb)
  have h_matrix_transform := matrix_from_vector_analytic_approximation_and_hat_transform ν
  have h_weighted_j_deriv := weighted_j_derivative ν
  rw [h_sum_bound_5, ← theta_def] at h_matrix_transform h_weighted_j_deriv
  have eval_decomposition_height := height_evaluation_decomposition_and_log_bounds.eval_decomposition_formula_height_evaluation_decomposition_and_log_bounds ν yp
  have eval_decomposition := height_evaluation_decomposition_and_log_bounds.eval_decomposition_formula_height_evaluation_decomposition_and_log_bounds ν y_coord
  rw [h_sum_bound_5] at eval_decomposition_height eval_decomposition
  have Hyp := height_evaluation_decomposition_and_log_bounds.eval_upper_bound_rational S (cn ∪ int_to_rat_coe) hyp hpp
  have eval_upper_bound := height_evaluation_decomposition_and_log_bounds.eval_upper_bound_rational S (cn ∪ int_to_rat_coe) hyA h_28
  rw [← theta_def] at Hyp eval_upper_bound
  have hsplit : ∑ p ∈ cn ∪ int_to_rat_coe, h.normalized_log_norm_field_ext_galois_submodule p * ((S p).b yp (ν.n p) + (S p).b y_coord (ν.n p)) =
      ∑ p ∈ cn ∪ int_to_rat_coe, h.normalized_log_norm_field_ext_galois_submodule p * (S p).b yp (ν.n p) + ∑ p ∈ cn ∪ int_to_rat_coe, h.normalized_log_norm_field_ext_galois_submodule p * (S p).b y_coord (ν.n p) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => mul_add _ _ _
  have fourier_parity := height_evaluation_decomposition_and_log_bounds.log_inequality_R_prime (R' := R + 2 * δ) hR hδ₀ h_pow_le_pow_48 hA (by linarith only [hR, h_delta_2])
    (by linarith only [hR, h_delta_bound_5, h_pow_le_pow_48])
  rw [← h_det_eq_6] at fourier_parity
  have hj_bound := mul_le_mul_of_nonneg_left fourier_parity supported_by_k_3
  have exists_nonsingular_matrix : ν.height_correction (def_delta_applied_term ⊞₂ yb).is_rat_of ≤ B₁ + B₂ -
      ∑ p ∈ cn ∪ int_to_rat_coe, h.normalized_log_norm_field_ext_galois_submodule p * ((S p).b yp (ν.n p) + (S p).b y_coord (ν.n p)) +
        ((6 * complex_valued_function + 12) * supported_by_K_only * R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2 + 10) := by
    have t := h4 _ sum_erase_bound
    linarith only [eval_well_defined_3, h_subadditivity_bound, h_matrix_transform, h_weighted_j_deriv, t, eval_decomposition_height, eval_decomposition, Hyp, eval_upper_bound, hsplit, hj_bound, delta_theta_bound, h_pow_le_pow_48, hℓ, h_mem_prime_factors]
  have r1 : h.IsRat (def_delta_applied_term ⊞₂ yb).is_rat_of (2 * R + 8 * δ) (h.rat_integral_def (def_delta_applied_term ⊞₂ yb)) :=
    submodule_measure_validity.mono (submodule_measure_validity.is_rat_of (submodule_measure_validity.subadditivity_of_evaluation h.toExt bound_A_by_F scaled_basis_function) (step_function_threshold_probabilistic_independence_bounds.box ⟨rescaled_y_flow.2.1, rescaled_y_flow.2.2⟩ ⟨bM.2.1, bM.2.2⟩))
      (by linarith only [intermediate_submodule_existence]) le_rfl
  have r2 : h.IsRat y₂ (2 * R + 8 * δ) B₃ := submodule_measure_validity.mono hy₂ (by linarith only [hR, h_delta_2]) le_rfl
  obtain ⟨q, h_lie_basis, mul_le_pow_add, -, weighted_matrix_sum, int_to_mv_polynomial_map, qp, bounded_rat_expr⟩ := dense_embedding_data.rational_point_approximation_spectral_character_approximation S r1 h_delta_2
  obtain ⟨z, canonical_lift_to_function, modular_filter_def, -, level_c_preservation, int_matrix_to_rat_integer_matrix_properties, zp, g_function_construction⟩ := dense_embedding_data.rational_point_approximation_spectral_character_approximation S r2 h_delta_2
  have subadditivity_bound := dense_embedding_data.subadditivity_bound_with_log poly_eval_exists hL.box h_delta_2 (by linarith only [hR, h_delta_2] : δ ≤ 2 * R + 8 * δ + 2 * δ) h_lie_basis canonical_lift_to_function mul_le_pow_add modular_filter_def
  have h_step_mean_bound : |(q ⊞₂ z).step_mean| ≤ 4 * δ := by
    have matrix_mult_commutes_with_embedding := abs_le.1 int_to_mv_polynomial_map
    have existence_of_nonvanishing_integral_polynomials := abs_le.1 int_matrix_to_rat_integer_matrix_properties
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v]
    exact abs_le.2 ⟨by linarith only [matrix_mult_commutes_with_embedding.1, existence_of_nonvanishing_integral_polynomials.1], by linarith only [matrix_mult_commutes_with_embedding.2, existence_of_nonvanishing_integral_polynomials.2]⟩
  have theta_map_relation : dist (q ⊞₂ z).is_rat_of (q ⊞₂ z) = |(q ⊞₂ z).step_mean| := symmetry_extension.dist_eq_abs_val hm _
  have d2 : dist (q ⊞₂ z).is_rat_of ((def_delta_applied_term ⊞₂ yb).is_rat_of ⊞₂ y₂) ≤ 8 * δ := by
    have t1 := dist_triangle (q ⊞₂ z).is_rat_of (q ⊞₂ z) ((def_delta_applied_term ⊞₂ yb).is_rat_of ⊞₂ y₂)
    have t2 := op_lipschitz q z (def_delta_applied_term ⊞₂ yb).is_rat_of y₂
    linarith only [t1, t2, theta_map_relation, h_step_mean_bound, weighted_matrix_sum, level_c_preservation]
  have real_inequality_convexity : h.IsRat (q ⊞₂ z).is_rat_of (4 * R + 24 * δ) (h.rat_integral_def (q ⊞₂ z)) :=
    submodule_measure_validity.mono (submodule_measure_validity.is_rat_of (submodule_measure_validity.subadditivity_of_evaluation h.toExt h_lie_basis canonical_lift_to_function) (step_function_threshold_probabilistic_independence_bounds.box ⟨mul_le_pow_add.2.1, mul_le_pow_add.2.2⟩ ⟨modular_filter_def.2.1, modular_filter_def.2.2⟩))
      (by linarith only [h_step_mean_bound]) le_rfl
  have hpr : norm_from_origin (proj_onto_set (q ⊞₂ z).is_rat_of) ≤ 19 * δ₀ := by
    have e1 := weighted_triple_approximation.norm_of_projection_le_self (q ⊞₂ z).is_rat_of (q ⊞₂ z)
    have e2 := masking_structure.subadditivity_spectral_character_approximation h q z
    have eval_rename_sum_inr_eq_aeval_map := weighted_triple_approximation.norm_of_projection_le_self (def_delta_applied_term ⊞₂ yb).is_rat_of (def_delta_applied_term ⊞₂ yb)
    have bounded_rational_projection_from_linear_map := masking_structure.subadditivity_spectral_character_approximation h def_delta_applied_term yb
    linarith only [e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, growth_bound_from_sequence_and_structure, theta_map_relation, intermediate_submodule_existence, h_step_mean_bound, qp, zp, ap, bp, hpp, h_28, hp2, h_delta_bound_5]
  have hfl : norm_from_origin (proj_onto_set (q ⊞₂ z).is_rat_of) * (1 + average_gap S (cn ∪ int_to_rat_coe)) ≤ 1 := by
    rw [← theta_def]
    have t := mul_le_mul_of_nonneg_right hpr (by linarith only [hΘ] : (0 : ℝ) ≤ 1 + Θ)
    linarith only [t, h_j_bound_2]
  have fl := (h_floor_le h supported_by_K_only m0 hL c S (cn ∪ int_to_rat_coe) (q ⊞₂ z).is_rat_of (4 * R + 24 * δ) _ real_inequality_convexity (by linarith only [hR, h_delta_2]) hfl).1
  rw [← theta_def] at fl
  have hF := height_evaluation_decomposition_and_log_bounds.log_squared_inequality_R2 (R₂ := 4 * R + 24 * δ) (W := W) hR hδ₀ h_pow_le_pow_48 hΘ hW
    (by linarith only [hR, h_delta_2]) (by linarith only [hR, h_delta_bound_5, h_pow_le_pow_48])
  have hF' := mul_le_mul_of_nonneg_left hF (by positivity : (0 : ℝ) ≤ complex_valued_function * supported_by_K_only)
  have implies_euclidean_plane := height_evaluation_decomposition_and_log_bounds.log_inequality_R_prime (R' := 2 * R + 8 * δ + 2 * δ) hR hδ₀ h_pow_le_pow_48 hA
    (by linarith only [hR, h_delta_2]) (by linarith only [hR, h_delta_bound_5, h_pow_le_pow_48])
  rw [← h_det_eq_6] at implies_euclidean_plane
  have hj_component := mul_le_mul_of_nonneg_left implies_euclidean_plane supported_by_k_3
  have subgroup_le : ∑ p ∈ cn ∪ int_to_rat_coe, h.normalized_log_norm_field_ext_galois_submodule p * dist (poly_eval_exists.n p) filtration_data_field_galois_approximation.o ≤ W := by
    refine le_trans (Finset.sum_le_sum fun p hp => ?_) sum_erase_bound
    rcases Finset.mem_union.1 hp with hp | hp
    · rw [derivation_valuation_transfer_from_hypotheses p hp, dist_self, mul_zero]
      exact mul_nonneg (height_evaluation_decomposition_and_log_bounds.weight_nonneg_counting_estimate_sieve h p) dist_nonneg
    · rw [cq_ne_zero p hp]
  have h_applied_5 := bounded_rat_expr poly_eval_exists
  have g_construction := g_function_construction poly_eval_exists
  rw [h_s_q_le_eta, ← theta_def] at h_applied_5 g_construction
  have eval_well_defined_2 := height_evaluation_decomposition_and_log_bounds.eval_well_defined_on_support poly_eval_exists (q ⊞₂ z)
  have matrix_relation_for_doubled_vectors := height_evaluation_decomposition_and_log_bounds.eval_split_support_formula ν poly_eval_exists hdisj h_s_q_le_eta cq_ne_zero derivation_valuation_transfer_from_hypotheses (q ⊞₂ z).is_rat_of
  have eval_split_support := height_evaluation_decomposition_and_log_bounds.eval_split_support_formula ν poly_eval_exists hdisj h_s_q_le_eta cq_ne_zero derivation_valuation_transfer_from_hypotheses y₂
  have h_eval_upper_bound := height_evaluation_decomposition_and_log_bounds.eval_upper_bound_rational S (cn ∪ int_to_rat_coe) hy₂ hp2
  rw [← theta_def] at h_eval_upper_bound
  have group_action_bounds := height_evaluation_decomposition_and_log_bounds.eval_split_support_formula ν poly_eval_exists hdisj h_s_q_le_eta cq_ne_zero derivation_valuation_transfer_from_hypotheses (def_delta_applied_term ⊞₂ yb).is_rat_of
  have h_eval_decomposition := height_evaluation_decomposition_and_log_bounds.eval_decomposition_formula_height_evaluation_decomposition_and_log_bounds ν (def_delta_applied_term ⊞₂ yb).is_rat_of
  rw [h_sum_bound_5, Finset.sum_union hdisj] at h_eval_decomposition
  refine ⟨(def_delta_applied_term ⊞₂ yb).is_rat_of, (q ⊞₂ z).is_rat_of, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm _, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm _, d1, d2, exists_nonsingular_matrix, ?_, ?_⟩
  · rw [group_action_bounds, h_eval_decomposition]
    ring
  · have t := h4 _ subgroup_le
    linarith only [fl, hF', matrix_relation_for_doubled_vectors, eval_well_defined_2, subadditivity_bound, h_applied_5, g_construction, t, eval_split_support, h_eval_upper_bound, hj_component, hℓ, h_mem_prime_factors, delta_theta_bound, h_pow_le_pow_48]

end spectral_character_approximation
