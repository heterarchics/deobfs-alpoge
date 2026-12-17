module
public import Proofs.rat_point_height_bound

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension.analytic_inequality_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension spectral_character_approximation.matroid_extension.ring_like_structure_on_relation
open scoped NNReal NumberField

namespace logarithmic_bounds

theorem log_one_plus_x_le_two_sqrt_x {w : ℝ} (hw : 0 ≤ w) : Real.log (1 + w) ≤ 2 * Real.sqrt w := by
  have h1 : 0 < Real.sqrt (1 + w) := Real.sqrt_pos.mpr (by linarith)
  have h2 : Real.log (1 + w) = 2 * Real.log (Real.sqrt (1 + w)) := by
    rw [Real.log_sqrt (by linarith)]
    ring
  have h3 := Real.log_le_sub_one_of_pos h1
  have h4 : Real.sqrt (1 + w) ≤ 1 + Real.sqrt w := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hw, Real.sqrt_nonneg w]
  rw [h2]
  linarith

theorem log_one_plus_x_squared_le_four_x {w : ℝ} (hw : 0 ≤ w) : Real.log (1 + w) ^ 2 ≤ 4 * w := by
  have h1 := log_one_plus_x_le_two_sqrt_x hw
  have h0 : 0 ≤ Real.log (1 + w) := Real.log_nonneg (by linarith)
  have h2 : Real.log (1 + w) ^ 2 ≤ (2 * Real.sqrt w) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : (2 * Real.sqrt w) ^ 2 = 4 * w := by
    rw [mul_pow, Real.sq_sqrt hw]
    ring
  linarith

theorem sieve_error_term_bounds {C₀ supported_by_K_only R positive_dot_set Λ b : ℝ} (hC₀ : 0 < C₀) (h_supported_by_k_2 : 1 ≤ supported_by_K_only) (hR : 1 ≤ R) (positive_dot_set_nonneg : 0 ≤ positive_dot_set)
    (h_norm_nonzero : 0 ≤ Λ) (imaginary_part_inequality : 1 ≤ positive_dot_set + 1 + Λ)
    (hb : b ≤ 2 * supported_by_K_only * (positive_dot_set + R * Λ + 1 + 2 * C₀ * supported_by_K_only * R * Λ ^ 2) + (R + 8 * C₀ * supported_by_K_only * R)) :
    b ≤ (12 * C₀ + 7) * supported_by_K_only ^ 2 * R * (positive_dot_set + 1 + Λ) ^ 2 := by
  set a := positive_dot_set + 1 + Λ with ha
  have h_sq_eq : positive_dot_set ≤ a := by linarith only [ha, h_norm_nonzero]
  have h_analytic_at_3 : Λ ≤ a := by linarith only [ha, positive_dot_set_nonneg]
  have r_nonneg : 0 ≤ R := by linarith only [hR]
  have spec_map_comp_eq : 0 ≤ supported_by_K_only := by linarith only [h_supported_by_k_2]
  have ha0 : 0 ≤ a := by linarith only [imaginary_part_inequality]
  set q := supported_by_K_only ^ 2 * R * a ^ 2 with hq
  have hA : a ≤ a ^ 2 := by nlinarith only [imaginary_part_inequality]
  have hcc : supported_by_K_only ≤ supported_by_K_only ^ 2 := by nlinarith only [h_supported_by_k_2]
  have hm : supported_by_K_only * a ≤ supported_by_K_only ^ 2 * a ^ 2 := mul_le_mul hcc hA ha0 (sq_nonneg supported_by_K_only)
  have q_ne_zero_4 : supported_by_K_only ^ 2 * a ^ 2 ≤ q := by
    have e : q = (supported_by_K_only ^ 2 * a ^ 2) * R := by rw [hq]; ring
    rw [e]
    exact le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hR
  have hca : supported_by_K_only * a ≤ q := hm.trans q_ne_zero_4
  have h_support_le_q : supported_by_K_only * R * a ≤ q := by
    have e1 : supported_by_K_only * R * a = R * (supported_by_K_only * a) := by ring
    have e2 : q = R * (supported_by_K_only ^ 2 * a ^ 2) := by rw [hq]; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hm r_nonneg
  have t1 : supported_by_K_only * positive_dot_set ≤ q := (mul_le_mul_of_nonneg_left h_sq_eq spec_map_comp_eq).trans hca
  have t2 : supported_by_K_only * R * Λ ≤ q := (mul_le_mul_of_nonneg_left h_analytic_at_3 (mul_nonneg spec_map_comp_eq r_nonneg)).trans h_support_le_q
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : supported_by_K_only ≤ q := (le_mul_of_one_le_right spec_map_comp_eq imaginary_part_inequality).trans hca
  have symplectic_action_implies_matrix_en : supported_by_K_only ^ 2 * R * Λ ^ 2 ≤ q :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_norm_nonzero h_analytic_at_3 2) (mul_nonneg (sq_nonneg _) r_nonneg)
  have relation_implies_algebraicity_lie_lattice_entry_bounds : supported_by_K_only * R ≤ q := (le_mul_of_one_le_right (mul_nonneg spec_map_comp_eq r_nonneg) imaginary_part_inequality).trans h_support_le_q
  have height_decrease_and_nor_bound_conclusion : R ≤ q := (le_mul_of_one_le_left r_nonneg h_supported_by_k_2).trans relation_implies_algebraicity_lie_lattice_entry_bounds
  have finite_rank_bound_integer_matrix_properties := mul_le_mul_of_nonneg_left symplectic_action_implies_matrix_en hC₀.le
  have h_scaled_ineq := mul_le_mul_of_nonneg_left relation_implies_algebraicity_lie_lattice_entry_bounds hC₀.le
  have e : 2 * supported_by_K_only * (positive_dot_set + R * Λ + 1 + 2 * C₀ * supported_by_K_only * R * Λ ^ 2) + (R + 8 * C₀ * supported_by_K_only * R) =
      2 * (supported_by_K_only * positive_dot_set) + 2 * (supported_by_K_only * R * Λ) + 2 * supported_by_K_only + 4 * (C₀ * (supported_by_K_only ^ 2 * R * Λ ^ 2)) + R +
        8 * (C₀ * (supported_by_K_only * R)) := by ring
  have e' : (12 * C₀ + 7) * supported_by_K_only ^ 2 * R * a ^ 2 = 12 * (C₀ * q) + 7 * q := by rw [hq]; ring
  rw [e']
  rw [e] at hb
  linarith only [hb, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, finite_rank_bound_integer_matrix_properties, height_decrease_and_nor_bound_conclusion, h_scaled_ineq]

end logarithmic_bounds

open logarithmic_bounds in
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] in
theorem exists_constant_for_rat_point_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ (h : masking_structure L) (supported_by_K_only : ℝ) (m0 : ℕ), entropy_admissibility h supported_by_K_only m0 →
    ∀ (p : place_type_measure_minkowski_constructions L) (s : galois_descent_data_galois_descent_heights h p) (x : h.W.M.F) (R B growth_bound_schwarz δ : ℝ), 1 ≤ R → 0 < δ → δ ≤ 1 →
      s.edge_length ≤ growth_bound_schwarz → h.IsRat x R (B + R * Real.log (2 * R * (1 + h.normalized_log_norm_field_ext_galois_submodule p * growth_bound_schwarz) / δ)) →
      norm_from_origin (proj_onto_set x) * (1 + h.normalized_log_norm_field_ext_galois_submodule p * growth_bound_schwarz) ≤ δ →
      (h.pair_equiv_fin_mul p).b ((construct_from_ext h.toExt).φ x) s.def_height_bounds_and_constructions_3 ≤
        C * supported_by_K_only ^ 2 * R * (max B 0 + 1 + Real.log (2 * R * (1 + growth_bound_schwarz) / δ)) ^ 2 := by
  obtain ⟨C₀, hC₀, H⟩ := rat_point_height_bound (L := L)
  refine ⟨12 * C₀ + 7, by linarith only [hC₀], ?_⟩
  intro h supported_by_K_only m0 hL p s x R B growth_bound_schwarz δ hR hδ hδ1 hlen hx h_red
  set w := h.normalized_log_norm_field_ext_galois_submodule p with h_w_def
  have supported_by_k_3 : 100 ≤ supported_by_K_only := hL.hundred
  have spec_map_comp_eq : 0 ≤ supported_by_K_only := by linarith only [supported_by_k_3]
  have r_nonneg : 0 ≤ R := by linarith only [hR]
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card h.D :=
    Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr h.b.index_nonempty)
  have hdc : (Fintype.card h.D : ℝ) ≤ supported_by_K_only := hL.norm_le_total_norm
  have hP2 : (2 : ℝ) ≤ (p.1.P : ℕ) := by exact_mod_cast p.1.P.2.two_le
  have log_witness_bound : Real.log 2 ≤ Real.log (p.1.P : ℕ) := Real.log_le_log (by norm_num) hP2
  have h_log_two_nonneg : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith only [this]
  have h_wd_eq : w = Real.log (p.1.P : ℕ) / Fintype.card h.D := rfl
  have moller_character_formula : (0 : ℝ) < Fintype.card h.D := by linarith only [moller_column_decomposition]
  have hw0 : 0 < w := by
    rw [h_wd_eq]
    exact div_pos (by linarith only [h_log_two_nonneg, log_witness_bound]) moller_character_formula
  have hwc : 1 ≤ 2 * supported_by_K_only * w := by
    rw [h_wd_eq, mul_div_assoc', le_div_iff₀ moller_character_formula]
    have := mul_le_mul_of_nonneg_left (le_of_lt (h_log_two_nonneg.trans_le log_witness_bound)) spec_map_comp_eq
    linarith only [this, hdc]
  have hlen0 : 0 ≤ s.edge_length := s.approximation_bound_nonneg
  have h_integrality_bounded : 0 ≤ growth_bound_schwarz := le_trans hlen0 hlen
  have h_nonneg_embedding : 0 ≤ w * growth_bound_schwarz := mul_nonneg hw0.le h_integrality_bounded
  have h_edge_nonneg : 0 ≤ w * s.edge_length := mul_nonneg hw0.le hlen0
  have hwl : w * s.edge_length ≤ w * growth_bound_schwarz := mul_le_mul_of_nonneg_left hlen hw0.le
  have h_norm_sq_eq_bilinear : norm_from_origin (proj_onto_set x) * (1 + w * s.edge_length) ≤ 1 := by
    have quadratic_form_real_part_nonnegativity : 0 ≤ norm_from_origin (proj_onto_set x) := norm_nonneg_normed_cone_structure_3 _
    have h2 : norm_from_origin (proj_onto_set x) * (1 + w * s.edge_length) ≤ norm_from_origin (proj_onto_set x) * (1 + w * growth_bound_schwarz) :=
      mul_le_mul_of_nonneg_left (by linarith only [hwl]) quadratic_form_real_part_nonnegativity
    linarith only [h2, h_red, hδ1]
  have key := H h supported_by_K_only m0 hL p s x R _ hx hR h_norm_sq_eq_bilinear
  set Λ := Real.log (2 * R * (1 + growth_bound_schwarz) / δ) with lambda_def
  set ℓ := Real.log (1 + w) with ell_def
  set l1 := Real.log (2 * R * (1 + w * growth_bound_schwarz) / δ) with h_l1_def
  set choice_q_H_pi_bound := Real.log (2 * R * (1 + w * s.edge_length)) with eq_log_def
  have r_le_r_mul : R ≤ R * (1 + growth_bound_schwarz) := le_mul_of_one_le_right r_nonneg (by linarith only [h_integrality_bounded])
  have two_le_ratio : 2 ≤ 2 * R * (1 + growth_bound_schwarz) / δ := by
    rw [le_div_iff₀ hδ]
    nlinarith only [r_le_r_mul, hδ1, hR]
  have h_norm_nonzero : 0 ≤ Λ := Real.log_nonneg (by linarith only [two_le_ratio])
  have nonneg_l : 0 ≤ ℓ := Real.log_nonneg (by linarith only [hw0])
  have h_le_w : ℓ ≤ w := by
    have := Real.log_le_sub_one_of_pos (by linarith only [hw0] : (0 : ℝ) < 1 + w)
    linarith only [this]
  have height_bound_10 : ℓ ^ 2 ≤ 4 * w := log_one_plus_x_squared_le_four_x hw0.le
  have pow_pow_pos : 0 < 2 * R * (1 + w * growth_bound_schwarz) := by nlinarith only [h_nonneg_embedding, hR]
  have l_ne_one : l1 ≤ Λ + ℓ := by
    rw [h_l1_def, lambda_def, ell_def, ← Real.log_mul (by linarith only [two_le_ratio]) (by linarith only [hw0])]
    apply Real.log_le_log (div_pos pow_pow_pos hδ)
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hδ]
    have : 0 ≤ 2 * R * (w + growth_bound_schwarz) := mul_nonneg (by linarith only [hR]) (by linarith only [hw0, h_integrality_bounded])
    nlinarith only [this]
  have index_ratio : 1 ≤ 2 * R * (1 + w * s.edge_length) := by
    have : 0 ≤ R * (w * s.edge_length) := mul_nonneg r_nonneg h_edge_nonneg
    nlinarith only [this, hR]
  have h_log_two_nonneg_3 : 0 ≤ choice_q_H_pi_bound := Real.log_nonneg index_ratio
  have log_two_le_one : choice_q_H_pi_bound ≤ l1 := by
    apply Real.log_le_log (by linarith only [index_ratio])
    rw [le_div_iff₀ hδ]
    have h3 := mul_le_mul_of_nonneg_left hwl (by linarith only [hR] : (0 : ℝ) ≤ 2 * R)
    have h4 : 0 ≤ 2 * R * (1 + w * s.edge_length) * (1 - δ) :=
      mul_nonneg (by linarith only [index_ratio]) (by linarith only [hδ1])
    nlinarith only [h3, h4]
  have q_times_h1_sq_bound : choice_q_H_pi_bound ^ 2 ≤ 2 * Λ ^ 2 + 8 * w := by
    have h1 : choice_q_H_pi_bound ^ 2 ≤ (Λ + ℓ) ^ 2 := pow_le_pow_left₀ h_log_two_nonneg_3 (log_two_le_one.trans l_ne_one) 2
    nlinarith only [h1, sq_nonneg (Λ - ℓ), height_bound_10]
  have d_pow_d_pos : B ≤ max B 0 := le_max_left _ _
  have positive_dot_set_nonneg : 0 ≤ max B 0 := le_max_right _ _
  set b := (h.pair_equiv_fin_mul p).b ((construct_from_ext h.toExt).φ x) s.def_height_bounds_and_constructions_3 with b_def_2
  have h_c0_r_nonneg : 0 ≤ C₀ * supported_by_K_only * R := mul_nonneg (mul_nonneg hC₀.le spec_map_comp_eq) r_nonneg
  have log_height_nonneg : 0 ≤ max B 0 + R * Λ + 1 + 2 * C₀ * supported_by_K_only * R * Λ ^ 2 := by
    have h1 : 0 ≤ R * Λ := mul_nonneg r_nonneg h_norm_nonzero
    have h2 : 0 ≤ C₀ * supported_by_K_only * R * Λ ^ 2 := mul_nonneg h_c0_r_nonneg (sq_nonneg _)
    linarith only [h1, h2, positive_dot_set_nonneg]
  have hwb : w * b ≤ (max B 0 + R * Λ + 1 + 2 * C₀ * supported_by_K_only * R * Λ ^ 2) + w * (R + 8 * C₀ * supported_by_K_only * R) := by
    have e1 : R * l1 ≤ R * Λ + R * w := by
      have h1 : l1 ≤ Λ + w := by linarith only [l_ne_one, h_le_w]
      have h2 := mul_le_mul_of_nonneg_left h1 r_nonneg
      linarith only [h2, mul_add R Λ w]
    have e2 : C₀ * supported_by_K_only * R * choice_q_H_pi_bound ^ 2 ≤ C₀ * supported_by_K_only * R * (2 * Λ ^ 2 + 8 * w) :=
      mul_le_mul_of_nonneg_left q_times_h1_sq_bound h_c0_r_nonneg
    nlinarith only [key, e1, e2, d_pow_d_pos]
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : b ≤ 2 * supported_by_K_only * (max B 0 + R * Λ + 1 + 2 * C₀ * supported_by_K_only * R * Λ ^ 2) + (R + 8 * C₀ * supported_by_K_only * R) := by
    have h1 := le_mul_of_one_le_left log_height_nonneg hwc
    have h2 : w * b ≤ w * (2 * supported_by_K_only * (max B 0 + R * Λ + 1 + 2 * C₀ * supported_by_K_only * R * Λ ^ 2) +
        (R + 8 * C₀ * supported_by_K_only * R)) := by nlinarith only [hwb, h1]
    exact le_of_mul_le_mul_left h2 hw0
  have h_supported_by_k_2 : 1 ≤ supported_by_K_only := by linarith only [supported_by_k_3]
  have imaginary_part_inequality : 1 ≤ max B 0 + 1 + Λ := by linarith only [positive_dot_set_nonneg, h_norm_nonzero]
  exact sieve_error_term_bounds hC₀ h_supported_by_k_2 hR positive_dot_set_nonneg h_norm_nonzero imaginary_part_inequality homogeneous_poly_eval_bound_galois_valuation_analytic_structure

end spectral_character_approximation.matroid_extension.analytic_inequality_bounds
