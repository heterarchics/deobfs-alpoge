import Mathlib
import Proofs.normalized_log_height_2
import Proofs.elliptic_torsion_bound_2
import Proofs.elliptic_curve_torsion_bound
import Proofs.weierstrass_frame_lambda
import Proofs.dimension_height_bounds
import Proofs.elliptic_torsion_bound
import Proofs.field_instance_existence
import Proofs.division_point_height_bound
import Proofs.witt_vector_projection
import Proofs.additive_valuation_construction
import Proofs.height_one_spectrum_transfer
import Proofs.bivariate_monomial_poly
import Proofs.torsion_bound_dichotomy
import Proofs.torsion_bound_instance

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace elliptic_torsion_conjecture.residue_map_valuation_subring.weierstrass_frame_bound_implications

open elliptic_torsion_conjecture elliptic_torsion_conjecture.F elliptic_torsion_conjecture.G NumberField IsDedekindDomain

def weierstrass_frame_bound_prop : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A →
    ∀ (K : Type) [Field K] [NumberField K], height_bound_hypothesis_elliptic_torsion_conjecture (6 * Module.finrank ℚ K) A B →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : valuation_ring_structure W),
      torsion_valuation_setup W N T → explicit_torsion_bound A B (Module.finrank ℚ K) ^ large_exponent_constant < N → ∀ fr : Frame W,
        fr.H ≤ (explicit_torsion_bound A B (Module.finrank ℚ K) : ℝ) * (Core.height_bound_exponent_core_height_inequality (explicit_torsion_bound A B (Module.finrank ℚ K)) : ℝ) *
          Real.log (6 * N)

theorem weierstrass_bound_from_hypotheses (h_approx_5 : weierstrass_torsion_bound_conjecture_elliptic_curve_torsion_height_bounds) (h_intro_var_43 : G.height_ratio_bound_under_ring_hom_height_bounds_and_derivations_3) (h_bound_50 : G.mahler_measure_nonneg_formula) (spectrum_map_composition_2 : height_bound_for_frame_elliptic_curve_torsion_height_bounds_2) (zmod_two_2 : main_trichotomy_bound) :
    weierstrass_frame_bound_prop := by
  intro A B hA K _ _ hU W _ N T graded_ring_inst hN fr
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hk := explicit_bound_at_least_1024 hA B hd
  have h_pos_n : 0 < N := graded_ring_inst.1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h_pos_n
  have hK0 : fr.frame_lambda_in_torsion_field ≠ 0 := fun h => frame_lambda_nonzero_and_j_invariant.frame_lambda_nonzero fr (congrArg Subtype.val h)
  have hK1 : fr.frame_lambda_in_torsion_field ≠ 1 := fun h => frame_lambda_nonzero_and_j_invariant.frame_lambda_ne_one_frame_lambda_nonzero_and_j_invariant fr (congrArg Subtype.val h)
  let le_E_j : adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field := ⟨fr.frame_lambda_in_torsion_field, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have h_val_bound_13 : le_E_j ≠ 0 := fun h => hK0 (congrArg Subtype.val h)
  have height_zero_one_bound : le_E_j ≠ 1 := fun h => hK1 (congrArg Subtype.val h)
  have finrank_le_2 : Module.finrank ℚ (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) ≤ Module.finrank ℚ (two_torsion_field W) :=
    LinearMap.finrank_le_finrank_of_injective (f := (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field).val.toLinearMap) Subtype.val_injective
  have hd' := h_approx_5 K W
  have h_measure_bound_4 := hU (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) (finrank_le_2.trans hd') le_E_j h_val_bound_13 height_zero_one_bound
  clear hU
  generalize k_def : explicit_torsion_bound A B (Module.finrank ℚ K) = k at *
  have hk' : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have h_log_bound_20 := frame_lambda_nonzero_and_j_invariant.log_six_N_lower_bound h_pos_n
  have hM : (1 : ℝ) ≤ (Core.height_bound_exponent_core_height_inequality k : ℝ) := by
    have : 1 ≤ Core.height_bound_exponent_core_height_inequality k := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hH : fr.H = abs_log_height fr.lam + 1 := rfl
  have hh := dimension_and_height_bounds.abs_log_height_nonneg fr.lam
  have height_bound_with_discriminant_height_and_lattice_definitions : abs_log_height le_E_j = abs_log_height fr.lam := by
    have a := absolute_value_ring_hom_invariant_proof (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) (two_torsion_field W) (algebraMap (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) (two_torsion_field W)) le_E_j
    have b := absolute_value_ring_hom_invariant_proof (two_torsion_field W) (AlgebraicClosure K) (algebraMap (two_torsion_field W) (AlgebraicClosure K)) fr.frame_lambda_in_torsion_field
    have a' : abs_log_height fr.frame_lambda_in_torsion_field = abs_log_height le_E_j := a
    have b' : abs_log_height fr.lam = abs_log_height fr.frame_lambda_in_torsion_field := b
    exact (b'.trans a').symm
  rw [height_bound_with_discriminant_height_and_lattice_definitions] at h_measure_bound_4
  have quadratic_form_real_part_nonnegativity : 1 ≤ Module.finrank ℚ (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) := Module.finrank_pos
  have hfr := h_intro_var_43 (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) (two_torsion_field W) (algebraMap (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) (two_torsion_field W)) le_E_j h_val_bound_13 height_zero_one_bound
  have hr0 := (h_bound_50 (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) le_E_j h_val_bound_13 height_zero_one_bound).1
  have hR := (h_bound_50 (two_torsion_field W) fr.frame_lambda_in_torsion_field hK0 hK1).1
  have h_main_result_4 := spectrum_map_composition_2 K W N T graded_ring_inst fr
  have h_applied_lemma_3 := zmod_two_2 K W N T graded_ring_inst fr k hk
  rw [hH] at h_main_result_4 h_applied_lemma_3 ⊢
  have base_change_fiber : (Module.finrank ℚ (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) : ℝ) * normalized_log_height_elliptic_torsion_conjecture (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) le_E_j ≤
      (Module.finrank ℚ (two_torsion_field W) : ℝ) * normalized_log_height_elliptic_torsion_conjecture (two_torsion_field W) fr.frame_lambda_in_torsion_field := hfr
  generalize Module.finrank ℚ (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) = n0 at *
  generalize Module.finrank ℚ (two_torsion_field W) = d' at *
  generalize Module.finrank ℚ K = d at *
  have h_nonneg_cast : (1 : ℝ) ≤ n0 := by exact_mod_cast quadratic_form_real_part_nonnegativity
  have h_n0_le_d : (n0 : ℝ) ≤ d' := by exact_mod_cast finrank_le_2
  have h_d_prime_le_six_d : (d' : ℝ) ≤ 6 * d := by exact_mod_cast hd'
  rcases h_applied_lemma_3 with h | h | h
  · have : (1 : ℝ) ≤ (Core.height_bound_exponent_core_height_inequality k : ℝ) * Real.log (6 * N) := by nlinarith
    have h2 : (Core.height_bound_exponent_core_height_inequality k : ℝ) ≤ (Core.height_bound_exponent_core_height_inequality k : ℝ) * Real.log (6 * N) := le_mul_of_one_le_right (by linarith) h_log_bound_20
    nlinarith
  · exfalso
    have h1 := frame_lambda_nonzero_and_j_invariant.core_power_bound k hk
    have h2 : (16 * Core.height_bound_exponent_core_height_inequality k ^ 9 : ℕ) < N := lt_of_le_of_lt h1 hN
    have h3 : ((16 * Core.height_bound_exponent_core_height_inequality k ^ 9 : ℕ) : ℝ) < N := by exact_mod_cast h2
    push_cast at h3
    linarith
  · have h_a_le_d : A * (n0 : ℝ) ^ B * (d' : ℝ) ^ 4 ≤ (k : ℝ) / 1024 := by
      have c1 : (n0 : ℝ) ^ B ≤ (d' : ℝ) ^ B := pow_le_pow_left₀ (by linarith) h_n0_le_d B
      have c2 : (d' : ℝ) ^ (B + 4) ≤ (6 * (d : ℝ)) ^ (B + 4) := pow_le_pow_left₀ (by linarith) h_d_prime_le_six_d _
      have matrix_divisibility_implies_subspace_preservation : 1024 * A * (6 * (d : ℝ)) ^ (B + 4) ≤ k := by
        rw [← k_def]; exact Nat.le_ceil _
      have four_element_fin_vector : (0 : ℝ) ≤ (d' : ℝ) ^ 4 := by positivity
      have shifted_cl_index : A * (n0 : ℝ) ^ B * (d' : ℝ) ^ 4 ≤ A * (d' : ℝ) ^ (B + 4) := by
        rw [pow_add, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c1 four_element_fin_vector) (by linarith)
      have main_result_101 : A * (d' : ℝ) ^ (B + 4) ≤ A * (6 * (d : ℝ)) ^ (B + 4) :=
        mul_le_mul_of_nonneg_left c2 (by linarith)
      linarith
    have h_k_nu_le_one : (k : ℝ) * (N : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 := by
      have h_k_pow_six_le : (k : ℝ) ^ 6 ≤ N := by
        have : k ^ 6 ≤ N := le_of_lt (lt_of_le_of_lt
          (Nat.pow_le_pow_right (by omega) (by unfold large_exponent_constant; norm_num)) hN)
        exact_mod_cast this
      have transition_bound : (k : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := by
        calc (k : ℝ) = ((k : ℝ) ^ 6) ^ ((1 : ℝ) / 6) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (by positivity) h_k_pow_six_le (by norm_num)
      have hpos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 6) := by positivity
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
      exact (div_le_one hpos).2 transition_bound
    have linear_le_tower : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
    have exp_le_height_bound : Real.log (2 * N) ≤ Real.log (6 * N) := Real.log_le_log (by linarith) (by linarith)
    have h_r_lt_poly_f : normalized_log_height_elliptic_torsion_conjecture (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) le_E_j ≤ (d' : ℝ) * normalized_log_height_elliptic_torsion_conjecture (two_torsion_field W) fr.frame_lambda_in_torsion_field := by nlinarith
    have key := frame_lambda_nonzero_and_j_invariant.height_bound_inequality_frame_lambda_nonzero_and_j_invariant (A * (n0 : ℝ) ^ B) d' k (Core.height_bound_exponent_core_height_inequality k) ((N : ℝ) ^ (-(1 / 6 : ℝ)))
      (Real.log (2 * N)) (Real.log (6 * N)) (normalized_log_height_elliptic_torsion_conjecture (two_torsion_field W) fr.frame_lambda_in_torsion_field) (normalized_log_height_elliptic_torsion_conjecture (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) le_E_j)
      (normalized_log_discriminant_elliptic_torsion_conjecture (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field)) (abs_log_height fr.lam) (by positivity) (by linarith) h_a_le_d hk' hM (by positivity) h_k_nu_le_one linear_le_tower exp_le_height_bound
      h_log_bound_20 hh hR h_r_lt_poly_f h_main_result_4 h h_measure_bound_4
    have : 0 ≤ abs_log_height fr.lam + 1 := by linarith
    linarith

theorem frame_bound_implies_elliptic_torsion_bound (h_scaled_product_cont : G.computable_predicate_equivalences) (h_poly_coeff_nonneg : weierstrass_frame_bound_prop) : elliptic_curve_torsion_bound_elliptic_torsion_conjecture := by
  intro A B hA K _ _ hU W _ N hS
  by_cases hN : N ≤ explicit_torsion_bound A B (Module.finrank ℚ K) ^ large_exponent_constant
  · exact Or.inl hN
  · right
    rw [not_le] at hN
    obtain ⟨T, hT, hσ⟩ := hS
    have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
    have hk := explicit_bound_at_least_1024 hA B hd
    have h_pos_n : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hN
    have graded_ring_inst : torsion_valuation_setup W N T := ⟨h_pos_n, hT, hσ⟩
    obtain ⟨fr⟩ := field_instance_exists K W
    have h1 := h_poly_coeff_nonneg A B hA K hU W N T graded_ring_inst hN fr
    have hj := frame_lambda_nonzero_and_j_invariant.j_invariant_via_lambda fr
    have h2 := absolute_value_ring_hom_invariant_proof K (AlgebraicClosure K) (algebraMap K _) W.j
    have h3 := h_scaled_product_cont (AlgebraicClosure K) fr.lam (frame_lambda_nonzero_and_j_invariant.frame_lambda_nonzero fr) (frame_lambda_nonzero_and_j_invariant.frame_lambda_ne_one_frame_lambda_nonzero_and_j_invariant fr)
    rw [← hj, h2] at h3
    exact frame_lambda_nonzero_and_j_invariant.log_linear_bound_frame_lambda_nonzero_and_j_invariant _ hk _ _ _ (frame_lambda_nonzero_and_j_invariant.log_six_N_lower_bound h_pos_n) h3 h1

theorem elliptic_torsion_implies_non_cm_bound (h0 : elliptic_curve_torsion_bound_elliptic_torsion_conjecture) : non_cM_curve_bound := by
  intro A B c κ hA hc hκ hIE K _ _ hU W _ N h_span_insert hS
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have pow_bound_lower : (1024 : ℝ) ≤ (explicit_torsion_bound A B (Module.finrank ℚ K) : ℝ) := by
    exact_mod_cast explicit_bound_at_least_1024 hA B hd
  have hdk := dimension_and_height_bounds.dim_le_sin_product_half_width hA B (Module.finrank ℚ K)
  have h_level_bound_3 := hIE K W N h_span_insert hS
  have h_val_bound_13 := h0 A B hA K hU W N hS
  generalize large_exponent_constant = e at h_val_bound_13 ⊢
  set k : ℝ := (explicit_torsion_bound A B (Module.finrank ℚ K) : ℝ) with hk
  have hX : 1 ≤ k ^ e := one_le_pow₀ (by linarith)
  have house_pow_le_pow_house : k ^ (e + 2) = k ^ e * k ^ 2 := pow_add _ _ _
  rw [house_pow_le_pow_house]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero]; positivity
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases h_val_bound_13 with h1 | h2
  · have h_coeff_eq_10 : (N : ℝ) ≤ k ^ e := by rw [hk]; exact_mod_cast h1
    have morphism_evaluation_at_points : k ^ e ≤ 2 * κ * (k ^ e * k ^ 2) := by
      have t1 : (1 : ℝ) ≤ k ^ 2 := one_le_pow₀ (by linarith)
      have t2 : k ^ e ≤ k ^ e * k ^ 2     := le_mul_of_one_le_right (by linarith) t1
      have bound_on_bind_one_pow_lie_lattice_entry_bounds : k ^ e * k ^ 2 ≤ 2 * κ * (k ^ e * k ^ 2) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      exact t2.trans bound_on_bind_one_pow_lie_lattice_entry_bounds
    have jac_det_field : 1 ≤ 2 * κ * (k ^ e * k ^ 2) := hX.trans morphism_evaluation_at_points
    have hZ2 := Real.self_le_rpow_of_one_le jac_det_field (by linarith : (1 : ℝ) ≤ 2 * κ)
    have norm_inv_two_complex_le_one : (1 : ℝ) ≤ 6 * c ^ 2 := by nlinarith
    have hpos : 0 ≤ (2 * κ * (k ^ e *     k ^ 2)) ^ (2 * κ) := by linarith
    nlinarith
  · have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ abs_log_height W.j := dimension_and_height_bounds.abs_log_height_nonneg _
    exact dimension_and_height_bounds.dimension_bound_from_covering N c κ k (k ^ e) _ _ hN' hc hκ (by linarith) hX (by positivity) hdk height_bound_with_discriminant_height_and_lattice_definitions h2 h_level_bound_3

theorem non_cm_bound_plus_hypothesis_implies_main_bound (hA : non_cM_curve_bound) (hIE : torsion_bound_conjecture_instance) : main_bound_proposition := by
  intro A B hA1 K _ _ hU W _ N preservation hs
  exact hA A B ten_to_1800 one_hundred_eighty hA1 (by unfold ten_to_1800; exact one_le_pow₀ (by norm_num)) (by unfold one_hundred_eighty; norm_num) hIE
    K hU W N preservation hs

end elliptic_torsion_conjecture.residue_map_valuation_subring.weierstrass_frame_bound_implications

namespace elliptic_torsion_conjecture.residue_map_valuation_subring

theorem elliptic_torsion_bound_unconditional : elliptic_torsion_conjecture.elliptic_curve_torsion_bound_elliptic_torsion_conjecture :=
  weierstrass_frame_bound_implications.frame_bound_implies_elliptic_torsion_bound elliptic_torsion_conjecture.G.height_inequality_rational_function_holds
    (weierstrass_frame_bound_implications.weierstrass_bound_from_hypotheses elliptic_torsion_conjecture.F.weierstrass_torsion_bound_restated elliptic_torsion_conjecture.G.height_ratio_bound_under_ring_hom_height_bounds_and_derivations_2 elliptic_torsion_conjecture.G.mahler_measure_nonneg_formula_holds elliptic_torsion_conjecture.F.normalized_log_height_frame_bound
      (elliptic_torsion_conjecture.height_bound_implication_chain.prime_ideal_projection_implies_trichotomy_bound elliptic_torsion_conjecture.F.F_property_holds))

theorem non_cm_curve_bound_unconditional : elliptic_torsion_conjecture.non_cM_curve_bound := weierstrass_frame_bound_implications.elliptic_torsion_implies_non_cm_bound elliptic_torsion_bound_unconditional

theorem main_torsion_bound_unconditional : elliptic_torsion_conjecture.main_bound_proposition := weierstrass_frame_bound_implications.non_cm_bound_plus_hypothesis_implies_main_bound non_cm_curve_bound_unconditional elliptic_torsion_conjecture.height_bound_implication_chain.torsion_bound_conjecture_holds_at_10_1800

end elliptic_torsion_conjecture.residue_map_valuation_subring
