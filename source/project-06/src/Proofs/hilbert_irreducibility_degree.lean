import Proofs.iterated_homogenization
import Proofs.root_height_bounds
import Proofs.bivariate_coeff_encoding
import Proofs.house_function_properties
import Proofs.matrix_determinant_bound_2
import Proofs.formal_derivative_properties
import Proofs.shift_eval_degree_bound

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open NumberField Polynomial system_height_transfer
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

namespace irreducibility_preservation_mod_p

theorem hilbert_irreducibility_from_degree_bound {K : Type} [CommRing K] {a N : ℕ} {G : K[X][X]} (hG : weighted_shape_condition a N G) : D.degree_bound_root_height_bounds_3 N (a * N) G :=
  ⟨hG.deg.le, fun i => (hG.wt i).trans (Nat.mul_le_mul_left a (Nat.sub_le N i))⟩

theorem hilbert_irreducibility_field {K : Type} [Field K] {a N : ℕ} {G : K[X][X]} (hG : weighted_shape_condition a N G) : D.nnreal_weighted_index a ((a * N : ℕ) : ℤ) G := by
  intro i hi
  have epsilon_bound_v2 : i ≤ N := by
    by_contra h
    exact hi (coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega))
  have h1 := hG.wt i
  have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel epsilon_bound_v2]
  have h3 : (G.coeff i).natDegree + a * i ≤ a * N := by omega
  exact_mod_cast h3

theorem degree_bound_polynomial_growth {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    D.helper_nat_expression a N d ≤ (30 * a * N ^ 2 * d) ^ 10 := by
  have hw : 1 ≤ a * N ^ 2 := Nat.mul_pos (by omega) (pow_pos (by omega) 2)
  have hNN : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
  have h_beta_nat_multiple : N ≤ a * N ^ 2 := hNN.trans (Nat.le_mul_of_pos_left _ (by omega))
  have haN : a * N ≤ a * N ^ 2 := Nat.mul_le_mul_left a hNN
  have sq_le_a_sq : N ^ 2 ≤ a * N ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have h_an_ge_one : 1 ≤ a * N := Nat.mul_pos (by omega) (by omega)
  have e1 : N - 1 + 1 = N := by omega
  have hS : D.house_bound_coefficient_root_height_bounds_3 a N ≤ 65536 * (a * N ^ 2) ^ 5 := by
    calc D.house_bound_coefficient_root_height_bounds_3 a N = 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4 := rfl
      _ ≤ 64 * (2 * N) ^ 6 * (2 * (a * N)) ^ 4 := by gcongr <;> omega
      _ = 65536 * ((a * N ^ 2) ^ 4 * N ^ 2) := by ring
      _ ≤ 65536 * ((a * N ^ 2) ^ 4 * (a * N ^ 2)) := by gcongr
      _ = 65536 * (a * N ^ 2) ^ 5 := by ring
  have hR : D.dimension_bound_upper a N ≤ 11 * (a * N ^ 2) := by
    unfold D.dimension_bound_upper; rw [e1]; nlinarith
  have h_im_bound : D.dimension_bound_lower a N ≤ 4 * (a * N ^ 2) := by
    unfold D.dimension_bound_lower; rw [e1]; nlinarith
  have hA : (3 * N + 1) * (3 * a * N + 1) ≤ 16 * (a * N ^ 2) := by nlinarith
  have hB : (2 * N + 1) * (2 * a * N + 1) ≤ 9 * (a * N ^ 2) := by nlinarith
  have y_plus_two_pow : a * N ^ 2 ≤ (a * N ^ 2) ^ 5 := Nat.le_self_pow (by norm_num) _
  have h_pow_ge_one : 1 ≤ (a * N ^ 2) ^ 5 := Nat.one_le_pow _ _ hw
  calc D.helper_nat_expression a N d
      = d * ((3 * N + 1) * (3 * a * N + 1) + D.dimension_bound_upper a N) *
          (D.house_bound_coefficient_root_height_bounds_3 a N + (3 * N + 1) * (3 * a * N + 1) + D.dimension_bound_upper a N + 3) +
        d * ((2 * N + 1) * (2 * a * N + 1) + D.dimension_bound_lower a N) *
          (D.house_bound_coefficient_root_height_bounds_3 a N + (2 * N + 1) * (2 * a * N + 1) + D.dimension_bound_lower a N + 3) := rfl
    _ ≤ d * (27 * (a * N ^ 2)) * (65566 * (a * N ^ 2) ^ 5) +
        d * (13 * (a * N ^ 2)) * (65552 * (a * N ^ 2) ^ 5) :=
      add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left d (by omega)) (by omega))
        (Nat.mul_le_mul (Nat.mul_le_mul_left d (by omega)) (by omega))
    _ = 2622458 * (d * (a * N ^ 2) ^ 6) := by ring
    _ ≤ 30 ^ 10 * (d ^ 10 * (a * N ^ 2) ^ 10) :=
      Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul (Nat.le_self_pow (by norm_num) d) (Nat.pow_le_pow_right hw (by norm_num)))
    _ = (30 * a * N ^ 2 * d) ^ 10 := by ring

end irreducibility_preservation_mod_p

open irreducibility_preservation_mod_p in
theorem hilbert_irreducibility_main_irreducibility_height_bounds : irreducibility_preservation_mod_p := by
  have h0 := D.irreducible_wronskian_coprimality
  have hp := D.factorization_derivative_nonvanishing
  intro a N d F _ _ index_type_b_index_type_construction Λ hd ha hN coeff_zero_ne hB hirr
  have hΛ : 0 ≤ Λ := hB.nonneg_s
  have hN1 : 1 ≤ N := by omega
  have hC : 1 ≤ D.house_bound_coefficient_root_height_bounds_3 a N := Nat.succ_le_of_lt (by unfold D.house_bound_coefficient_root_height_bounds_3; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (D.house_bound_coefficient_root_height_bounds_3 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ D.house_bound_coefficient_root_height_bounds_3 a N); linarith
  have special_eigenvector : D.eval_substitute (system_height_transfer.scaled_polynomial a N index_type_b_index_type_construction) = index_type_b_index_type_construction := homogeneous_construction_inverse coeff_zero_ne.deg.le coeff_zero_ne.wt
  obtain ⟨hs_result, h_power_series_eval⟩ := D.height_log_bound_holds_unconditionally a N F (system_height_transfer.scaled_polynomial a N index_type_b_index_type_construction) Λ hΛ (homogeneous_construction_is_monic coeff_zero_ne) (hB.scaled_polynomial a N)
  rw [special_eigenvector] at hs_result h_power_series_eval
  obtain ⟨h_extend_r, h_root_height_bound_3, h_root_height_bound_2, root_height_bound⟩ := D.rank_preservation_via_bounded_house d F hd _ _ (D.big_matrix_root_height_bounds_3 a N index_type_b_index_type_construction) _ hl hs_result
  obtain ⟨lie_algebra_polynomial_separation, h_separation, h_separation_3, polynomial_separation⟩ := D.rank_preservation_via_bounded_house d F hd _ _ (D.small_matrix a N index_type_b_index_type_construction) _ hl h_power_series_eval
  have h_option_equiv_eq := coeff_zero_ne.map (algebraMap (𝓞 F) F)
  obtain ⟨coefficients_result, h_homogeneity_result⟩ := h0 D.irreducible_separability_statement_root_height_bounds_3_3 F N (up index_type_b_index_type_construction) h_option_equiv_eq.monic h_option_equiv_eq.deg hN1 hirr
  obtain ⟨h_obtained_3, -, h_eval_sub, -⟩ := D.main_rank_conjecture_holds a N (𝓞 F) index_type_b_index_type_construction F (algebraMap (𝓞 F) F) hN1 (hilbert_irreducibility_from_degree_bound h_option_equiv_eq)
  have finrank_submodule_x := h_obtained_3 fun u w hu _ hR => coefficients_result u w hu.1 hR
  have h_lt_bound_2 := h_eval_sub fun x y _ hy hxy => h_homogeneity_result x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨h_extend_r * lie_algebra_polynomial_separation, mul_ne_zero h_root_height_bound_3 h_separation, ?_, ?_⟩
  · calc negation_vector (h_extend_r * lie_algebra_polynomial_separation) ≤ negation_vector h_extend_r + negation_vector lie_algebra_polynomial_separation := height_bound_monomial_system.p_adic_mul_le_add _ _
      _ ≤ _ := add_le_add (h_root_height_bound_2.trans (D.real_log_inequality _ _ _ _ Λ hΛ hC))
          (h_separation_3.trans (D.real_log_inequality _ _ _ _ Λ hΛ hC))
      _ = (D.helper_nat_expression a N d : ℝ) * (1 + Λ) := by unfold D.helper_nat_expression; push_cast; ring
      _ ≤ lift_to_extended_index a N d ^ 10 * (1 + Λ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          unfold lift_to_extended_index
          exact_mod_cast degree_bound_polynomial_growth ha hN
  · intro p _ φ h_mul_ne_zero h_intro_26
    have energy_eq : ∀ E : ℤ, ¬ (p : ℤ) ∣ E → (E : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ≠ 0 := fun E hE h =>
      hE ((CharP.intCast_eq_zero_iff (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p E).mp h)
    have rR := root_height_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) φ (energy_eq h_extend_r fun h => h_mul_ne_zero (dvd_mul_of_dvd_left h lie_algebra_polynomial_separation))
    have multiply_by_function_linear_map := polynomial_separation (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) φ (energy_eq lie_algebra_polynomial_separation fun h => h_mul_ne_zero (dvd_mul_of_dvd_right h h_extend_r))
    have point_map_eval := coeff_zero_ne.map φ
    obtain ⟨-, h_witt_2, -, h_witt_vector_2⟩ := D.main_rank_conjecture_holds a N (𝓞 F) index_type_b_index_type_construction (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) φ hN1 (hilbert_irreducibility_from_degree_bound point_map_eval)
    by_contra hni
    rw [point_map_eval.monic.irreducible_iff_natDegree] at hni
    push Not at hni
    obtain ⟨f, g, hf, hg, hfg, rational_in_zmultiples_implies_zero, hg0⟩ := hni fun h1 => by
      have := point_map_eval.deg; rw [h1, natDegree_one] at this; omega
    obtain ⟨gcd_ne_zero, p_j_eq_two_false⟩ := hp D.valuation_factor_preservation_result (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p a N _ f g hfg.symm hf hg (by omega) (by omega)
      point_map_eval.deg h_intro_26 (hilbert_irreducibility_field point_map_eval)
    rcases p_j_eq_two_false with ⟨u, w, hu, hw', hR, kernel_nonzero⟩ | ⟨x, y, hx, hy, hxy, kernel_nonzero⟩
    · have := h_witt_2 gcd_ne_zero u w hu hw' hR kernel_nonzero; omega
    · have := h_witt_vector_2 x y hx hy hxy kernel_nonzero; omega

end bounded_height_framework.irreducibility_height_bounds
