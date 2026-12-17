module
public import Proofs.growth_function_iterates
public import Proofs.transcendence_degree_height_2
public import Proofs.poly_coefficient_norms
public import Proofs.valuation_subring_preservation

@[expose] public section

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.distance_completeness bounded_height_framework.height_bound_valuation_framework bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor

namespace final_lift_implication

theorem monotone_in_g_transcendence_extension_monotone {a g g' : ℕ} {K : Type} [Field K] [CharZero K] {n : ℕ} {z : Fin n → K} (h : g ≤ g')
    (hz : transcendence_basis_extension_property_transcendence_degree_height_bounds a g z) : transcendence_basis_extension_property_transcendence_degree_height_bounds a g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hi, hn, s, hs, w, fun l => property_monotone_degree_transcendence_basis_existence_3_3 h (hw l), hgen⟩

end final_lift_implication

open bounded_height_framework.height_bound_valuation_framework.final_lift_implication in
theorem prop_implication_d_instance : final_lift_implication := by
  intro h_finite_dim_field h_finite_dim a G G' matrix_reduction h_group_cond hSA g K _ _ O n z D c h_deformation hD hz hc hcs h_s_c_ne_zero h_nonzero_points_sum
  have hG : admissible_growth a G := matrix_reduction.1
  obtain ⟨H, h_alg_indep_apply, h_second_component_11, h_nonneg_7⟩ := hcs
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = optionEquivLeft ℤ (Fin n) H := ⟨_, rfl⟩
  have h_log_height_nonneg_2 : Q ≠ 0 := by
    rw [hQ]
    exact fun h => h_alg_indep_apply ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_alg_independent_2, -⟩ := bounded_poly_closure_properties_holds (Fin n) (Fin n) g g 0 0
  have bounded_height_galois : main_estimates_and_descent g Q.trailingCoeff := hQ ▸ (h_alg_independent_2 H h_second_component_11).2 _
  have hc0 : Q.trailingCoeff ≠ 0 := mt Polynomial.trailingCoeff_eq_zero.mp h_log_height_nonneg_2
  have h_trailing_coeff_bound := trailing_coeff_valuation_bound hz hc h_s_c_ne_zero (hQ ▸ (aeval_option_elim_eq_eval2_valuation_subring_preservation z c H).symm.trans h_nonneg_7)
  obtain ⟨p, i, hpb, -, h_selector_def, hpu⟩ := h_finite_dim_field K O n g z Q.trailingCoeff hz hc0 bounded_height_galois h_trailing_coeff_bound
  obtain ⟨-, -, -, -, -, -, -, -, hpd, -⟩ := bounded_poly_closure_properties_holds (Fin n) (Fin n) (g * g + g) (g * g + g) p 0
  obtain ⟨z', hz'⟩ : ∃ z', z' = Function.update z i (aeval z p) := ⟨_, rfl⟩
  have det_ratio_eq : wronskian_determinant_valuation_wronskian_derivation_main D z' = aeval z (pderiv i p) := by rw [hz', (h_finite_dim K n D z).1 hD i, derivation_option_polynomial_evaluation hD]
  have wronskian_valuation_eq : O.valuation (wronskian_determinant_valuation_wronskian_derivation_main D z') = 1 := det_ratio_eq ▸ hpu
  have h_wronskian_ne_zero : wronskian_determinant_valuation_wronskian_derivation_main D z' ≠ 0 := fun h => by rw [h, map_zero] at wronskian_valuation_eq; exact zero_ne_one wronskian_valuation_eq
  obtain ⟨w_chain_witness, D', hD', hchain⟩ := (h_finite_dim K n D z').2 h_wronskian_ne_zero
  obtain ⟨g₁, hg₁⟩ : ∃ g₁, g₁ = 2 * (g * g + g) + 3 := ⟨_, rfl⟩
  have h_iterate_bound_9 : g₁ ≤ G g := by
    have h4 : 4 * (g * g + g + g + 1) ≤ G g :=
      hG.iterate_bound_sum_product (i := 0) (show g ≤ a + g by omega) (show g ≤ a + g by omega)
    omega
  have g1_le_gprime : g₁ ≤ G' g := h_iterate_bound_9.trans (show G^[1] g ≤ G' g from matrix_reduction.le (by norm_num) le_rfl)
  have h_det_norm_lower_bound : G (G (G g₁)) ≤ G' g :=
    (hG.mono (hG.mono (hG.mono h_iterate_bound_9))).trans (show G^[4] g ≤ G' g from matrix_reduction.le (by norm_num) le_rfl)
  have hpz : bounded_dependence_with_constant g₁ z (aeval z p) := property_monotone_degree_transcendence_basis_existence_3_3 (by omega) (bound_from_polynomial_evaluation z hpb)
  have det_nonzero : bounded_dependence_with_constant g₁ z (aeval z (pderiv i p)) := property_monotone_degree_transcendence_basis_existence_3_3 (by omega) (bound_from_polynomial_evaluation z (hpd hpb i))
  have hypothesis_name : ∀ l, bounded_dependence_with_constant g₁ z (z l) := fun l => property_monotone_degree_transcendence_basis_existence_3_3 (by omega) (base_case_size_bound z l)
  have bounded_dependence_4 : ∀ l, bounded_dependence_with_constant g₁ z (z' l) := by
    intro l
    rcases eq_or_ne l i with rfl | hl
    · simpa [hz'] using hpz
    · simpa [hz', Function.update_apply, hl] using hypothesis_name l
  have z_prime_in_o : ∀ l, z' l ∈ O := by
    intro l
    rcases eq_or_ne l i with rfl | hl
    · simpa [hz'] using aeval_in_valuation_subring_mv_poly_coefficient_bounds hz p
    · simpa [hz', Function.update_apply, hl] using hz.2 l
  obtain ⟨h_b_prime, hasFDeriv_re_of_hasDerivAt⟩ := h_group_cond g₁ K n z z' (final_lift_implication.monotone_in_g_transcendence_extension_monotone (by omega) h_deformation) w_chain_witness bounded_dependence_4
  have is_pullback_restricted : ∀ x ∈ O, bounded_dependence_with_constant (G (G g₁)) z' x → ∀ j, D' j x ∈ O := by
    intro x hx hxs j
    have hxz : bounded_dependence_with_constant (G (G (G g₁))) z x := (hasFDeriv_re_of_hasDerivAt (G (G g₁)) (hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 2 g₁) x).2 hxs
    have h_p_divides : ∀ l, Function.update z' j x l ∈ O ∧ bounded_dependence_with_constant (G' g) z (Function.update z' j x l) := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using ⟨hx, property_monotone_degree_transcendence_basis_existence_3_3 h_det_norm_lower_bound hxz⟩
      · simpa [Function.update_apply, hl] using ⟨z_prime_in_o l, property_monotone_degree_transcendence_basis_existence_3_3 g1_le_gprime (bounded_dependence_4 l)⟩
    have hmem : wronskian_determinant_valuation_wronskian_derivation_main D (Function.update z' j x) ∈ O := wronskian_in_valuation_ring D fun l k => h_nonzero_points_sum _ (h_p_divides l).1 (h_p_divides l).2 k
    have hinv : (wronskian_determinant_valuation_wronskian_derivation_main D z')⁻¹ ∈ O := (O.valuation_le_one_iff _).mp (by rw [map_inv₀, wronskian_valuation_eq, inv_one])
    have h3 : D' j x = wronskian_determinant_valuation_wronskian_derivation_main D (Function.update z' j x) * (wronskian_determinant_valuation_wronskian_derivation_main D z')⁻¹ := by
      rw [← (h_finite_dim K n D' z').1 hD' j x, hchain, mul_inv_cancel_right₀ h_wronskian_ne_zero]
    rw [h3]
    exact mul_mem hmem hinv
  have h_val_lt_one_6 : O.valuation (z' i) < 1 := by simpa [hz'] using h_selector_def
  obtain ⟨O', log_height_division_bound, hstab, hdom⟩ := hSA (G g₁) K O n z' D' i h_b_prime hD' ⟨hz.1, z_prime_in_o⟩ h_val_lt_one_6 is_pullback_restricted
  have hto : ∀ x, bounded_dependence_with_constant g₁ z x → bounded_dependence_with_constant (G g₁) z' x := fun x hx => (hasFDeriv_re_of_hasDerivAt g₁ le_rfl x).1 hx
  refine ⟨O', log_height_division_bound, fun j x hx => ?_, fun x hx => hdom x (hto x (property_monotone_degree_transcendence_basis_existence_3_3 (by omega) hx))⟩
  have h_z_in_o : ∀ l, z l ∈ O' := fun l => (hdom (z l) (hto _ (hypothesis_name l))).1 (hz.2 l)
  have h_p_divides : ∀ l, Function.update z j x l ∈ O' := by
    intro l
    rcases eq_or_ne l j with rfl | hl
    · simpa using hx
    · simpa [Function.update_apply, hl] using h_z_in_o l
  have hmem : wronskian_determinant_valuation_wronskian_derivation_main D' (Function.update z j x) ∈ O' := wronskian_in_valuation_ring D' fun l k => hstab k _ (h_p_divides l)
  have h_wronskian_in_o : wronskian_determinant_valuation_wronskian_derivation_main D z' ∈ O' := by rw [det_ratio_eq]; exact (hdom _ (hto _ det_nonzero)).1 (aeval_in_valuation_subring_mv_poly_coefficient_bounds hz _)
  rw [← (h_finite_dim K n D z).1 hD j x, hchain]
  exact mul_mem hmem h_wronskian_in_o

end bounded_height_framework.transcendence_degree_height_bounds
