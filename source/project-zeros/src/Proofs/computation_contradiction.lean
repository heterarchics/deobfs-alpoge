module

public import Proofs.good_sum_decomposition
public import Proofs.good_set_existence
public import Proofs.counting_bound
public import Proofs.valuation_step_lift
public import Proofs.box_circuit_complexity
import Proofs.delta_extension_reindex
import Proofs.multi_step_commutation

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure complex_parameter_structure (𝓛 : complex_structure_circuit_complexity_encoding) (V : Val) (dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame) (p : box_parameter)
    (y k₀ k₁ r h h₀ x n_complement c₁ c m complement_wrt_subalgebra_sup g m₁ m₃ b w eta_to_fourth : ℕ) : Prop where
  hr : r = 1 + k₀ + (𝓛.H + 1) * k₁ + 1 + (𝓛.H + 1) * p.bounded_complexity_in_range
  hh : h = h₀ * 2 ^ 𝓛.T + 1
  H0 : dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H 0 = h
  H1 : dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H (1 + k₀ + (𝓛.H + 1) * k₁) = h
  H2 : dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H (r - 1) = h
  Hw : ∀ j, dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H j < 2 ^ w
  ok : V.valid_encoding_structure_conditional_midpoint_protocol dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D 0 r
  choice_2_aI1_n1_le_k0_2T : card V.taylor_coefficient_matrix * 2 ^ V.a ≤ 2 ^ b
  choice_a_n1_bound : 2 * dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D < 2 ^ b
  cells : 𝓛.H + 1 ≤ 2 ^ 𝓛.b
  T_ge_ten_pow_eight : 10 ^ 8 ≤ 𝓛.T
  block_count_from_fintype : 𝓛.b ≤ 𝓛.T
  x1 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.integral_valuation_lift + 1) + (n_complement + 1) * (card 𝓛.height_pi_product + 1)) * 𝓛.T ^ 5 ≤ x
  c0_prime_bound : x ≤ 2 ^ 𝓛.T
  faces : p.S ≤ card 𝓛.type_d
  size : 20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * (p.s + card 𝓛.type_d) +
    10 ^ 4 * 2 ^ 𝓛.l * ((n_complement + 𝓛.l + 𝓛.H + 2) * card 𝓛.height_pi_product + (𝓛.l + 2) * card 𝓛.triple_coproduct_type) ≤ eta_to_fourth
  period_matrix_col0 : (10 ^ 5 * (eta_to_fourth + 2 ^ b) * (b + 1) ^ 3 + 1) * 2 ^ (b + 𝓛.T) + dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D < 2 ^ w
  multivariate_eval : 10 ^ 7 * (10 ^ 5 * (eta_to_fourth + 2 ^ b) * (b + 1) ^ 4 + r * (𝓛.T + r + 1) * (w + r + 1) + h₀ +
    card 𝓛.place_type_measure_minkowski_constructions + 𝓛.T) ≤ y
  constraint_bound : 3 * x * 𝓛.T ^ 2 + (𝓛.H + 1) * p.α + 𝓛.T ≤ 2 ^ (𝓛.l + 1) * 𝓛.rescale_modulus
  c1 : h / dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D + 1 ≤ c₁
  g1 : (𝓛.k₀ + card 𝓛.triple_coproduct_type * 2 ^ (𝓛.l + 1) + card 𝓛.height_pi_product * 2 ^ 𝓛.l) * 2 ^ 𝓛.T ≤ g
  card_bound_x : card 𝓛.W_x_T_l * (card 𝓛.subexponential_growth * 2 ^ (𝓛.l + 1) + complement_wrt_subalgebra_sup) * 2 ^ 𝓛.T + m₃ ≤ m₁
  constraint_bound_2 : (𝓛.H + 3) * (g + m₁) ≤ c
  m3_upper_bound : (m + p.cm) * 2 ^ 𝓛.T + h / dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D + 1 ≤ m₃
  h_bound_102 : (𝓛.H + 4) * (g + m₃) + dual_pair_condition_orthogonal_partial_sums_bilinear_forms.s ≤ h
  acc : 64 * r * 2 ^ (card 𝓛.height_pi_product * 2 ^ 𝓛.l * 2 ^ 𝓛.T) ≤ 2 ^ dual_pair_condition_orthogonal_partial_sums_bilinear_forms.s
  defect_term : 4 * r * (2 * (dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D * h) + 1) ^ r * 2 ^ ((𝓛.k₀ + card 𝓛.triple_coproduct_type * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) *
    (h + r + card 𝓛.height_pi_product * 2 ^ 𝓛.l * 2 ^ 𝓛.T + 9) < 2 ^ dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Δ

section
open multi_step_construction
variable {𝓛 : complex_structure_circuit_complexity_encoding} {V : Val} {dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame} {p : box_parameter}
  {y k₀ k₁ r h h₀ x n_complement c₁ c m complement_wrt_subalgebra_sup g m₁ m₃ b w eta_to_fourth : ℕ}
  (n : complex_parameter_structure 𝓛 V dual_pair_condition_orthogonal_partial_sums_bilinear_forms p y k₀ k₁ r h h₀ x n_complement c₁ c m complement_wrt_subalgebra_sup g m₁ m₃ b w eta_to_fourth)
include n

private lemma complex_parameter_structure.exists_computation_with_evaluation (hψ : 𝓛.good_key_property) (hn : 𝓛.bounded_collision_scheme n_complement)
    {polarization_compatibility_structure : Fin (𝓛.H + 1) → (bool_vec 𝓛.T → 𝓛.type_c ⊕ Bool × 𝓛.type_d → F) → valuation_and_derivative_properties}
    (hB : ∀ j, expressible_by_small_shifted_circuit_single (p.s + card 𝓛.type_d) p.α (polarization_compatibility_structure j)) :
    ∃ U : (bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F) → valuation_and_derivative_properties, @expressible_by_small_shifted_circuit Val.sub_base_case _ _ y U ∧ ∀ well_typed_assignment : good_pairing_structure 𝓛 x, ∃ δ : delta_function_type 𝓛, ∀ xl neg_twice_imag_part,
      phi_from_scaled dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H 1 (def_sup_weighted_function h * U (extract_from_word δ xl neg_twice_imag_part)) = of_submodule (xl = neg_twice_imag_part) / 2 +
        phi_from_scaled dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H r (def_sup_weighted_function h * well_typed_assignment.submodule_x (feasible_set_def δ) (fun j z a b => polarization_compatibility_structure j (min_add_x z a b)) xl neg_twice_imag_part) := by
  obtain ⟨Ψ, hΨ, approximation_bound_3⟩ := valuation_iteration_lift (H := dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H) (h₀ := h₀) (w := w) (by rw [n.hr]; omega)
    (n.H0.trans n.hh) (n.H2.trans n.H0.symm) n.Hw n.period_matrix_col0 (by have := n.choice_a_n1_bound; omega)
    (valuation_step_bound n.ok n.choice_2_aI1_n1_le_k0_2T n.choice_a_n1_bound ((main_counting_bound_circuit_complexity_encoding (c := n_complement) hψ hn n.cells n.T_ge_ten_pow_eight n.block_count_from_fintype n.x1 n.c0_prime_bound polarization_compatibility_structure hB).mono
      n.size le_rfl fun _ _ => rfl))
  obtain ⟨U, hU, C_eps_plus_T_pow_plus_r2_term_plus_exp⟩ := existence_of_approximation_structure (h₀ := h₀) (y := y) hΨ n.constraint_bound
    (by
      have := n.multivariate_eval; have := n.T_ge_ten_pow_eight
      rw [show 10 ^ 5 * (eta_to_fourth + 2 ^ b) * (b + 1) ^ 3 * (b + 1) =
        10 ^ 5 * (eta_to_fourth + 2 ^ b) * (b + 1) ^ 4 by ring]
      omega)
  refine ⟨U, hU, fun well_typed_assignment => ?_⟩
  obtain ⟨δ, hδ⟩ := C_eps_plus_T_pow_plus_r2_term_plus_exp well_typed_assignment
  refine ⟨δ, fun xl neg_twice_imag_part => ?_⟩
  have hs : def_sup_weighted_function h = single_element_monomial (Finsupp.single 0 (dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H 0 : ℤ)) := by rw [n.H0]; rfl
  rw [hδ, hs, partial_sum_single_term (by rw [n.H0, n.hh]; omega), ← hs]
  push_cast
  rw [approximation_bound_3, conditional_swap_eval, conditional_swap_eval, if_pos rfl, if_neg one_ne_zero, delta_extension_reindex_agreement, ← hs, n.H0, n.hh,
    pow_succ]
  by_cases hx : xl = neg_twice_imag_part <;> simp [hx] <;> field_simp <;> ring

private lemma complex_parameter_structure.split {E : (𝓛.index_type_third_coproduct → F) → valuation_and_derivative_properties} (hψ : 𝓛.good_key_property) {U : (bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F) → valuation_and_derivative_properties}
    {well_typed_assignment : good_pairing_structure 𝓛 x}
    (H : ∀ L : (bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F) → valuation_and_derivative_properties, (∀ z, support_in_range 0 1 (L z)) → ∑ z, norm_from_origin dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (L z) ≤ 2 ^ c₁ →
      approx_mod_integer (2 * k₀ / 2 ^ dual_pair_condition_orthogonal_partial_sums_bilinear_forms.s) (phi_from_scaled dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H 1 (∑ z, L z * U z))
        (phi_from_scaled dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H (1 + k₀) (∑ z, L z * ∑ κ, of_submodule (well_typed_assignment.good κ) * (well_typed_assignment.existence_of_bound_constants κ).val E (𝓛.reindex_fn z))))
    (δ : delta_function_type 𝓛) (xl neg_twice_imag_part : 𝓛.type_e) :
    approx_mod_integer (2 * k₀ / 2 ^ dual_pair_condition_orthogonal_partial_sums_bilinear_forms.s) (phi_from_scaled dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H 1 (def_sup_weighted_function h * U (extract_from_word δ xl neg_twice_imag_part))) (phi_from_scaled dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H (1 + k₀)
      (def_sup_weighted_function h * well_typed_assignment.submodule_x (feasible_set_def δ) (fun _ z a b => 𝓛.div_nat_map (product_of_evaluations_circuit_complexity_encoding E) z * of_submodule (a = b)) xl neg_twice_imag_part)) := by
  have hL := H (fun z => of_submodule (z = extract_from_word δ xl neg_twice_imag_part) * def_sup_weighted_function h)
    (fun z => (is_sign_type_value.of_submodule _).bounded_complexity_in_range.mul (base_case_multi_step_construction h))
    (by
      rw [Finset.sum_eq_single (extract_from_word δ xl neg_twice_imag_part) (fun z _ hz => by simp [negative_eq_zero hz]) (by simp)]
      simpa using valuation_monotone_pow (valuation_of_multi_step_construction dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D_positive h) n.c1)
  simp only [mul_assoc, indicator_delta_right] at hL
  rw [good_sum_decomposition_circuit_complexity_encoding_3 well_typed_assignment hψ n.cells E] at hL
  have e (s : F) : (fun g p => 𝓛.reindex_fn (extract_from_word δ xl neg_twice_imag_part) (g, .inl p.1) (Fin.cons s p.2)) =
      if s = 0 then xl else neg_twice_imag_part := conditional_swap_eval δ xl neg_twice_imag_part s
  rwa [e, e, if_pos rfl, if_neg one_ne_zero] at hL
end

open multi_step_construction in
theorem main_contradiction_theorem {𝓛 : complex_structure_circuit_complexity_encoding} {V : Val} {dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame} {p : box_parameter}
    {y k₀ k₁ r h h₀ x n_complement c₁ c m complement_wrt_subalgebra_sup g m₁ m₃ b w eta_to_fourth : ℕ}
    (n : complex_parameter_structure 𝓛 V dual_pair_condition_orthogonal_partial_sums_bilinear_forms p y k₀ k₁ r h h₀ x n_complement c₁ c m complement_wrt_subalgebra_sup g m₁ m₃ b w eta_to_fourth) {E : (𝓛.index_type_third_coproduct → F) → valuation_and_derivative_properties}
    (hψ : 𝓛.good_key_property)
    (hn : 𝓛.bounded_collision_scheme n_complement) (hE : ∀ z, norm_from_origin dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (E z) ≤ 2 ^ complement_wrt_subalgebra_sup ∧ support_in_range 0 (1 + k₀) (E z))
    (iterated_ultrafilter_prod : ∀ f : (bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F) → valuation_and_derivative_properties, @expressible_by_small_shifted_circuit Val.sub_base_case _ _ y f →
      ∃ well_typed_assignment : good_pairing_structure 𝓛 x, ∀ L : (bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F) → valuation_and_derivative_properties, (∀ z, support_in_range 0 1 (L z)) →
        ∑ z, norm_from_origin dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (L z) ≤ 2 ^ c₁ →
        approx_mod_integer (2 * k₀ / 2 ^ dual_pair_condition_orthogonal_partial_sums_bilinear_forms.s) (phi_from_scaled dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H 1 (∑ z, L z * f z))
          (phi_from_scaled dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H (1 + k₀) (∑ z, L z * ∑ κ, of_submodule (well_typed_assignment.good κ) * (well_typed_assignment.existence_of_bound_constants κ).val E (𝓛.reindex_fn z))))
    (cells : ∀ j : Fin (𝓛.H + 1),
      box_decomposition_property dual_pair_condition_orthogonal_partial_sums_bilinear_forms 𝓛 E h (1 + k₀ + j * k₁) k₁ c m (1 + k₀ + (𝓛.H + 1) * k₁ + 1) r p) : False := by
  unfold box_decomposition_property at cells
  choose mid hR hM hB using cells
  have hj (j : Fin (𝓛.H + 1)) k : j * k + k ≤ (𝓛.H + 1) * k := by nlinarith [j.2]
  have := n.m3_upper_bound; have := n.card_bound_x; have := n.h_bound_102; have := Nat.zero_le (h / dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D); have := n.hr
  have hb_ne_zero := fun j : Fin (𝓛.H + 1) => (hB j (1 + k₀ + (𝓛.H + 1) * k₁ + 1 + j * p.bounded_complexity_in_range)
    (Nat.le_add_right _ _) (by have := hj j p.bounded_complexity_in_range; omega)).box_expand 𝓛.type_d n.faces
  choose polarization_compatibility_structure h_sq_eq h_polarization log_height_bound_7 using hb_ne_zero
  obtain ⟨U, hU, h_analytic_at_5⟩ := n.exists_computation_with_evaluation hψ hn h_sq_eq
  obtain ⟨well_typed_assignment, h_t_2⟩ := iterated_ultrafilter_prod U hU
  obtain ⟨δ, hδ⟩ := h_analytic_at_5 well_typed_assignment
  have hT := Nat.mul_le_mul (Nat.le_add_right m p.cm) (le_refl (2 ^ 𝓛.T))
  have hT' := Nat.mul_le_mul (Nat.le_add_left p.cm m) (le_refl (2 ^ 𝓛.T))
  have im_lower_bound_relaxation : (𝓛.H + 4) * (g + m₃) = (𝓛.H + 3) * (g + m₃) + (g + m₃) := by ring
  have hg : card 𝓛.type_g ≤ 2 ^ g :=
    cardinality_of_function_type_g ▸ Nat.pow_le_pow_right two_pos
      ((Nat.mul_le_mul (Nat.le_add_right _ _) le_rfl).trans n.g1)
  have hS : card 𝓛.type_e ≤ 2 ^ g :=
    cardinality_of_function_type_e ▸ Nat.pow_le_pow_right two_pos
      ((Nat.mul_le_mul (Nat.le_add_left _ _) le_rfl).trans n.g1)
  have nm : ∀ k, m * 2 ^ 𝓛.T ≤ k → ∀ j z (a b : bool_vec 𝓛.T → 𝓛.type_d → F),
      norm_from_origin dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (mid j z * of_submodule (a = b)) ≤ 2 ^ k := fun k hk j z a b =>
    mul_valuation_left_bound (valuation_monotone_pow (hM j z).1 hk) (is_sign_type_value.of_submodule _)
  obtain ⟨A, h_twenty_over_r_lt_a, prod_in_weight_submodule, h_chart_def⟩ := matrix_rank_approximation_composition_multi_step_construction_3 (r := r)
    (fun xl neg_twice_imag_part => by have := n.split hψ h_t_2 δ xl neg_twice_imag_part; rwa [hδ, n.hr] at this)
    (main_approximation_bound_multi_step_construction well_typed_assignment (feasible_set_def δ) h (r := r) (fun j => diagonal_embedding_multi_step_construction (hR j)) (by omega) (by omega)
      (fun j z a b => (property_preservation_under_composition (fun z => (hE z).2) z).mul (is_sign_type_value.of_submodule _).bounded_complexity_in_range)
      (fun j z a b => (hM j z).2.mul (is_sign_type_value.of_submodule _).bounded_complexity_in_range)
      (fun j z a b => mul_valuation_left_bound (valuation_monotone_pow (norm_bound_of_composed_map (fun z => (hE z).1) z) (by omega))
        (is_sign_type_value.of_submodule _)) (nm _ (by omega)) (by omega) hg hS n.constraint_bound_2)
    (single_step_approximation_bound_multi_step_construction well_typed_assignment (feasible_set_def δ) h (by omega)
      (fun j z a b => ((hM j z).2.mono le_rfl (by have := hj j k₁; omega)).mul (is_sign_type_value.of_submodule _).bounded_complexity_in_range)
      (nm m₃ (by omega)) (by omega) hg hS (by rw [n.H1]; omega))
    (main_approximation_bound_multi_step_construction well_typed_assignment (feasible_set_def δ) h (fun j => log_height_bound_7 j ((𝓛.H + 3) * (g + m₃)) (by omega)) (by omega) n.hr.ge
      (fun j z a b => ((hM j z).2.mono le_rfl (by have := hj j k₁; omega)).mul (is_sign_type_value.of_submodule _).bounded_complexity_in_range)
      (fun j z a b => (h_polarization j _).2)
      (nm m₃ (by omega))
      (fun j z a b => valuation_monotone_pow (h_polarization j _).1 (by omega)) (by omega) hg hS le_rfl)
    (by omega)
  refine matrix_rank_lower_bound_contradiction cardinality_of_function_type_e A (h_twenty_over_r_lt_a.trans ?_) prod_in_weight_submodule h_chart_def n.acc n.defect_term
  unfold Frame.ρ; rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right (c := 2 * (r : ℝ)) (by norm_cast; omega)
    (by positivity)).trans (le_of_eq ?_)
  rw [cardinality_of_function_type_g]; push_cast; ring
end
end entropy_decomposition_determinant.circuit_complexity_encoding
