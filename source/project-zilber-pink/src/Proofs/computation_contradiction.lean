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
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure complex_parameter_structure (𝓛 : complex_structure_circuit_complexity_encoding) (V : Val) (period_domain_seminorm_axiom_bundle : Frame) (p : box_parameter)
    (y k₀ k₁ r h h₀ x n_complement c₁ c m complement_wrt_subalgebra_sup g m₁ m₃ b w eta_to_fourth : ℕ) : Prop where
  hr : r = 1 + k₀ + (𝓛.H + 1) * k₁ + 1 + (𝓛.H + 1) * p.term_soudpy
  hh : h = h₀ * 2 ^ 𝓛.T + 1
  H0 : period_domain_seminorm_axiom_bundle.H 0 = h
  H1 : period_domain_seminorm_axiom_bundle.H (1 + k₀ + (𝓛.H + 1) * k₁) = h
  H2 : period_domain_seminorm_axiom_bundle.H (r - 1) = h
  Hw : ∀ j, period_domain_seminorm_axiom_bundle.H j < 2 ^ w
  ok : V.base_change_data period_domain_seminorm_axiom_bundle.D 0 r
  bound_iterated : card V.full_partition_conditions * 2 ^ V.a ≤ 2 ^ b
  k_leq_R_bound : 2 * period_domain_seminorm_axiom_bundle.D < 2 ^ b
  cells : 𝓛.H + 1 ≤ 2 ^ 𝓛.b
  spec_condition_a : 10 ^ 8 ≤ 𝓛.T
  majorant_bound_xkt : 𝓛.b ≤ 𝓛.T
  x1 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.centralizing_element + 1) + (n_complement + 1) * (card 𝓛.height_pi_product + 1)) * 𝓛.T ^ 5 ≤ x
  c0_prime_bound : x ≤ 2 ^ 𝓛.T
  faces : p.S ≤ card 𝓛.idempotent_projection_properties
  size : 20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * (p.s + card 𝓛.idempotent_projection_properties) +
    10 ^ 4 * 2 ^ 𝓛.l * ((n_complement + 𝓛.l + 𝓛.H + 2) * card 𝓛.height_pi_product + (𝓛.l + 2) * card 𝓛.triple_coproduct_type) ≤ eta_to_fourth
  w_of_EE_identity : (10 ^ 5 * (eta_to_fourth + 2 ^ b) * (b + 1) ^ 3 + 1) * 2 ^ (b + 𝓛.T) + period_domain_seminorm_axiom_bundle.D < 2 ^ w
  multivariate_eval : 10 ^ 7 * (10 ^ 5 * (eta_to_fourth + 2 ^ b) * (b + 1) ^ 4 + r * (𝓛.T + r + 1) * (w + r + 1) + h₀ +
    card 𝓛.transcendental_witness + 𝓛.T) ≤ y
  constraint_bound : 3 * x * 𝓛.T ^ 2 + (𝓛.H + 1) * p.α + 𝓛.T ≤ 2 ^ (𝓛.l + 1) * 𝓛.semiconj_map
  c1 : h / period_domain_seminorm_axiom_bundle.D + 1 ≤ c₁
  g1 : (𝓛.k₀ + card 𝓛.triple_coproduct_type * 2 ^ (𝓛.l + 1) + card 𝓛.height_pi_product * 2 ^ 𝓛.l) * 2 ^ 𝓛.T ≤ g
  card_bound_2 : card 𝓛.W_x_T_l * (card 𝓛.bounded_by_s_class * 2 ^ (𝓛.l + 1) + complement_wrt_subalgebra_sup) * 2 ^ 𝓛.T + m₃ ≤ m₁
  constraint_bound_2 : (𝓛.H + 3) * (g + m₁) ≤ c
  m3_upper_bound : (m + p.cm) * 2 ^ 𝓛.T + h / period_domain_seminorm_axiom_bundle.D + 1 ≤ m₃
  h_bound_94 : (𝓛.H + 4) * (g + m₃) + period_domain_seminorm_axiom_bundle.s ≤ h
  acc : 64 * r * 2 ^ (card 𝓛.height_pi_product * 2 ^ 𝓛.l * 2 ^ 𝓛.T) ≤ 2 ^ period_domain_seminorm_axiom_bundle.s
  power_param : 4 * r * (2 * (period_domain_seminorm_axiom_bundle.D * h) + 1) ^ r * 2 ^ ((𝓛.k₀ + card 𝓛.triple_coproduct_type * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) *
    (h + r + card 𝓛.height_pi_product * 2 ^ 𝓛.l * 2 ^ 𝓛.T + 9) < 2 ^ period_domain_seminorm_axiom_bundle.Δ

section
open multi_step_construction
variable {𝓛 : complex_structure_circuit_complexity_encoding} {V : Val} {period_domain_seminorm_axiom_bundle : Frame} {p : box_parameter}
  {y k₀ k₁ r h h₀ x n_complement c₁ c m complement_wrt_subalgebra_sup g m₁ m₃ b w eta_to_fourth : ℕ}
  (n : complex_parameter_structure 𝓛 V period_domain_seminorm_axiom_bundle p y k₀ k₁ r h h₀ x n_complement c₁ c m complement_wrt_subalgebra_sup g m₁ m₃ b w eta_to_fourth)
include n

private lemma complex_parameter_structure.exists_computation_with_evaluation (hψ : 𝓛.main_inductive_structure_p_adic_valuation_galois_2) (hn : 𝓛.bounded_collision_scheme n_complement)
    {bounded_strip_region : Fin (𝓛.H + 1) → (bool_vec 𝓛.T → 𝓛.transfer_structure_embedding_tower_proportionality ⊕ Bool × 𝓛.idempotent_projection_properties → F) → p_adic_condition}
    (hB : ∀ j, expressible_by_small_shifted_circuit_single (p.s + card 𝓛.idempotent_projection_properties) p.α (bounded_strip_region j)) :
    ∃ U : (bool_vec 𝓛.T → 𝓛.transcendental_witness → F) → p_adic_condition, @expressible_by_small_shifted_circuit Val.multiplicative_map_preserves_nilpotent _ _ y U ∧ ∀ e7_structure : good_pairing_structure 𝓛 x, ∃ δ : delta_function_type 𝓛, ∀ xl neg_twice_imag_part,
      phi_from_scaled period_domain_seminorm_axiom_bundle.H 1 (def_sup_weighted_function h * U (extract_from_word δ xl neg_twice_imag_part)) = lift_equiv (xl = neg_twice_imag_part) / 2 +
        phi_from_scaled period_domain_seminorm_axiom_bundle.H r (def_sup_weighted_function h * e7_structure.four_point_cayley_matrix (feasible_set_def δ) (fun j z a b => bounded_strip_region j (min_add_x z a b)) xl neg_twice_imag_part) := by
  obtain ⟨Ψ, hΨ, approximation_bound_3⟩ := valuation_iteration_lift (H := period_domain_seminorm_axiom_bundle.H) (h₀ := h₀) (w := w) (by rw [n.hr]; omega)
    (n.H0.trans n.hh) (n.H2.trans n.H0.symm) n.Hw n.w_of_EE_identity (by have := n.k_leq_R_bound; omega)
    (valuation_step_bound n.ok n.bound_iterated n.k_leq_R_bound ((main_counting_bound_circuit_complexity_encoding (c := n_complement) hψ hn n.cells n.spec_condition_a n.majorant_bound_xkt n.x1 n.c0_prime_bound bounded_strip_region hB).mono
      n.size le_rfl fun _ _ => rfl))
  obtain ⟨U, hU, S_maps_basis_into_U⟩ := existence_of_approximation_structure (h₀ := h₀) (y := y) hΨ n.constraint_bound
    (by
      have := n.multivariate_eval; have := n.spec_condition_a
      rw [show 10 ^ 5 * (eta_to_fourth + 2 ^ b) * (b + 1) ^ 3 * (b + 1) =
        10 ^ 5 * (eta_to_fourth + 2 ^ b) * (b + 1) ^ 4 by ring]
      omega)
  refine ⟨U, hU, fun e7_structure => ?_⟩
  obtain ⟨δ, hδ⟩ := S_maps_basis_into_U e7_structure
  refine ⟨δ, fun xl neg_twice_imag_part => ?_⟩
  have hs : def_sup_weighted_function h = single_element_monomial (Finsupp.single 0 (period_domain_seminorm_axiom_bundle.H 0 : ℤ)) := by rw [n.H0]; rfl
  rw [hδ, hs, partial_sum_single_term (by rw [n.H0, n.hh]; omega), ← hs]
  push_cast
  rw [approximation_bound_3, conditional_swap_eval, conditional_swap_eval, if_pos rfl, if_neg one_ne_zero, delta_extension_reindex_agreement, ← hs, n.H0, n.hh,
    pow_succ]
  by_cases hx : xl = neg_twice_imag_part <;> simp [hx] <;> field_simp <;> ring

private lemma complex_parameter_structure.split {E : (𝓛.index_type_third_coproduct → F) → p_adic_condition} (hψ : 𝓛.main_inductive_structure_p_adic_valuation_galois_2) {U : (bool_vec 𝓛.T → 𝓛.transcendental_witness → F) → p_adic_condition}
    {e7_structure : good_pairing_structure 𝓛 x}
    (H : ∀ L : (bool_vec 𝓛.T → 𝓛.transcendental_witness → F) → p_adic_condition, (∀ z, central_idempotent_structure 0 1 (L z)) → ∑ z, p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (L z) ≤ 2 ^ c₁ →
      approx_mod_integer (2 * k₀ / 2 ^ period_domain_seminorm_axiom_bundle.s) (phi_from_scaled period_domain_seminorm_axiom_bundle.H 1 (∑ z, L z * U z))
        (phi_from_scaled period_domain_seminorm_axiom_bundle.H (1 + k₀) (∑ z, L z * ∑ κ, lift_equiv (e7_structure.good κ) * (e7_structure.existence_of_bound_constants κ).val E (𝓛.reindex_fn z))))
    (δ : delta_function_type 𝓛) (xl neg_twice_imag_part : 𝓛.pure_shimura_bounds_composite_structure) :
    approx_mod_integer (2 * k₀ / 2 ^ period_domain_seminorm_axiom_bundle.s) (phi_from_scaled period_domain_seminorm_axiom_bundle.H 1 (def_sup_weighted_function h * U (extract_from_word δ xl neg_twice_imag_part))) (phi_from_scaled period_domain_seminorm_axiom_bundle.H (1 + k₀)
      (def_sup_weighted_function h * e7_structure.four_point_cayley_matrix (feasible_set_def δ) (fun _ z a b => 𝓛.div_nat_map (product_of_evaluations_circuit_complexity_encoding E) z * lift_equiv (a = b)) xl neg_twice_imag_part)) := by
  have hL := H (fun z => lift_equiv (z = extract_from_word δ xl neg_twice_imag_part) * def_sup_weighted_function h)
    (fun z => (is_sign_type_value.lift_equiv _).term_soudpy.mul (base_case_multi_step_construction h))
    (by
      rw [Finset.sum_eq_single (extract_from_word δ xl neg_twice_imag_part) (fun z _ hz => by simp [negative_eq_zero hz]) (by simp)]
      simpa using valuation_monotone_pow (valuation_of_multi_step_construction period_domain_seminorm_axiom_bundle.D_positive h) n.c1)
  simp only [mul_assoc, indicator_delta_right] at hL
  rw [good_sum_decomposition_circuit_complexity_encoding_3 e7_structure hψ n.cells E] at hL
  have e (s : F) : (fun g p => 𝓛.reindex_fn (extract_from_word δ xl neg_twice_imag_part) (g, .inl p.1) (Fin.cons s p.2)) =
      if s = 0 then xl else neg_twice_imag_part := conditional_swap_eval δ xl neg_twice_imag_part s
  rwa [e, e, if_pos rfl, if_neg one_ne_zero] at hL
end

open multi_step_construction in
theorem main_contradiction_theorem {𝓛 : complex_structure_circuit_complexity_encoding} {V : Val} {period_domain_seminorm_axiom_bundle : Frame} {p : box_parameter}
    {y k₀ k₁ r h h₀ x n_complement c₁ c m complement_wrt_subalgebra_sup g m₁ m₃ b w eta_to_fourth : ℕ}
    (n : complex_parameter_structure 𝓛 V period_domain_seminorm_axiom_bundle p y k₀ k₁ r h h₀ x n_complement c₁ c m complement_wrt_subalgebra_sup g m₁ m₃ b w eta_to_fourth) {E : (𝓛.index_type_third_coproduct → F) → p_adic_condition}
    (hψ : 𝓛.main_inductive_structure_p_adic_valuation_galois_2)
    (hn : 𝓛.bounded_collision_scheme n_complement) (hE : ∀ z, p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (E z) ≤ 2 ^ complement_wrt_subalgebra_sup ∧ central_idempotent_structure 0 (1 + k₀) (E z))
    (iterated_ultrafilter_prod : ∀ f : (bool_vec 𝓛.T → 𝓛.transcendental_witness → F) → p_adic_condition, @expressible_by_small_shifted_circuit Val.multiplicative_map_preserves_nilpotent _ _ y f →
      ∃ e7_structure : good_pairing_structure 𝓛 x, ∀ L : (bool_vec 𝓛.T → 𝓛.transcendental_witness → F) → p_adic_condition, (∀ z, central_idempotent_structure 0 1 (L z)) →
        ∑ z, p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (L z) ≤ 2 ^ c₁ →
        approx_mod_integer (2 * k₀ / 2 ^ period_domain_seminorm_axiom_bundle.s) (phi_from_scaled period_domain_seminorm_axiom_bundle.H 1 (∑ z, L z * f z))
          (phi_from_scaled period_domain_seminorm_axiom_bundle.H (1 + k₀) (∑ z, L z * ∑ κ, lift_equiv (e7_structure.good κ) * (e7_structure.existence_of_bound_constants κ).val E (𝓛.reindex_fn z))))
    (cells : ∀ j : Fin (𝓛.H + 1),
      box_decomposition_property period_domain_seminorm_axiom_bundle 𝓛 E h (1 + k₀ + j * k₁) k₁ c m (1 + k₀ + (𝓛.H + 1) * k₁ + 1) r p) : False := by
  unfold box_decomposition_property at cells
  choose mid hR hM hB using cells
  have hj (j : Fin (𝓛.H + 1)) k : j * k + k ≤ (𝓛.H + 1) * k := by nlinarith [j.2]
  have := n.m3_upper_bound; have := n.card_bound_2; have := n.h_bound_94; have := Nat.zero_le (h / period_domain_seminorm_axiom_bundle.D); have := n.hr
  have hb_ne_zero := fun j : Fin (𝓛.H + 1) => (hB j (1 + k₀ + (𝓛.H + 1) * k₁ + 1 + j * p.term_soudpy)
    (Nat.le_add_right _ _) (by have := hj j p.term_soudpy; omega)).pad_prefix 𝓛.idempotent_projection_properties n.faces
  choose bounded_strip_region h_sq_eq h_polarization log_height_bound_10 using hb_ne_zero
  obtain ⟨U, hU, h_analytic_at_8⟩ := n.exists_computation_with_evaluation hψ hn h_sq_eq
  obtain ⟨e7_structure, h_t_2⟩ := iterated_ultrafilter_prod U hU
  obtain ⟨δ, hδ⟩ := h_analytic_at_8 e7_structure
  have hT := Nat.mul_le_mul (Nat.le_add_right m p.cm) (le_refl (2 ^ 𝓛.T))
  have hT' := Nat.mul_le_mul (Nat.le_add_left p.cm m) (le_refl (2 ^ 𝓛.T))
  have im_lower_bound_relaxation : (𝓛.H + 4) * (g + m₃) = (𝓛.H + 3) * (g + m₃) + (g + m₃) := by ring
  have hg : card 𝓛.isomorphism_data_affine_map_intertwining ≤ 2 ^ g :=
    cardinality_of_function_type_g ▸ Nat.pow_le_pow_right two_pos
      ((Nat.mul_le_mul (Nat.le_add_right _ _) le_rfl).trans n.g1)
  have hS : card 𝓛.pure_shimura_bounds_composite_structure ≤ 2 ^ g :=
    cardinality_of_function_type_e ▸ Nat.pow_le_pow_right two_pos
      ((Nat.mul_le_mul (Nat.le_add_left _ _) le_rfl).trans n.g1)
  have nm : ∀ k, m * 2 ^ 𝓛.T ≤ k → ∀ j z (a b : bool_vec 𝓛.T → 𝓛.idempotent_projection_properties → F),
      p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (mid j z * lift_equiv (a = b)) ≤ 2 ^ k := fun k hk j z a b =>
    mul_valuation_left_bound (valuation_monotone_pow (hM j z).1 hk) (is_sign_type_value.lift_equiv _)
  obtain ⟨A, h_twenty_over_r_lt_a, prod_in_weight_submodule, h_chart_def⟩ := matrix_rank_approximation_composition_multi_step_construction_3 (r := r)
    (fun xl neg_twice_imag_part => by have := n.split hψ h_t_2 δ xl neg_twice_imag_part; rwa [hδ, n.hr] at this)
    (main_approximation_bound_multi_step_construction e7_structure (feasible_set_def δ) h (r := r) (fun j => diagonal_embedding_multi_step_construction (hR j)) (by omega) (by omega)
      (fun j z a b => (property_preservation_under_composition (fun z => (hE z).2) z).mul (is_sign_type_value.lift_equiv _).term_soudpy)
      (fun j z a b => (hM j z).2.mul (is_sign_type_value.lift_equiv _).term_soudpy)
      (fun j z a b => mul_valuation_left_bound (valuation_monotone_pow (norm_bound_of_composed_map (fun z => (hE z).1) z) (by omega))
        (is_sign_type_value.lift_equiv _)) (nm _ (by omega)) (by omega) hg hS n.constraint_bound_2)
    (single_step_approximation_bound_multi_step_construction e7_structure (feasible_set_def δ) h (by omega)
      (fun j z a b => ((hM j z).2.mono le_rfl (by have := hj j k₁; omega)).mul (is_sign_type_value.lift_equiv _).term_soudpy)
      (nm m₃ (by omega)) (by omega) hg hS (by rw [n.H1]; omega))
    (main_approximation_bound_multi_step_construction e7_structure (feasible_set_def δ) h (fun j => log_height_bound_10 j ((𝓛.H + 3) * (g + m₃)) (by omega)) (by omega) n.hr.ge
      (fun j z a b => ((hM j z).2.mono le_rfl (by have := hj j k₁; omega)).mul (is_sign_type_value.lift_equiv _).term_soudpy)
      (fun j z a b => (h_polarization j _).2)
      (nm m₃ (by omega))
      (fun j z a b => valuation_monotone_pow (h_polarization j _).1 (by omega)) (by omega) hg hS le_rfl)
    (by omega)
  refine matrix_rank_lower_bound_contradiction cardinality_of_function_type_e A (h_twenty_over_r_lt_a.trans ?_) prod_in_weight_submodule h_chart_def n.acc n.power_param
  unfold Frame.ρ; rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right (c := 2 * (r : ℝ)) (by norm_cast; omega)
    (by positivity)).trans (le_of_eq ?_)
  rw [cardinality_of_function_type_g]; push_cast; ring
end
end entropy_decomposition_determinant.circuit_complexity_encoding
