module
public import Proofs.adic_valuation_bounds
public import Proofs.circuit_complexity_encoding_3

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.multi_step_construction
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
noncomputable section
variable {𝓛 : complex_structure_circuit_complexity_encoding}

lemma cardinality_of_function_type_e : card 𝓛.pure_shimura_bounds_composite_structure = 2 ^ (card 𝓛.height_pi_product * 2 ^ 𝓛.l * 2 ^ 𝓛.T) := by
  simp [complex_structure_circuit_complexity_encoding.pure_shimura_bounds_composite_structure, pow_mul]

lemma cardinality_of_function_type_g : card 𝓛.isomorphism_data_affine_map_intertwining = 2 ^ ((𝓛.k₀ + card 𝓛.triple_coproduct_type * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) := by
  simp [complex_structure_circuit_complexity_encoding.isomorphism_data_affine_map_intertwining, pow_mul]

lemma norm_bound_of_composed_map {D complement_wrt_subalgebra_sup : ℕ} {E : (𝓛.index_type_third_coproduct → F) → p_adic_condition} (hE : ∀ z, p_adic_norm_formula D (E z) ≤ 2 ^ complement_wrt_subalgebra_sup) (x : bool_vec 𝓛.T → 𝓛.transfer_structure_embedding_tower_proportionality → F) :
    p_adic_norm_formula D (𝓛.div_nat_map (product_of_evaluations_circuit_complexity_encoding E) x) ≤ 2 ^ (card 𝓛.W_x_T_l * (card 𝓛.bounded_by_s_class * 2 ^ (𝓛.l + 1) + complement_wrt_subalgebra_sup) * 2 ^ 𝓛.T) := by
  have hB : card (bool_vec 𝓛.T) = 2 ^ 𝓛.T := by simp
  have e : card 𝓛.W_x_T_l * (card 𝓛.bounded_by_s_class * 2 ^ (𝓛.l + 1) + complement_wrt_subalgebra_sup) * 2 ^ 𝓛.T =
      card 𝓛.W_x_T_l * card 𝓛.bounded_by_s_class * 2 ^ (𝓛.l + 1) * 2 ^ 𝓛.T + card (bool_vec 𝓛.T) * (card 𝓛.W_x_T_l * complement_wrt_subalgebra_sup) := by
    rw [hB]; ring
  rw [e]
  unfold complex_structure_circuit_complexity_encoding.div_nat_map
  refine sum_bound_by_pow (by simp [pow_mul]) fun sl => ?_
  rw [← mul_assoc, mul_comm]
  unfold product_of_evaluations_circuit_complexity_encoding
  refine mul_valuation_left_bound (product_bound_by_pow fun g => product_bound_by_pow fun j => hE _) ((is_sign_type_value.lift_equiv _).mul ?_)
  unfold product_no_Q_index e7_structure
  exact is_sign_type_value.lift_equiv _

lemma property_preservation_under_composition {i : ℕ} {E : (𝓛.index_type_third_coproduct → F) → p_adic_condition} (hE : ∀ z, central_idempotent_structure 0 i (E z)) (x : bool_vec 𝓛.T → 𝓛.transfer_structure_embedding_tower_proportionality → F) :
    central_idempotent_structure 0 i (𝓛.div_nat_map (product_of_evaluations_circuit_complexity_encoding E) x) := by
  refine central_idempotent_structure.height_sum_le_bounded_arithmetic_instances_3 fun sl _ => (is_sign_type_value.lift_equiv _).term_soudpy.mul ((is_sign_type_value.lift_equiv _).term_soudpy.mul ?_)
  exact central_idempotent_structure.height_prod_le fun g _ => central_idempotent_structure.height_prod_le fun j _ => hE _

abbrev pair_with_step_bound (𝓛 : complex_structure_circuit_complexity_encoding) :=
  Fin (𝓛.H + 1) → (bool_vec 𝓛.T → 𝓛.transfer_structure_embedding_tower_proportionality → F) → (bool_vec 𝓛.T → 𝓛.idempotent_projection_properties → F) → (bool_vec 𝓛.T → 𝓛.idempotent_projection_properties → F) → p_adic_condition

variable {x : ℕ} (P : good_pairing_structure 𝓛 x) (w : bool_vec 𝓛.T × Fin 𝓛.semiconj_map → boolean_formula (𝓛.l + 1)) (h : ℕ)

def good_case_value (γ : 𝓛.isomorphism_data_affine_map_intertwining) (x s : 𝓛.pure_shimura_bounds_composite_structure) : p_adic_condition := def_sup_weighted_function h * (lift_equiv (P.good fun g k => γ g (.inl k)) *
  ((P.existence_of_bound_constants fun g k => γ g (.inl k)).gamma_constraint γ w * (P.existence_of_bound_constants fun g k => γ g (.inl k)).consistency_condition_evaluation_encoding 0 γ x s))
def bad_case_value (γ : 𝓛.isomorphism_data_affine_map_intertwining) (x s : 𝓛.pure_shimura_bounds_composite_structure) : p_adic_condition := (P.existence_of_bound_constants fun g k => γ g (.inl k)).consistency_condition_evaluation_encoding 1 γ x s

lemma evaluation_decomposition_multi_step_construction (is_idempotent_adjoint_compatible : pair_with_step_bound 𝓛) (xl neg_twice_imag_part : 𝓛.pure_shimura_bounds_composite_structure) : def_sup_weighted_function h * P.four_point_cayley_matrix w is_idempotent_adjoint_compatible xl neg_twice_imag_part =
    row_update_single 𝓛.succ_above_equiv (good_case_value P w h) (bad_case_value P) (fun c z => is_idempotent_adjoint_compatible c ((P.existence_of_bound_constants fun g k => z.1 g (.inl k)).matrix_map_subtype c z)) xl neg_twice_imag_part :=
  mul_distrib_over_tree _ _ _ _

lemma bad_case_satisfies_property (γ : 𝓛.isomorphism_data_affine_map_intertwining) (x s : 𝓛.pure_shimura_bounds_composite_structure) : is_sign_type_value (bad_case_value P γ x s) := is_sign_type_value.lift_equiv _

lemma good_case_satisfies_weight {i : ℕ} (hi : 1 ≤ i) (γ : 𝓛.isomorphism_data_affine_map_intertwining) (x s : 𝓛.pure_shimura_bounds_composite_structure) : central_idempotent_structure 0 i (good_case_value P w h γ x s) :=
  ((base_case_multi_step_construction h).mono le_rfl hi).mul ((is_sign_type_value.lift_equiv _).mul ((is_sign_type_value.lift_equiv _).mul (is_sign_type_value.lift_equiv _))).term_soudpy

lemma norm_bound_of_P_evaluation {D m : ℕ} (hD : 0 < D) (hm : h / D + 1 ≤ m) (γ : 𝓛.isomorphism_data_affine_map_intertwining) (x s : 𝓛.pure_shimura_bounds_composite_structure) :
    p_adic_norm_formula D (good_case_value P w h γ x s) ≤ 2 ^ m :=
  valuation_monotone_pow (mul_valuation_left_bound (valuation_of_multi_step_construction hD h) ((is_sign_type_value.lift_equiv _).mul ((is_sign_type_value.lift_equiv _).mul (is_sign_type_value.lift_equiv _)))) hm

variable {period_domain_seminorm_axiom_bundle : Frame} {i k c m g r : ℕ} {is_idempotent_adjoint_compatible h_idempotent_3 : pair_with_step_bound 𝓛}

lemma main_approximation_bound_multi_step_construction (H : ∀ j, is_morphism_data period_domain_seminorm_axiom_bundle h (i + j.1 * k) k c (is_idempotent_adjoint_compatible j) (h_idempotent_3 j)) (hi : 1 ≤ i) (hr : i + (𝓛.H + 1) * k ≤ r)
    (e : ∀ j z a b, central_idempotent_structure 0 i (is_idempotent_adjoint_compatible j z a b)) (e' : ∀ j z a b, central_idempotent_structure 0 (i + j.1 * k + k) (h_idempotent_3 j z a b))
    (n : ∀ j z a b, p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (is_idempotent_adjoint_compatible j z a b) ≤ 2 ^ m) (n' : ∀ j z a b, p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (h_idempotent_3 j z a b) ≤ 2 ^ m)
    (hm : h / period_domain_seminorm_axiom_bundle.D + 1 ≤ m) (hΓ : card 𝓛.isomorphism_data_affine_map_intertwining ≤ 2 ^ g) (hS : card 𝓛.pure_shimura_bounds_composite_structure ≤ 2 ^ g) (hc : (𝓛.H + 3) * (g + m) ≤ c) :
    witt_congruence_pair period_domain_seminorm_axiom_bundle.s h ((𝓛.H + 1) * k) (((𝓛.H + 1) * k : ℕ) * (period_domain_seminorm_axiom_bundle.ρ h r * card 𝓛.isomorphism_data_affine_map_intertwining * card 𝓛.pure_shimura_bounds_composite_structure / 2 ^ period_domain_seminorm_axiom_bundle.Δ))
      (fun xl neg_twice_imag_part => phi_from_scaled period_domain_seminorm_axiom_bundle.H i (def_sup_weighted_function h * P.four_point_cayley_matrix w is_idempotent_adjoint_compatible xl neg_twice_imag_part))
      fun xl neg_twice_imag_part => phi_from_scaled period_domain_seminorm_axiom_bundle.H (i + (𝓛.H + 1) * k) (def_sup_weighted_function h * P.four_point_cayley_matrix w h_idempotent_3 xl neg_twice_imag_part) := by
  have L := path_integral_inequality (period_domain_seminorm_axiom_bundle := period_domain_seminorm_axiom_bundle) (h := h) (i := i) (k := k) (c := c) (m := m) (g := g) (Γ := 𝓛.isomorphism_data_affine_map_intertwining) (doubly_stoch_matrix_field := 𝓛.pure_shimura_bounds_composite_structure)
    (ratio_polynomial_range_property := 𝓛.pure_shimura_bounds_composite_structure) 𝓛.succ_above_equiv (good_case_value P w h) (bad_case_value P)
    (fun j (z : 𝓛.isomorphism_data_affine_map_intertwining × 𝓛.type_f × 𝓛.type_f) => is_idempotent_adjoint_compatible j ((P.existence_of_bound_constants fun g' k' => z.1 g' (.inl k')).matrix_map_subtype j z))
    (fun j (z : 𝓛.isomorphism_data_affine_map_intertwining × 𝓛.type_f × 𝓛.type_f) => h_idempotent_3 j ((P.existence_of_bound_constants fun g' k' => z.1 g' (.inl k')).matrix_map_subtype j z))
    (fun j => precompose_multi_step_construction (Z' := 𝓛.isomorphism_data_affine_map_intertwining × 𝓛.type_f × 𝓛.type_f) (H j) fun z => (P.existence_of_bound_constants fun g' k' => z.1 g' (.inl k')).matrix_map_subtype j z)
    (good_case_satisfies_weight P w h hi) (fun γ x s => (bad_case_satisfies_property P γ x s).term_soudpy) (fun j z a b => e j _ a b)
    (fun j z a b => by rw [show i + (j.1 + 1) * k = i + j.1 * k + k by ring]; exact e' j _ a b)
    (norm_bound_of_P_evaluation P w h period_domain_seminorm_axiom_bundle.D_positive hm) (fun γ x s => special_element_valuation_bound (bad_case_satisfies_property P γ x s))
    (fun j z a b => n j _ a b) (fun j z a b => n' j _ a b) hΓ hS (le_trans (le_of_eq (by ring)) hc)
  refine (L.congr (fun xl neg_twice_imag_part => by rw [evaluation_decomposition_multi_step_construction]) fun xl neg_twice_imag_part => by rw [evaluation_decomposition_multi_step_construction]).mono ?_
  have hρ := entropy_monotone_in_subspace period_domain_seminorm_axiom_bundle h (show i + (𝓛.H + 1) * k ≤ r from hr)
  rw [mul_div_assoc']
  push_cast
  simp only [mul_assoc]
  gcongr

lemma single_step_approximation_bound_multi_step_construction (hi : 1 ≤ i) (e : ∀ j z a b, central_idempotent_structure 0 i (is_idempotent_adjoint_compatible j z a b)) (n : ∀ j z a b, p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (is_idempotent_adjoint_compatible j z a b) ≤ 2 ^ m)
    (hm : h / period_domain_seminorm_axiom_bundle.D + 1 ≤ m) (hΓ : card 𝓛.isomorphism_data_affine_map_intertwining ≤ 2 ^ g) (hS : card 𝓛.pure_shimura_bounds_composite_structure ≤ 2 ^ g)
    (hc : (𝓛.H + 3) * (g + m) + period_domain_seminorm_axiom_bundle.s ≤ period_domain_seminorm_axiom_bundle.H i) (xl neg_twice_imag_part : 𝓛.pure_shimura_bounds_composite_structure) :
    approx_mod_integer (1 / 2 ^ period_domain_seminorm_axiom_bundle.s) (phi_from_scaled period_domain_seminorm_axiom_bundle.H i (def_sup_weighted_function h * P.four_point_cayley_matrix w is_idempotent_adjoint_compatible xl neg_twice_imag_part))
      (phi_from_scaled period_domain_seminorm_axiom_bundle.H (i + 1) (def_sup_weighted_function h * P.four_point_cayley_matrix w is_idempotent_adjoint_compatible xl neg_twice_imag_part)) := by
  rw [evaluation_decomposition_multi_step_construction]
  have ce : ∀ (j : Fin (𝓛.H + 1)) (z : 𝓛.isomorphism_data_affine_map_intertwining × 𝓛.type_f × 𝓛.type_f) a b,
      central_idempotent_structure 0 (i + 1) (is_idempotent_adjoint_compatible j ((P.existence_of_bound_constants fun g' k' => z.1 g' (.inl k')).matrix_map_subtype j z) a b) :=
    fun j z a b => (e j _ a b).mono le_rfl (by omega)
  have cn : ∀ (j : Fin (𝓛.H + 1)) (z : 𝓛.isomorphism_data_affine_map_intertwining × 𝓛.type_f × 𝓛.type_f) a b,
      p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (is_idempotent_adjoint_compatible j ((P.existence_of_bound_constants fun g' k' => z.1 g' (.inl k')).matrix_map_subtype j z) a b) ≤ 2 ^ m :=
    fun j z a b => n j _ a b
  exact trunc (composite 𝓛.succ_above_equiv (good_case_satisfies_weight P w h (by omega)) (fun γ x s => (bad_case_satisfies_property P γ x s).term_soudpy) ce _ _)
    (composite_valuation_bound_multi_step_construction 𝓛.succ_above_equiv (norm_bound_of_P_evaluation P w h period_domain_seminorm_axiom_bundle.D_positive hm) (fun γ x s => special_element_valuation_bound (bad_case_satisfies_property P γ x s))
      cn hΓ hS _ _) (le_trans (le_of_eq (by ring)) hc)

end
end entropy_decomposition_determinant.circuit_complexity_encoding.multi_step_construction
