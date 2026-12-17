module

public import Proofs.height_power_bounds
public import Proofs.circuit_complexity_encoding_2

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.multi_step_construction
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
noncomputable section
variable {𝓛 : complex_structure_circuit_complexity_encoding}

lemma symmetric_positive_definite_imaginary_cardinality : card 𝓛.symmetric_positive_definite_imaginary = 2 ^ (card 𝓛.height_pi_product * 2 ^ 𝓛.l * 2 ^ 𝓛.T) := by
  simp [pow_mul]

lemma card_space : card 𝓛.type_g = 2 ^ ((𝓛.k₀ + card 𝓛.triple_coproduct_type * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) := by
  simp [pow_mul]

lemma weight_bound_composition {D complement_wrt_subalgebra_sup : ℕ} {E : (𝓛.sequence_growth_condition → F) → weight_data} (hE : ∀ z, hermitian_norm D (E z) ≤ 2 ^ complement_wrt_subalgebra_sup) (x : bool_vec 𝓛.T → 𝓛.iteration_data → F) :
    hermitian_norm D (𝓛.stab_sup_pi (product_of_evaluations_circuit_complexity_encoding E) x) ≤ 2 ^ (card 𝓛.W_x_T_l * (card 𝓛.quasi_norm_structure * 2 ^ (𝓛.l + 1) + complement_wrt_subalgebra_sup) * 2 ^ 𝓛.T) := by
  have hc : card (bool_vec 𝓛.T → (𝓛.W_x_T_l × 𝓛.quasi_norm_structure) × bool_vec (𝓛.l + 1) → F) ≤
      2 ^ (card 𝓛.W_x_T_l * card 𝓛.quasi_norm_structure * 2 ^ (𝓛.l + 1) * 2 ^ 𝓛.T) := by simp [pow_mul]
  refine height_monotone_bound_multi_step_construction (height_sum_le_pow hc fun sl => height_mul_le_pow (a := 0) (height_unit_le_pow (is_sign_type_value.is_unit_of_is_unit_submodule _))
    (height_mul_le_pow (a := 0) (height_unit_le_pow (is_sign_type_value.is_unit_of_is_unit_submodule _))
      (height_prod_le_pow fun g => height_prod_le_pow fun j => hE _))) (le_of_eq ?_)
  simp only [Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin]
  ring

lemma weight_property_preservation_2 {i : ℕ} {E : (𝓛.sequence_growth_condition → F) → weight_data} (hE : ∀ z, support_in_range 0 i (E z)) (x : bool_vec 𝓛.T → 𝓛.iteration_data → F) :
    support_in_range 0 i (𝓛.stab_sup_pi (product_of_evaluations_circuit_complexity_encoding E) x) :=
  support_in_range.G_sum fun _ _ => (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain.mul ((is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain.mul (support_in_range.prod_2 fun _ _ => support_in_range.prod_2 fun _ _ => hE _))

abbrev pair_with_step_bound (𝓛 : complex_structure_circuit_complexity_encoding) :=
  Fin (𝓛.H + 1) → (bool_vec 𝓛.T → 𝓛.iteration_data → F) → (bool_vec 𝓛.T → 𝓛.simultaneous_diagonalization_data → F) → (bool_vec 𝓛.T → 𝓛.simultaneous_diagonalization_data → F) → weight_data

variable {x : ℕ} (P : good_pairing_structure 𝓛 x) (w : bool_vec 𝓛.T × Fin 𝓛.hermitian_bilinear_form_pure → galois_setting (𝓛.l + 1)) (h : ℕ)

def good_case_value (γ : 𝓛.type_g) (x s : 𝓛.symmetric_positive_definite_imaginary) : weight_data := sup_exponential_weight h * (is_unit_of_is_unit_submodule (P.good fun g k => γ g (.inl k)) *
  ((P.build_chain_data fun g k => γ g (.inl k)).gamma_constraint γ w * (P.build_chain_data fun g k => γ g (.inl k)).consistency_condition_evaluation_encoding 0 γ x s))
def bad_case_value (γ : 𝓛.type_g) (x s : 𝓛.symmetric_positive_definite_imaginary) : weight_data := (P.build_chain_data fun g k => γ g (.inl k)).consistency_condition_evaluation_encoding 1 γ x s

lemma decomposition_identity_multi_step_construction (number_field_discriminant_height_bounds : pair_with_step_bound 𝓛) (xl neg_twice_imag_part : 𝓛.symmetric_positive_definite_imaginary) : sup_exponential_weight h * P.eval_2 w number_field_discriminant_height_bounds xl neg_twice_imag_part =
    span_single 𝓛.succ_above_equiv (good_case_value P w h) (bad_case_value P) (fun c z => number_field_discriminant_height_bounds c ((P.build_chain_data fun g k => z.1 g (.inl k)).embed_real_vector c z)) xl neg_twice_imag_part :=
  mul_distrib_over_tree ..

lemma bad_case_satisfies_property (γ : 𝓛.type_g) (x s : 𝓛.symmetric_positive_definite_imaginary) : is_sign_type_value (bad_case_value P γ x s) := is_sign_type_value.is_unit_of_is_unit_submodule _

lemma good_case_satisfies_weight {i : ℕ} (hi : 1 ≤ i) (γ : 𝓛.type_g) (x s : 𝓛.symmetric_positive_definite_imaginary) : support_in_range 0 i (good_case_value P w h γ x s) :=
  ((nat_to_poly_degree h).mono le_rfl hi).mul ((is_sign_type_value.is_unit_of_is_unit_submodule _).mul ((is_sign_type_value.is_unit_of_is_unit_submodule _).mul (is_sign_type_value.is_unit_of_is_unit_submodule _))).poly_range_in_domain

lemma count_bound_from_partition {D m : ℕ} (hD : 0 < D) (hm : h / D + 1 ≤ m) (γ : 𝓛.type_g) (x s : 𝓛.symmetric_positive_definite_imaginary) :
    hermitian_norm D (good_case_value P w h γ x s) ≤ 2 ^ m :=
  height_mul_by_unit_le_pow (height_monotone_bound_multi_step_construction (height_nat_to_poly hD h) hm) ((is_sign_type_value.is_unit_of_is_unit_submodule _).mul ((is_sign_type_value.is_unit_of_is_unit_submodule _).mul (is_sign_type_value.is_unit_of_is_unit_submodule _)))

variable {dual_basis_structure_galois_valuation_descent : Frame} {i k c m g r : ℕ} {number_field_discriminant_height_bounds h_idempotent_3 : pair_with_step_bound 𝓛}

lemma main_counting_inequality_multi_step_construction (H : ∀ j, rank_approximation_property dual_basis_structure_galois_valuation_descent h (i + j.1 * k) k c (number_field_discriminant_height_bounds j) (h_idempotent_3 j)) (hi : 1 ≤ i) (hr : i + (𝓛.H + 1) * k ≤ r)
    (e : ∀ j z a b, support_in_range 0 i (number_field_discriminant_height_bounds j z a b)) (e' : ∀ j z a b, support_in_range 0 (i + j.1 * k + k) (h_idempotent_3 j z a b))
    (n : ∀ j z a b, hermitian_norm dual_basis_structure_galois_valuation_descent.D (number_field_discriminant_height_bounds j z a b) ≤ 2 ^ m) (n' : ∀ j z a b, hermitian_norm dual_basis_structure_galois_valuation_descent.D (h_idempotent_3 j z a b) ≤ 2 ^ m)
    (hm : h / dual_basis_structure_galois_valuation_descent.D + 1 ≤ m) (hΓ : card 𝓛.type_g ≤ 2 ^ g) (hS : card 𝓛.symmetric_positive_definite_imaginary ≤ 2 ^ g) (hc : (𝓛.H + 3) * (g + m) ≤ c) :
    witt_congruence_pair dual_basis_structure_galois_valuation_descent.s h ((𝓛.H + 1) * k) (((𝓛.H + 1) * k : ℕ) * (dual_basis_structure_galois_valuation_descent.ρ h r * card 𝓛.type_g * card 𝓛.symmetric_positive_definite_imaginary / 2 ^ dual_basis_structure_galois_valuation_descent.Δ))
      (fun xl neg_twice_imag_part => eval_with_bound dual_basis_structure_galois_valuation_descent.H i (sup_exponential_weight h * P.eval_2 w number_field_discriminant_height_bounds xl neg_twice_imag_part))
      fun xl neg_twice_imag_part => eval_with_bound dual_basis_structure_galois_valuation_descent.H (i + (𝓛.H + 1) * k) (sup_exponential_weight h * P.eval_2 w h_idempotent_3 xl neg_twice_imag_part) := by
  simp only [decomposition_identity_multi_step_construction]
  obtain ⟨data_structure_height_bounds_and_theta_series_approximation, d1, d2⟩ := approx_eq_chain_main 𝓛.succ_above_equiv (good_case_value P w h) (bad_case_value P) _ _
    (fun j => approx_pullback (H j) fun z : 𝓛.type_g × 𝓛.type_f × 𝓛.type_f => (P.build_chain_data fun g k => z.1 g (.inl k)).embed_real_vector j z)
    (good_case_satisfies_weight P w h hi) (fun _ _ _ => (bad_case_satisfies_property ..).poly_range_in_domain) (fun _ _ _ _ => e _ _ _ _)
    (fun _ _ _ _ => (e' _ _ _ _).mono le_rfl (le_of_eq (by ring))) (count_bound_from_partition P w h dual_basis_structure_galois_valuation_descent.D_positive hm)
    (fun _ _ _ => height_unit_le_pow (bad_case_satisfies_property ..)) (fun _ _ _ _ => n _ _ _ _) (fun _ _ _ _ => n' _ _ _ _) hΓ hS hc
  refine ⟨data_structure_height_bounds_and_theta_series_approximation, d1.trans ?_, d2⟩
  rw [← mul_div_assoc, ← mul_assoc, ← mul_assoc, Nat.cast_mul]
  gcongr
  exact density_monotone_scaled_increment_density dual_basis_structure_galois_valuation_descent h hr

lemma single_step_counting_bound (hi : 1 ≤ i) (e : ∀ j z a b, support_in_range 0 i (number_field_discriminant_height_bounds j z a b)) (n : ∀ j z a b, hermitian_norm dual_basis_structure_galois_valuation_descent.D (number_field_discriminant_height_bounds j z a b) ≤ 2 ^ m)
    (hm : h / dual_basis_structure_galois_valuation_descent.D + 1 ≤ m) (hΓ : card 𝓛.type_g ≤ 2 ^ g) (hS : card 𝓛.symmetric_positive_definite_imaginary ≤ 2 ^ g)
    (hc : (𝓛.H + 3) * (g + m) + dual_basis_structure_galois_valuation_descent.s ≤ dual_basis_structure_galois_valuation_descent.H i) (xl neg_twice_imag_part : 𝓛.symmetric_positive_definite_imaginary) :
    approx_mod_integer (1 / 2 ^ dual_basis_structure_galois_valuation_descent.s) (eval_with_bound dual_basis_structure_galois_valuation_descent.H i (sup_exponential_weight h * P.eval_2 w number_field_discriminant_height_bounds xl neg_twice_imag_part))
      (eval_with_bound dual_basis_structure_galois_valuation_descent.H (i + 1) (sup_exponential_weight h * P.eval_2 w number_field_discriminant_height_bounds xl neg_twice_imag_part)) := by
  rw [decomposition_identity_multi_step_construction]
  exact trunc ((degree_tree_from_leaves _ (good_case_satisfies_weight P w h hi) (fun _ _ _ => (bad_case_satisfies_property ..).poly_range_in_domain) (fun _ _ _ _ => e _ _ _ _)
    xl neg_twice_imag_part).mono le_rfl i.le_succ) (height_tree_bound _ (count_bound_from_partition P w h dual_basis_structure_galois_valuation_descent.D_positive hm)
    (fun _ _ _ => height_unit_le_pow (bad_case_satisfies_property ..)) (fun _ _ _ _ => n _ _ _ _) hΓ hS xl neg_twice_imag_part) hc

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.multi_step_construction
