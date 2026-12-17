module

public import Proofs.good_sum_decomposition
public import Proofs.circuit_complexity_existence
public import Proofs.good_packing_existence
public import Proofs.val_complexity_reduction
public import Proofs.box_combinatorics
import Proofs.delta_reindex_selector
import Proofs.multi_step_decomposition

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure complex_constraint_structure (𝓛 : complex_structure_circuit_complexity_encoding) (V : Val) (dual_basis_structure_galois_valuation_descent : Frame) (p : box_parameter)
    (y k₀ k₁ r h h₀ x n_complement c₁ c m complement_wrt_subalgebra_sup g m₁ m₃ b w eta_to_fourth : ℕ) : Prop where
  hr : r = 1 + k₀ + (𝓛.H + 1) * k₁ + 1 + (𝓛.H + 1) * p.poly_range_in_domain
  hh : h = h₀ * 2 ^ 𝓛.T + 1
  H0 : dual_basis_structure_galois_valuation_descent.H 0 = h
  H1 : dual_basis_structure_galois_valuation_descent.H (1 + k₀ + (𝓛.H + 1) * k₁) = h
  H2 : dual_basis_structure_galois_valuation_descent.H (r - 1) = h
  Hw : ∀ j, dual_basis_structure_galois_valuation_descent.H j < 2 ^ w
  ok : V.density_condition_good_points_density dual_basis_structure_galois_valuation_descent.D 0 r
  box_power : card V.character_type * 2 ^ V.a ≤ 2 ^ b
  box_scalar_multiple : 2 * dual_basis_structure_galois_valuation_descent.D < 2 ^ b
  cells : 𝓛.H + 1 ≤ 2 ^ 𝓛.b
  spec_condition_a : 10 ^ 8 ≤ 𝓛.T
  block_count_from_fintype : 𝓛.b ≤ 𝓛.T
  x1 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.integral_valuation_lift + 1) + (n_complement + 1) * (card 𝓛.height_pi_product + 1)) * 𝓛.T ^ 5 ≤ x
  C0prime_lower_bound : x ≤ 2 ^ 𝓛.T
  faces : p.S ≤ card 𝓛.simultaneous_diagonalization_data
  size : 20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * (p.s + card 𝓛.simultaneous_diagonalization_data) +
    10 ^ 4 * 2 ^ 𝓛.l * ((n_complement + 𝓛.l + 𝓛.H + 2) * card 𝓛.height_pi_product + (𝓛.l + 2) * card 𝓛.triple_coproduct_type) ≤ eta_to_fourth
  period_matrix_col0 : (10 ^ 5 * (eta_to_fourth + 2 ^ b) * (b + 1) ^ 3 + 1) * 2 ^ (b + 𝓛.T) + dual_basis_structure_galois_valuation_descent.D < 2 ^ w
  multivariate_eval : 10 ^ 7 * (10 ^ 5 * (eta_to_fourth + 2 ^ b) * (b + 1) ^ 4 + r * (𝓛.T + r + 1) * (w + r + 1) + h₀ + card 𝓛.place_type_measure_minkowski_constructions + 𝓛.T) ≤ y
  constraint_bound : 3 * x * 𝓛.T ^ 2 + (𝓛.H + 1) * p.α + 𝓛.T ≤ 2 ^ (𝓛.l + 1) * 𝓛.hermitian_bilinear_form_pure
  c1 : h / dual_basis_structure_galois_valuation_descent.D + 1 ≤ c₁
  g1 : (𝓛.k₀ + card 𝓛.triple_coproduct_type * 2 ^ (𝓛.l + 1) + card 𝓛.height_pi_product * 2 ^ 𝓛.l) * 2 ^ 𝓛.T ≤ g
  card_bound_2 : card 𝓛.W_x_T_l * (card 𝓛.quasi_norm_structure * 2 ^ (𝓛.l + 1) + complement_wrt_subalgebra_sup) * 2 ^ 𝓛.T + m₃ ≤ m₁
  constraint_bound_2 : (𝓛.H + 3) * (g + m₁) ≤ c
  m3_upper_bound : (m + p.cm) * 2 ^ 𝓛.T + h / dual_basis_structure_galois_valuation_descent.D + 1 ≤ m₃
  h_bound_104 : (𝓛.H + 4) * (g + m₃) + dual_basis_structure_galois_valuation_descent.s ≤ h
  acc : 64 * r * 2 ^ (card 𝓛.height_pi_product * 2 ^ 𝓛.l * 2 ^ 𝓛.T) ≤ 2 ^ dual_basis_structure_galois_valuation_descent.s
  modified_energy_functional : 4 * r * (2 * (dual_basis_structure_galois_valuation_descent.D * h) + 1) ^ r * 2 ^ ((𝓛.k₀ + card 𝓛.triple_coproduct_type * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) *
    (h + r + card 𝓛.height_pi_product * 2 ^ 𝓛.l * 2 ^ 𝓛.T + 9) < 2 ^ dual_basis_structure_galois_valuation_descent.Δ

section
open multi_step_construction
variable {𝓛 : complex_structure_circuit_complexity_encoding} {V : Val} {dual_basis_structure_galois_valuation_descent : Frame} {p : box_parameter} {y k₀ k₁ r h h₀ x n_complement c₁ c m complement_wrt_subalgebra_sup g m₁ m₃ b w eta_to_fourth : ℕ}
  (n : complex_constraint_structure 𝓛 V dual_basis_structure_galois_valuation_descent p y k₀ k₁ r h h₀ x n_complement c₁ c m complement_wrt_subalgebra_sup g m₁ m₃ b w eta_to_fourth)
include n

private lemma complex_constraint_structure.lemma_x (hψ : 𝓛.good_key_property) (hn : 𝓛.bounded_collision_scheme n_complement)
    {polarization_compatibility_structure : Fin (𝓛.H + 1) → (bool_vec 𝓛.T → 𝓛.iteration_data ⊕ Bool × 𝓛.simultaneous_diagonalization_data → F) → weight_data}
    (hB : ∀ j, expressible_by_small_shifted_circuit_single (p.s + card 𝓛.simultaneous_diagonalization_data) p.α (polarization_compatibility_structure j)) :
    ∃ U : (bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F) → weight_data, @expressible_by_small_shifted_circuit Val.nil_list _ _ y U ∧ ∀ homogeneous_prime_annihilator : good_pairing_structure 𝓛 x, ∃ δ : delta_function_type 𝓛, ∀ xl neg_twice_imag_part,
      eval_with_bound dual_basis_structure_galois_valuation_descent.H 1 (sup_exponential_weight h * U (extract_from_word δ xl neg_twice_imag_part)) = is_unit_of_is_unit_submodule (xl = neg_twice_imag_part) / 2 +
        eval_with_bound dual_basis_structure_galois_valuation_descent.H r (sup_exponential_weight h * homogeneous_prime_annihilator.eval_2 (feasible_set_def δ) (fun j z a b => polarization_compatibility_structure j (merge_two_families z a b)) xl neg_twice_imag_part) := by
  have h_lift_function := (packing_with_bounded_complexity hψ hn n.cells n.spec_condition_a n.block_count_from_fintype n.x1 n.C0prime_lower_bound polarization_compatibility_structure hB).mono n.size le_rfl fun _ _ => rfl
  obtain ⟨Ψ, hΨ, complex_sign_to_zmod2⟩ := recursive_complexity_reduction (by rw [n.hr]; omega) (n.H0.trans n.hh) (n.H2.trans n.H0.symm) n.Hw n.period_matrix_col0
    (by have := n.box_scalar_multiple; omega) (val_complexity_bound_transfer n.ok n.box_power n.box_scalar_multiple h_lift_function)
  obtain ⟨U, hU, hδ⟩ := existence_of_combined_valuation (h₀ := h₀) (y := y) hΨ n.constraint_bound (by
    have h1 := n.multivariate_eval
    have h2 := n.spec_condition_a
    rw [mul_assoc _ _ (b + 1), ← pow_succ, show 3 + 1 = 4 from rfl]
    omega)
  refine ⟨U, hU, fun homogeneous_prime_annihilator => (hδ homogeneous_prime_annihilator).imp fun δ H xl neg_twice_imag_part => ?_⟩
  have h0 := trunc_single_at_zero (H := dual_basis_structure_galois_valuation_descent.H) (by rw [n.H0, n.hh]; omega)
  have h1 := complex_sign_to_zmod2 homogeneous_prime_annihilator (extract_from_word δ xl neg_twice_imag_part)
  simp only [delta_extension_reindex_agreement, selector_eval_at_zero, ite_true, one_ne_zero, ite_false] at h1
  rw [n.H0] at h0 h1
  rw [H, sup_exponential_weight, h0, Int.cast_add, h1, n.hh, pow_succ]
  by_cases q : xl = neg_twice_imag_part
  · simp [q]; field_simp
  · simp [q]

private lemma complex_constraint_structure.split {E : (𝓛.sequence_growth_condition → F) → weight_data} (hψ : 𝓛.good_key_property) {U : (bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F) → weight_data} {homogeneous_prime_annihilator : good_pairing_structure 𝓛 x}
    (H : ∀ L : (bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F) → weight_data, (∀ z, support_in_range 0 1 (L z)) → ∑ z, hermitian_norm dual_basis_structure_galois_valuation_descent.D (L z) ≤ 2 ^ c₁ →
      approx_mod_integer (2 * k₀ / 2 ^ dual_basis_structure_galois_valuation_descent.s) (eval_with_bound dual_basis_structure_galois_valuation_descent.H 1 (∑ z, L z * U z))
        (eval_with_bound dual_basis_structure_galois_valuation_descent.H (1 + k₀) (∑ z, L z * ∑ κ, is_unit_of_is_unit_submodule (homogeneous_prime_annihilator.good κ) * (homogeneous_prime_annihilator.build_chain_data κ).val E (𝓛.reindex_fn z))))
    (δ : delta_function_type 𝓛) (xl neg_twice_imag_part : 𝓛.symmetric_positive_definite_imaginary) :
    approx_mod_integer (2 * k₀ / 2 ^ dual_basis_structure_galois_valuation_descent.s) (eval_with_bound dual_basis_structure_galois_valuation_descent.H 1 (sup_exponential_weight h * U (extract_from_word δ xl neg_twice_imag_part))) (eval_with_bound dual_basis_structure_galois_valuation_descent.H (1 + k₀)
      (sup_exponential_weight h * homogeneous_prime_annihilator.eval_2 (feasible_set_def δ) (fun _ z a b => 𝓛.stab_sup_pi (product_of_evaluations_circuit_complexity_encoding E) z * is_unit_of_is_unit_submodule (a = b)) xl neg_twice_imag_part)) := by
  have h1 := H (fun z => is_unit_of_is_unit_submodule (z = extract_from_word δ xl neg_twice_imag_part) * sup_exponential_weight h) (fun z => (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain.mul (nat_to_poly_degree h)) (by
    rw [Fintype.sum_eq_single (extract_from_word δ xl neg_twice_imag_part) fun z hz => by simp [hz]]
    simpa using height_monotone_bound_multi_step_construction (height_nat_to_poly dual_basis_structure_galois_valuation_descent.D_positive h) n.c1)
  simp only [mul_assoc, sum_ite_eq_right] at h1
  have hl := selector_eval_at_zero δ xl neg_twice_imag_part 0
  have hr := selector_eval_at_zero δ xl neg_twice_imag_part 1
  simp only [ite_true, one_ne_zero, ite_false] at hl hr
  rw [good_sum_decomposition_circuit_complexity_encoding_2 homogeneous_prime_annihilator hψ n.cells, delta_extension_reindex_agreement] at h1
  change approx_mod_integer _ _ (eval_with_bound _ _ (_ * homogeneous_prime_annihilator.eval_2 _ _ (𝓛.pair_of_fin2 0 _) (𝓛.pair_of_fin2 1 _))) at h1
  rwa [hl, hr] at h1
end

open multi_step_construction in
theorem main_contradiction_circuit_complexity_encoding {𝓛 : complex_structure_circuit_complexity_encoding} {V : Val} {dual_basis_structure_galois_valuation_descent : Frame} {p : box_parameter} {y k₀ k₁ r h h₀ x n_complement c₁ c m complement_wrt_subalgebra_sup g m₁ m₃ b w eta_to_fourth : ℕ}
    (n : complex_constraint_structure 𝓛 V dual_basis_structure_galois_valuation_descent p y k₀ k₁ r h h₀ x n_complement c₁ c m complement_wrt_subalgebra_sup g m₁ m₃ b w eta_to_fourth) {E : (𝓛.sequence_growth_condition → F) → weight_data} (hψ : 𝓛.good_key_property)
    (hn : 𝓛.bounded_collision_scheme n_complement) (hE : ∀ z, hermitian_norm dual_basis_structure_galois_valuation_descent.D (E z) ≤ 2 ^ complement_wrt_subalgebra_sup ∧ support_in_range 0 (1 + k₀) (E z))
    (rank_one_matrix_map : ∀ f : (bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F) → weight_data, @expressible_by_small_shifted_circuit Val.nil_list _ _ y f →
      ∃ homogeneous_prime_annihilator : good_pairing_structure 𝓛 x, ∀ L : (bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F) → weight_data, (∀ z, support_in_range 0 1 (L z)) → ∑ z, hermitian_norm dual_basis_structure_galois_valuation_descent.D (L z) ≤ 2 ^ c₁ →
        approx_mod_integer (2 * k₀ / 2 ^ dual_basis_structure_galois_valuation_descent.s) (eval_with_bound dual_basis_structure_galois_valuation_descent.H 1 (∑ z, L z * f z))
          (eval_with_bound dual_basis_structure_galois_valuation_descent.H (1 + k₀) (∑ z, L z * ∑ κ, is_unit_of_is_unit_submodule (homogeneous_prime_annihilator.good κ) * (homogeneous_prime_annihilator.build_chain_data κ).val E (𝓛.reindex_fn z))))
    (cells : ∀ j : Fin (𝓛.H + 1),
      box_decomposition_property dual_basis_structure_galois_valuation_descent 𝓛 E h (1 + k₀ + j * k₁) k₁ c m (1 + k₀ + (𝓛.H + 1) * k₁ + 1) r p) : False := by
  choose mid h_choose_r hmid mid_bound using cells
  have hj : ∀ (j : Fin (𝓛.H + 1)) (k : ℕ), j * k + k ≤ (𝓛.H + 1) * k := fun j k => by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k j.2
  have hr := n.hr
  choose polarization_compatibility_structure hB h_polarization h_polarization_compat using fun j : Fin (𝓛.H + 1) =>
    (mid_bound j (1 + k₀ + (𝓛.H + 1) * k₁ + 1 + j * p.poly_range_in_domain) (by omega) (by have := hj j p.poly_range_in_domain; omega)).pad_prefix 𝓛.simultaneous_diagonalization_data n.faces
  obtain ⟨U, hU, hδ⟩ := n.lemma_x hψ hn hB
  obtain ⟨homogeneous_prime_annihilator, h_t_3⟩ := rank_one_matrix_map U hU
  obtain ⟨δ, hδ⟩ := hδ homogeneous_prime_annihilator
  have g1 := n.g1
  have card_bound_2 := n.card_bound_2
  have m3_upper_bound := n.m3_upper_bound
  have h_bound_104 := n.h_bound_104
  rw [add_mul] at g1 m3_upper_bound
  have power_sum_le_m3 : m * 2 ^ 𝓛.T + p.cm * 2 ^ 𝓛.T ≤ m₃ := le_of_add_le_left (le_of_add_le_left m3_upper_bound)
  have hΓ : card 𝓛.type_g ≤ 2 ^ g := card_space.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hS : card 𝓛.symmetric_positive_definite_imaginary ≤ 2 ^ g := symmetric_positive_definite_imaginary_cardinality.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hh : (𝓛.H + 3) * (g + m₃) + m₃ + dual_basis_structure_galois_valuation_descent.s ≤ h := by
    rw [show 𝓛.H + 4 = 𝓛.H + 3 + 1 from rfl, add_mul (𝓛.H + 3)] at h_bound_104; omega
  have h_dual_pair_norm_bound : ∀ j z (a b : bool_vec 𝓛.T → 𝓛.simultaneous_diagonalization_data → F), hermitian_norm dual_basis_structure_galois_valuation_descent.D (mid j z * is_unit_of_is_unit_submodule (a = b)) ≤ 2 ^ m₃ := fun j z a b =>
    height_mul_by_unit_le_pow (height_monotone_bound_multi_step_construction (hmid j z).1 (by omega)) (is_sign_type_value.is_unit_of_is_unit_submodule _)
  have central_idempotent_all : ∀ j z (a b : bool_vec 𝓛.T → 𝓛.simultaneous_diagonalization_data → F), support_in_range 0 (1 + k₀ + j.1 * k₁ + k₁) (mid j z * is_unit_of_is_unit_submodule (a = b)) :=
    fun j z a b => (hmid j z).2.mul (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain
  have h_counting_ineq := main_counting_inequality_multi_step_construction homogeneous_prime_annihilator (feasible_set_def δ) h (r := r) (fun j => approx_with_indicator (h_choose_r j)) (by omega) (by omega)
    (fun j z a b => (weight_property_preservation_2 (fun z => (hE z).2) z).mul (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain) central_idempotent_all
    (fun j z a b => height_mul_by_unit_le_pow (height_monotone_bound_multi_step_construction (weight_bound_composition (fun z => (hE z).1) z) (by omega)) (is_sign_type_value.is_unit_of_is_unit_submodule _))
    (fun j z a b => height_monotone_bound_multi_step_construction (h_dual_pair_norm_bound j z a b) (by omega)) (by omega) hΓ hS n.constraint_bound_2
  have pure := single_step_counting_bound homogeneous_prime_annihilator (feasible_set_def δ) h (i := 1 + k₀ + (𝓛.H + 1) * k₁) (by omega)
    (fun j z a b => (central_idempotent_all j z a b).mono le_rfl (by have := hj j k₁; omega)) h_dual_pair_norm_bound (by omega) hΓ hS
    (by rw [n.H1]; omega)
  have h_counting := main_counting_inequality_multi_step_construction homogeneous_prime_annihilator (feasible_set_def δ) h (r := r) (fun j => h_polarization_compat j ((𝓛.H + 3) * (g + m₃)) (by omega)) (by omega)
    hr.ge (fun j z a b => (central_idempotent_all j z a b).mono le_rfl (by have := hj j k₁; omega)) (fun j z a b => (h_polarization j _).2) h_dual_pair_norm_bound
    (fun j z a b => height_monotone_bound_multi_step_construction (h_polarization j _).1 (by omega)) (by omega) hΓ hS le_rfl
  rw [← hr] at h_counting
  obtain ⟨A, hA, ha, hc⟩ := matrix_rank_approximation_composition_multi_step_construction_2 (r := r) (fun xl neg_twice_imag_part => hδ xl neg_twice_imag_part ▸ n.split hψ h_t_3 δ xl neg_twice_imag_part) h_counting_ineq pure h_counting
    (by omega)
  refine rank_approximation_contradiction (R := 4 * r * (2 * (dual_basis_structure_galois_valuation_descent.D * h) + 1) ^ r * card 𝓛.type_g) symmetric_positive_definite_imaginary_cardinality A (hA.trans ?_) ha hc n.acc
    (card_space (𝓛 := 𝓛) ▸ n.modified_energy_functional)
  have hk : (((𝓛.H + 1) * k₁ : ℕ) : ℝ) + ((𝓛.H + 1) * p.poly_range_in_domain : ℕ) ≤ 2 * r := by exact_mod_cast (by omega)
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right hk (by unfold Frame.ρ; positivity)).trans_eq ?_
  unfold Frame.ρ
  push_cast
  ring

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
