module

public import Proofs.recursive_construction_bound
public import Proofs.bounded_code_existence
public import Proofs.poly_circuit_encoding
import Proofs.box_counting_inequalities
import Proofs.box_cover_existence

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

def make_step_parameter (x C K v w : ℕ) : box_parameter := ⟨3, C * K * v * r_log_bound w, C * K * v * r_log_bound w, 0, x * v⟩

def inductive_step_propagation (x c c₂ C : ℕ) : Prop := ∀ (V : Val) (dual_basis_structure_galois_valuation_descent : Frame) (T h i₀ i₁ v₀ K n : ℕ), flatness_bound_condition V dual_basis_structure_galois_valuation_descent x C T h i₀ i₁ v₀ K n →
  ∀ (i W W' N k τ w : ℕ) (p : box_parameter), i₀ ≤ i → i + 3 ≤ i₁ → N ≤ 2 ^ k → 2 * k ≤ τ → C * (τ + 1) ≤ w → n ∣ w →
    48 * n ≤ w → 2 ^ (T / 2 + C) ≤ W → C * (W * N) ≤ 2 ^ T → T ≤ N * w → v₀ ≤ W * N * w → c * W ≤ c₂ * W' →
    polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds dual_basis_structure_galois_valuation_descent T h (i + 3) p W' (c₂ * N) (τ + C) w → polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds dual_basis_structure_galois_valuation_descent T h i (make_step_parameter x C K (W * N * w) w + p) W N τ (x * w)

private lemma nat_add_right_comm (a b c : ℕ) : a + (b + c) = a + c + b := by omega

theorem scaled_projection (e : ℕ) : ∃ x c c₂ C : ℕ, 2 ≤ c ∧ c ^ e ≤ x ∧ 2 ≤ c₂ ∧ c₂ ^ 2 ≤ 2 ^ C ∧ x ≤ C ∧ inductive_step_propagation x c c₂ C := by
  obtain ⟨l, integral_operator_analytic, restrict_theta_to_j⟩ := matrix_reduction_relation.existence_of_box_cover
  obtain ⟨x, j, hj, hx⟩ := matrix_reduction_relation.exists_power_bound_for_exponent_pair e l
  obtain ⟨C₁, tr⟩ := @transfer Val.nil_list (x + 1) (2 * (x + 2)) (by omega)
  obtain ⟨C₂, ins⟩ := @recursive_step_exists_bound Val.nil_list x C₁
  obtain ⟨E, hE⟩ : ∃ E, C₂ + 1 = E := ⟨_, rfl⟩
  obtain ⟨C, c1, c2, matrix_divisibility_implies_subspace_preservation⟩ : ∃ C, (l * (j + 1) * 2 ^ j * 64) ^ 2 ≤ C ∧ 8 * (x + 2) + j + E ≤ C ∧
      400000 * (E + 2) + E * (2 * (1000 * (x + 1 + 2) ^ 2) + 6) + 5 * (l * 8 ^ j * 64) ≤ C :=
    ⟨_, le_max_left _ _, by rw [← max_le_iff]; exact le_max_right _ _⟩
  have p1 : 0 < l ^ 2 * (j + 1) ^ 5 := by positivity
  have p2 : 0 < l * (j + 1) * 2 ^ j := by positivity
  refine ⟨x, _, l * (j + 1) * 2 ^ j * 64, C, by rw [mul_assoc]; omega, hx, by omega, c1.trans Nat.lt_two_pow_self.le,
    by omega, ?_⟩
  rintro V dual_basis_structure_galois_valuation_descent T h i₀ i₁ v₀ K n ⟨hF, hΔ, hT, -, -, hK, C₀, C₀', β, φ, ⟨-, hφ⟩, map_4, e1, e2, phi_preserves_sum_condition, bounded_rational_projection_from_linear_map⟩ i W W' N k τ w p
    i0 choice_I2_lower_bound hN hk hw perturbation_weight dual_pair_bound hW h_size_component_2 height_bound_witness ratio_le_sum_cross hc pb Q J coproduct_type Kv _ _ _ _ hQ left_kernel_of_one_minus_eps h_bound_product h_box_count_ineq
  have e_le_c : E ≤ C := by omega
  have monic_power_data : E * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ e_le_c).trans hw
  have period_matrix_col0 : τ + C₂ + 1 ≤ w := by
    rw [← hE, add_mul, mul_add] at monic_power_data; omega
  have period_matrix_col1 : k + 6 ≤ w := le_trans (by omega) ((Nat.mul_le_mul_right _ (show 6 ≤ C by omega)).trans hw)
  have height_bound_implications : 1 ≤ N := Nat.pos_of_ne_zero fun o => by rw [o] at height_bound_witness; omega
  have h_extend_w : C ≤ W := (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))).trans hW
  have h_witness_129 : W ≤ 2 ^ T :=
    (Nat.le_mul_of_pos_right _ height_bound_implications).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans h_size_component_2)
  have twisted_period_cond : T / 2 + C ≤ T := (Nat.pow_le_pow_iff_right one_lt_two).1 (hW.trans h_witness_129)
  have aeval_cone_gen_resultant : C ≤ 2 ^ T * W * N :=
    h_extend_w.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ height_bound_implications))
  have hv' : v₀ * 2 ^ T ≤ 2 ^ T * W * N * w := (Nat.mul_le_mul_right _ ratio_le_sum_cross).trans_eq (by ring)
  have ws : w ≤ K * w * r_log_bound w :=
    (Nat.le_mul_of_pos_left _ hK).trans (Nat.le_mul_of_pos_right _ (by unfold r_log_bound; positivity))
  have product_upper_set := fun i' x' a b c => hφ V dual_basis_structure_galois_valuation_descent.D i' w x' (map_4 i' a b) bounded_rational_projection_from_linear_map perturbation_weight dual_pair_bound c
  have HI := ins V dual_basis_structure_galois_valuation_descent.D i _ w _ (matrix_reduction_relation.predicate_monotone_in_s (diophantine_approximation_bound_circuit_complexity_encoding (product_upper_set i x i0 (by omega) (by omega)) ws)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)))) fun x' a =>
      tr V dual_basis_structure_galois_valuation_descent.D (i + 1) _ x' w _ a (diophantine_approximation_weakening (product_upper_set (i + 1) x' (by omega) (by omega) a) a ws)
  have structure_property_gamma := matrix_reduction_relation.bounded_set_condition_under_arithmetic_hypotheses (K := K) (by omega) (show 1 ≤ w by omega) aeval_cone_gen_resultant
    (e1.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hv')) e2 phi_preserves_sum_condition
  have step := matrix_reduction_relation.finite_product_over_index HI (hF.sub_2 i0 (by omega) choice_I2_lower_bound) Q J coproduct_type hQ left_kernel_of_one_minus_eps hN h_bound_product hk (by omega) (by omega) monic_power_data
    (le_trans (by rw [mul_left_comm]; exact Nat.mul_le_mul_right _ e_le_c) h_size_component_2)
    (matrix_reduction_relation.predicate_monotone_in_upper_bound structure_property_gamma (by rw [mul_left_comm]; exact Nat.mul_le_mul_right _ e_le_c)) (Nat.mul_div_le _ _)
    (hΔ.trans hv') le_rfl fun J' _ hJ' => restrict_theta_to_j Q J' hQ (hJ'.trans (Nat.mul_le_mul_right _ hj)) hN
      ((Nat.pow_le_pow_right two_pos (by omega)).trans hW) h_witness_129 (by omega) height_bound_witness period_matrix_col0 period_matrix_col1 (by omega) hc pb
  obtain ⟨box_power, box_scalar_multiple⟩ := matrix_reduction_relation.box_extend_same_offset (U := C * K * (W * N * w) * r_log_bound w) matrix_divisibility_implies_subspace_preservation (by omega) ws
    (matrix_reduction_relation.sq_le_two_pow_approximation_growth_bounds (by omega) hW (by omega) height_bound_witness) (by ring)
  refine matrix_reduction_relation.box_monotone_extension (matrix_reduction_relation.box_card_substitution_box_counting_inequalities_2 (by simpa using h_box_count_ineq) step) rfl ?_ ?_ le_rfl (Nat.add_le_add_right ?_ _)
  · exact le_trans (le_of_eq (nat_add_right_comm ..)) (Nat.add_le_add_right box_power p.cm)
  · exact le_trans (le_of_eq (nat_add_right_comm ..)) (Nat.add_le_add_right box_scalar_multiple p.s)
  · exact le_of_eq (show W * (N * (x * w)) = x * (W * N * w) by ring)

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
