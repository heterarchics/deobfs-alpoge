module
public import Proofs.recursive_decomposition_step
public import Proofs.circuit_complexity_decomposition
public import Proofs.circuit_complexity_encoding_10
import Proofs.box_counting_dual_bound
import Proofs.box_decomposition_existence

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

def make_step_parameter (x C K v w : ℕ) : box_parameter := ⟨3, C * K * v * is_pow_of_succ w, C * K * v * is_pow_of_succ w, 0, x * v⟩

def inductive_step_propagation (x c c₂ C : ℕ) : Prop := ∀ (V : Val) (dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame) (T h i₀ i₁ v₀ K n : ℕ), flatness_parameters_condition V dual_pair_condition_orthogonal_partial_sums_bilinear_forms x C T h i₀ i₁ v₀ K n →
  ∀ (i W W' N k τ w : ℕ) (p : box_parameter), i₀ ≤ i → i + 3 ≤ i₁ → N ≤ 2 ^ k → 2 * k ≤ τ → C * (τ + 1) ≤ w → n ∣ w →
    48 * n ≤ w → 2 ^ (T / 2 + C) ≤ W → C * (W * N) ≤ 2 ^ T → T ≤ N * w → v₀ ≤ W * N * w → c * W ≤ c₂ * W' →
    box_unified_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h (i + 3) p W' (c₂ * N) (τ + C) w → box_unified_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i (make_step_parameter x C K (W * N * w) w + p) W N τ (x * w)

private lemma nat_add_comm_rearrange (a b c : ℕ) : a + (b + c) = a + c + b := by
  omega

theorem convex_combination_toward_point (e : ℕ) : ∃ x c c₂ C : ℕ, 2 ≤ c ∧ c ^ e ≤ x ∧ 2 ≤ c₂ ∧ c₂ ^ 2 ≤ 2 ^ C ∧ x ≤ C ∧ inductive_step_propagation x c c₂ C := by
  obtain ⟨l, hl, valuation_extension_obstruction⟩ := field_lifting_and_implicit_function.box_decomposition_existence
  obtain ⟨x, j, hxj, hx⟩ := field_lifting_and_implicit_function.exists_power_of_two_bound e l
  obtain ⟨C₁, number_theoretic_transfer⟩ := @transfer Val.sub_base_case (x + 1) (2 * (x + 2)) (by omega)
  obtain ⟨C₂, HI⟩ := @inductive_step_for_decomposition Val.sub_base_case x C₁
  obtain ⟨C, spectrum_map_comp, implication_chain, valuation_bound_6⟩ : ∃ C, (l * (j + 1) * 2 ^ j * 64) ^ 2 ≤ C ∧ 8 * (x + 2) + j + (C₂ + 1) ≤ C ∧
      400000 * (C₂ + 1 + 2) + (C₂ + 1) * (2 * (1000 * (x + 3) ^ 2) + 6) + 5 * (l * 8 ^ j * 64) ≤ C :=
    ⟨_, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have l_ne_one : 1 ≤ l ^ 2 * (j + 1) ^ 5 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have linear_le_tower : 1 ≤ l * (j + 1) * 2 ^ j := Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨x, 64 * l ^ 2 * (j + 1) ^ 5, l * (j + 1) * 2 ^ j * 64, C,
    (by norm_num : 2 ≤ 64 * 1).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 64 l_ne_one), hx,
    (by norm_num : 2 ≤ 1 * 64).trans (Nat.mul_le_mul_right 64 linear_le_tower),
    spectrum_map_comp.trans Nat.lt_two_pow_self.le, by omega, ?_⟩
  intro V dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i₀ i₁ v₀ K n filter_condition_structure i W W' N k τ w p hi₀ hi₁ h_cast_left h_aeval_ne_zero_6 solution_bundle_eq norm_sq_bound_6 h_four_le_b_pow hW h_intro_38 h_degree_le_n hv₀ s_comp_c_eq HP
  obtain ⟨h_eval_factor, hΔ, cast_expansion_eq, quadratic_form_real_part_nonnegativity, norm_eq_self_2, hK0, C₀, C₀', β, φ, pair_second_component, has_fderiv_series, h1, h2, h3, hD⟩ := filter_condition_structure
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (by rintro rfl; simp at h_degree_le_n; omega)
  have inv_decomp_hypotheses : W ≤ 2 ^ T := le_trans (calc W = 1 * (W * 1) := by ring
    _ ≤ C * (W * N) := by gcongr; omega) h_intro_38
  have iterated_tower_bounds_2 : T / 2 + C ≤ T := (Nat.pow_le_pow_iff_right (by norm_num)).1 (hW.trans inv_decomp_hypotheses)
  have h_extend_w : C ≤ W := Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hW)
  have hw1 : 1 ≤ w := by omega
  have hlg : 1 ≤ is_pow_of_succ w := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hws : w ≤ K * w * is_pow_of_succ w := calc w = 1 * w * 1 := by ring
    _ ≤ K * w * is_pow_of_succ w := by gcongr; omega
  have hQ : ∀ i', i₀ ≤ i' → i' < i₁ → ∀ x' ≤ x + 1, gowers_sphere_energy_bounds dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D i' (parameter_tuple_construction K (x + 1) C₀ C₀' β w) x' w (K * w * is_pow_of_succ w) :=
    fun i' a b x' hx' => pair_second_component.2 V dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D i' w x' (has_fderiv_series i' a b) hD norm_sq_bound_6 h_four_le_b_pow hx'
  have hI := HI V dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D i _ w _
    (field_lifting_and_implicit_function.monotone_in_s_box_counting_inequalities (counting_bound_direct (hQ i hi₀ (by omega) x (by omega)) hws) (by gcongr; omega))
    fun x' hx' => number_theoretic_transfer V dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (i + 1) _ x' w _ hx' (counting_bound_with_upper_estimate (hQ (i + 1) (by omega) (by omega) x' hx') hx' hws)
  have monic_power_data : (C₂ + 1) * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ (by omega)).trans solution_bundle_eq
  have z_sub_x_ne_zero : 8 * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ (by omega)).trans solution_bundle_eq
  have h_mul_vec_eq_zero : τ + C₂ + 1 ≤ w := by
    have := Nat.le_mul_of_pos_left τ (show 0 < C by omega)
    rw [Nat.mul_succ] at solution_bundle_eq; omega
  have aeval_cone_gen_resultant : C ≤ 2 ^ T * W * N := h_extend_w.trans (calc W = 1 * W * 1 := by ring
    _ ≤ 2 ^ T * W * N := by gcongr; exact Nat.one_le_two_pow)
  have h_witt := field_lifting_and_implicit_function.bound_under_conditions (K := K) (β := β) (by omega) hw1 aeval_cone_gen_resultant
    (h1.trans (le_of_le_of_eq (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C₀ hv₀)) (by ring))) h2 h3
  have make_tuple := field_lifting_and_implicit_function.dual_resource_bound (U := C * K * (W * N * w) * is_pow_of_succ w) valuation_bound_6 hw1 hws
    (field_lifting_and_implicit_function.square_bound_via_exponential (by omega) hW (by omega) h_degree_le_n) (by ring)
  intro Q J coproduct_type Kv _ _ _ _ one_minus_eps_commutes_with_ad height_sum_bound_5 h_bound_product h_box_count_ineq
  have H := field_lifting_and_implicit_function.finite_product_over_index (E := C₂ + 1) (σ := 2 ^ T * W * N / (8 * (x + 2))) hI
    (h_eval_factor.comp_2 hi₀ (by omega) hi₁) Q J coproduct_type one_minus_eps_commutes_with_ad height_sum_bound_5 h_cast_left h_bound_product h_aeval_ne_zero_6 (by omega) (by omega) monic_power_data
    (le_of_eq_of_le (by ring) ((Nat.mul_le_mul_right _ (show C₂ + 1 ≤ C by omega)).trans h_intro_38))
    (field_lifting_and_implicit_function.monotone_in_u h_witt (le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ (show C₂ + 1 ≤ C by omega))))
    (Nat.mul_div_le _ _) (hΔ.trans (le_of_le_of_eq (Nat.mul_le_mul_right _ hv₀) (by ring))) le_rfl
    fun J' _ hJ' => valuation_extension_obstruction (i := i + 3) (τ := τ + C₂) (p := p) Q J' one_minus_eps_commutes_with_ad
      (hJ'.trans (Nat.mul_le_mul_right N hxj)) h_cast_left ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hW) inv_decomp_hypotheses
      (by omega) h_degree_le_n h_mul_vec_eq_zero (by omega) (by omega) s_comp_c_eq HP
  refine field_lifting_and_implicit_function.box_card_substitution_box_counting_inequalities_3 (by simpa using h_box_count_ineq) (field_lifting_and_implicit_function.box_monotonicity H (nat_add_comm_rearrange 3 p.bounded_complexity_in_range 0) ?_ ?_
    (show 0 + (p.α + 0) ≤ 0 + p.α by omega) ?_)
  · exact (nat_add_comm_rearrange _ _ _).trans_le (Nat.add_le_add_right make_tuple.1 _)
  · exact (nat_add_comm_rearrange _ _ _).trans_le (Nat.add_le_add_right make_tuple.2 _)
  · exact le_of_eq (show W * (N * (x * w)) + (p.S + 0) = x * (W * N * w) + p.S by ring)

end
end entropy_decomposition_determinant.circuit_complexity_encoding
