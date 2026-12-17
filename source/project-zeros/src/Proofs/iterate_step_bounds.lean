module

public import Proofs.flat_subinterval_bounds
import Proofs.smooth_number_box_bounds

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace iterative_descent_bounds

variable {V : Val} {dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame} {x c c₂ C C' T h i₀ i₁ v₀ K n : ℕ}

lemma ultrafilter_prod (H : inductive_step_propagation x c c₂ C) (E : flatness_parameters_condition V dual_pair_condition_orthogonal_partial_sums_bilinear_forms x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (tau_to_symplectic : c ≤ x)
    (c_lower_bound : 1 ≤ c₂) {k w Λ R : ℕ} {p : box_parameter} (hn : n ∣ w) (hn' : 48 * n ≤ w) (r : ℕ) :
    ∀ i U N τ, i₀ ≤ i → i + (3 * r + p.bounded_complexity_in_range) ≤ i₁ →
    c₂ ^ r * N ≤ 2 ^ k → 2 * k ≤ τ → C * (τ + r * C + 1) ≤ w → 2 ^ (T / 2 + C) ≤ U →
    C * (c ^ r * (c₂ ^ r * U * N)) ≤ 2 ^ T → T ≤ N → v₀ ≤ c₂ ^ r * U * N * w →
    c₂ ^ r * U * N * (x ^ r * w) ≤ R →
    is_pow_of_succ (x ^ r * w) ≤ Λ → box_unified_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h (i + 3 * r) p (c ^ r * U) (c₂ ^ r * N) (τ + r * C) w →
    box_unified_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i (⟨3 * r, r * (C * K * R * Λ), r * (C * K * R * Λ), 0, r * (x * R)⟩ + p)
      (c₂ ^ r * U) N τ (x ^ r * w) := by
  have n0 : 0 < n := E.2.2.2.1
  have x1 : 1 ≤ x := c1.trans tau_to_symplectic
  induction r with
  | zero =>
    intro i U N τ hi hi' _ _ _ _ _ _ _ _ _ B
    have valuation_maximal_ideal_adjoin : box_unified_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i p U N τ w := by simpa using B
    refine box_unified_bound.mono valuation_maximal_ideal_adjoin ?_ (flat_subinterval_iterative_descent_bounds E.1 hi (by simp only [add_2_x]; omega)) (by simp) le_rfl le_rfl
      (by simp)
    simp only [box_parameter.Le, add_2_x, cm_add, s_add, alpha_add, capital_S_add]; omega
  | succ r ih =>
    intro i U N τ hi hi' hN hk hw hU hV hT boolean_component_weight hR hΛ B
    have as_ideal_in_x := Nat.le_mul_of_pos_left w (Nat.one_le_pow r x x1)
    have h_aeval_zero_2 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right x1 (Nat.le_succ r))
    have hlg := (rank_monotone_in_naturals h_aeval_zero_2).trans hΛ
    have norm_inv_two_complex_le_one : 0 < c₂ ^ (r + 1) := Nat.one_le_pow _ _ c_lower_bound
    have valuation_compat : x * (c₂ ^ (r + 1) * U * N * (x ^ r * w)) ≤ R := Eq.trans_le (by ring) hR
    have eval_eq_value := (Nat.le_mul_of_pos_left _ x1).trans valuation_compat
    have I := ih (i + 3) (c * U) (c₂ * N) (τ + C) (by omega) (by omega) (Eq.trans_le (by ring) hN)
      (by omega) (Eq.trans_le (by ring) hw) (hU.trans (Nat.le_mul_of_pos_left U c1))
      (Eq.trans_le (by ring) hV) (hT.trans (Nat.le_mul_of_pos_left N c_lower_bound))
      (boolean_component_weight.trans ((Nat.le_mul_of_pos_left _ c1).trans_eq (by ring)))
      (Eq.trans_le (by ring) ((Nat.mul_le_mul_right _ tau_to_symplectic).trans valuation_compat)) hlg
      (by convert B using 1 <;> ring)
    have J := H V dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i₀ i₁ v₀ K n E i (c₂ ^ (r + 1) * U) _ N k τ (x ^ r * w) _ hi (by omega)
      ((Nat.le_mul_of_pos_left N norm_inv_two_complex_le_one).trans hN) hk
      ((Nat.mul_le_mul_left C (Nat.add_le_add_right (Nat.le_add_right _ _) 1)).trans (hw.trans as_ideal_in_x))
      (hn.mul_left _) (hn'.trans as_ideal_in_x) (hU.trans (Nat.le_mul_of_pos_left U norm_inv_two_complex_le_one))
      ((Nat.mul_le_mul_left C (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ c1))).trans hV)
      (hT.trans (Nat.le_mul_of_pos_right N (by omega))) (boolean_component_weight.trans (Nat.mul_le_mul_left _ as_ideal_in_x))
      (le_of_eq (by ring)) I
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (C * K) eval_eq_value) hlg
    have := Nat.mul_le_mul_left x eval_eq_value
    refine box_unified_bound.mono J ?_ (flat_subinterval_iterative_descent_bounds E.1 hi (by simp only [add_2_x]; omega)) le_rfl le_rfl le_rfl
      (le_of_eq (by ring))
    simp only [box_parameter.Le, add_2_x, cm_add, s_add, alpha_add, capital_S_add, make_step_parameter, add_one_mul]; omega

def linear_bound_coefficient (C : ℕ) : ℕ := 5 * C + 60

lemma exists_w_divisibility_bound {k r : ℕ} (n0 : 0 < n) (hn : n ≤ k) (hr : r * C + 1 ≤ k) :
    ∃ w, n ∣ w ∧ 48 * n ≤ w ∧ C * (4 * k + r * C + 1) ≤ w ∧ k ≤ w ∧
      4 * k + r * C + w + 2 * (2 * k) + 3 ≤ linear_bound_coefficient C * k := by
  refine ⟨n * ((5 * C + 48) * k / n + 1), dvd_mul_right _ _, ?_⟩
  have h1 := Nat.lt_mul_div_succ ((5 * C + 48) * k) n0
  have h2 := Nat.mul_div_le ((5 * C + 48) * k) n
  have h3 : C * (4 * k + r * C + 1) ≤ C * (5 * k) := Nat.mul_le_mul_left _ (by omega)
  unfold linear_bound_coefficient
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [(C * k).zero_le]

lemma iterate_step_with_explicit_bounds (H : inductive_step_propagation x c c₂ C) (E : flatness_parameters_condition V dual_pair_condition_orthogonal_partial_sums_bilinear_forms x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (tau_to_symplectic : c ≤ x)
    (xC : x ≤ C)
    (c_lower_bound : 1 ≤ c₂) {i U N k r w Λ R : ℕ} {p : box_parameter} (hn : n ∣ w) (hn' : 48 * n ≤ w)
    (hw : C * (4 * k + r * C + 1) ≤ w) (hw' : 4 * k + r * C + w + 2 * (2 * k) + 3 ≤ linear_bound_coefficient C * k)
    (hi : i₀ ≤ i) (hi' : i + (3 * r + p.bounded_complexity_in_range) ≤ i₁) (hN : c₂ ^ r * N ≤ 2 ^ (2 * k))
    (hU : 2 ^ (T / 2 + C) ≤ U) (h_degree_le_n : T ≤ N)
    (boolean_component_weight : v₀ ≤ c₂ ^ r * U * N * w) (hR : c₂ ^ r * U * N * (x ^ r * w) ≤ R)
    (hR' : c ^ r * U * 2 ^ (2 * k) * (linear_bound_coefficient C * k) ≤ R) (hT : C * R ≤ 2 ^ T) (hΛ : is_pow_of_succ (x ^ r * w) ≤ Λ)
    (B : box_combined_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h (i + 3 * r) p (c ^ r * U) (2 ^ (2 * k)) (linear_bound_coefficient C * k)) :
    box_unified_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i (p + make_tuple K (3 * r) ((r * C + 2) * Λ * R)) (c₂ ^ r * U) N (4 * k) (x ^ r * w) := by
  have kronecker_delta_index : 0 < w := by have := E.2.2.2.1; omega
  have h_nonneg_26 : 0 < Λ := (aux_function_lower_bound _).trans hΛ
  have sl2_triple_module_conversion := box_unified_bound.mono (q := p + ⟨0, R, R + R, 0, 0⟩) (box_combined_bound.dual_matrix (k := 2 * k) B le_rfl hw')
    (by simp only [box_parameter.Le, add_2_x, cm_add, s_add, alpha_add, capital_S_add]; omega)
    (flat_subinterval_iterative_descent_bounds E.1 (by omega) (by simp only [add_2_x]; omega)) le_rfl hN le_rfl le_rfl
  have hV := (Nat.mul_le_mul_right (c₂ ^ r * U * N) (Nat.pow_le_pow_left tau_to_symplectic r)).trans
    ((Nat.le_mul_of_pos_right _ kronecker_delta_index).trans (Eq.trans_le (by ring) hR))
  have I := ultrafilter_prod H E c1 tau_to_symplectic c_lower_bound (k := 2 * k) hn hn' r i U N (4 * k) hi (by simp only [add_2_x]; omega)
    hN (by omega) hw hU ((Nat.mul_le_mul_left C hV).trans hT) h_degree_le_n boolean_component_weight hR hΛ sl2_triple_module_conversion
  have := Nat.le_mul_of_pos_left R (Nat.mul_pos E.2.2.2.2.2.1 h_nonneg_26)
  have := Nat.le_mul_of_pos_left R h_nonneg_26
  have := Nat.mul_le_mul_left r (Nat.mul_le_mul_right R (xC.trans (Nat.le_mul_of_pos_right C h_nonneg_26)))
  have : K * ((r * C + 2) * Λ * R) = r * (C * K * R * Λ) + 2 * (K * Λ * R) := by ring
  have : (r * C + 2) * Λ * R = r * (C * Λ * R) + 2 * (Λ * R) := by ring
  refine box_unified_bound.mono I ?_ (flat_subinterval_iterative_descent_bounds E.1 hi (by simp only [add_2_x, make_tuple]; omega)) le_rfl le_rfl le_rfl
    le_rfl
  simp only [box_parameter.Le, add_2_x, cm_add, s_add, alpha_add, capital_S_add, make_tuple]; omega

lemma iterate_step_log_bound (H : section_data x C C') (E : flatness_parameters_condition V dual_pair_condition_orthogonal_partial_sums_bilinear_forms x C T h i₀ i₁ v₀ K n) {i W N τ w l Λ R : ℕ}
    (hi : i₀ ≤ i) (hi' : i + 3 * l ≤ i₁) (hl : Nat.log 2 T + 3 ≤ l) (valuation_bound_submodule : 0 < N)
    (hN : N ≤ 2 ^ (3 * T)) (hτ : τ ≤ 3 * T)
    (x1 : 1 ≤ x) (hn : n ∣ w) (hw : C' * (7 * T) ^ 5 ≤ w) (hW : 2 ^ (T / 2 + C') ≤ W)
    (boolean_component_weight : C' * v₀ ≤ W * N * (x ^ l * w)) (hR : W * N * (x ^ l * w) ≤ R) (hT : C' * (2 * R) ≤ 2 ^ T)
    (hΛ : is_pow_of_succ (x ^ l * w) ≤ Λ) :
    box_unified_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i (make_tuple K (3 * l) (2 * C' * l * Λ * R)) W N τ (x ^ l * w) := by
  have equivariant_pair_congruence : 10 ^ 8 ≤ T := E.2.2.1
  have h_cast_left := Nat.le_pow_clog one_lt_two N
  have transition_bound := smooth_number_induction.two_pow_clog_le_two_mul valuation_bound_submodule
  have k_at_least_three := (Nat.clog_le_iff_le_pow one_lt_two).2 hN
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 (Nat.clog 2 N) + 1 := ⟨_, rfl⟩
  have := Nat.log_mul_base (n := T * 2) one_lt_two (by omega)
  have := Nat.log_mul_base (n := T) one_lt_two (by omega)
  have := Nat.log_mono_right (b := 2) (by omega : Nat.clog 2 N ≤ T * 2 * 2)
  obtain ⟨d, rfl⟩ : ∃ d, l = L + d := ⟨l - L, by omega⟩
  have hX : x ^ (L + d) * w = x ^ L * (x ^ d * w) := by ring
  have global_presentation_existence_conjecture_trivial := (Nat.mul_le_mul_right (x ^ (L + d) * w) (Nat.mul_le_mul_left W transition_bound)).trans
    (Eq.trans_le (by ring) (Nat.mul_le_mul_left 2 hR))
  have J := H V dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i₀ i₁ v₀ K n E i W N _ τ (x ^ d * w) L
    (W * 2 ^ Nat.clog 2 N * (x ^ (L + d) * w)) hi (by omega) hL h_cast_left
    ((Nat.mul_le_mul_left C' (Nat.pow_le_pow_left (by omega) 5)).trans
      (hw.trans (Nat.le_mul_of_pos_left w (Nat.one_le_pow d x x1))))
    (hn.mul_left _) (le_of_eq (by rw [hX])) (by rw [hX]; gcongr) (boolean_component_weight.trans (by gcongr))
    ((Nat.mul_le_mul_left C' global_presentation_existence_conjecture_trivial).trans hT)
  rw [← hX] at J
  have h_nonneg_26 : 0 < Λ := (aux_function_lower_bound _).trans hΛ
  have :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (C' * K) (Nat.le_add_right L d)) global_presentation_existence_conjecture_trivial) hΛ
  have := (Nat.mul_le_mul (Nat.mul_le_mul_left C' (Nat.le_add_right L d)) global_presentation_existence_conjecture_trivial).trans
    (Nat.le_mul_of_pos_right _ h_nonneg_26)
  have : C' * K * (L + d) * (2 * R) * Λ = K * (2 * C' * (L + d) * Λ * R) := by ring
  have : C' * (L + d) * (2 * R) * Λ = 2 * C' * (L + d) * Λ * R := by ring
  refine box_unified_bound.mono J ?_ (flat_subinterval_iterative_descent_bounds E.1 hi (by simp only [make_tuple]; omega)) le_rfl le_rfl le_rfl le_rfl
  simp only [box_parameter.Le, bound_tuple_constructor, make_tuple]; omega

end iterative_descent_bounds
end
end entropy_decomposition_determinant.circuit_complexity_encoding
