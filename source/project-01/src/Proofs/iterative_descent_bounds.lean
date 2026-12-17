module

public import Proofs.flat_subinterval_bounds

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace iterative_descent_bounds

variable {V : Val} {dual_basis_structure_galois_valuation_descent : Frame} {x c c₂ C C' T h i₀ i₁ v₀ K n : ℕ}

lemma subexponential_growth_iterate (H : inductive_step_propagation x c c₂ C) (E : flatness_bound_condition V dual_basis_structure_galois_valuation_descent x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (cast_to_complex : c ≤ x) (c_lower_bound : 1 ≤ c₂)
    {k w Λ R : ℕ} {p : box_parameter} (hn : n ∣ w) (hn' : 48 * n ≤ w) (r : ℕ) : ∀ i U N τ, i₀ ≤ i → i + (3 * r + p.poly_range_in_domain) ≤ i₁ →
    c₂ ^ r * N ≤ 2 ^ k → 2 * k ≤ τ → C * (τ + r * C + 1) ≤ w → 2 ^ (T / 2 + C) ≤ U →
    C * (c ^ r * (c₂ ^ r * U * N)) ≤ 2 ^ T → T ≤ N → v₀ ≤ c₂ ^ r * U * N * w → c₂ ^ r * U * N * (x ^ r * w) ≤ R →
    r_log_bound (x ^ r * w) ≤ Λ → polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds dual_basis_structure_galois_valuation_descent T h (i + 3 * r) p (c ^ r * U) (c₂ ^ r * N) (τ + r * C) w →
    polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds dual_basis_structure_galois_valuation_descent T h i (⟨3 * r, r * (C * K * R * Λ), r * (C * K * R * Λ), 0, r * (x * R)⟩ + p) (c₂ ^ r * U) N τ
      (x ^ r * w) := by
  have x1 : 1 ≤ x := c1.trans cast_to_complex
  have period_matrix_col0 : 1 ≤ w := le_trans (by have := E.2.2.2.1; omega) hn'
  induction r with
  | zero =>
    intro i U N τ hi hi' _ _ _ _ _ _ _ _ _ B
    exact polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.mono B (by simp [box_parameter.Le]) (flat_subinterval_iterative_descent_bounds E.1 hi (by simpa using hi')) (by simp) (by simp) (by simp) (by simp)
  | succ r ih =>
    intro i U N τ hi hi' hN hτ hw hU hT h_degree_le_n ratio_le_sum_cross hR hΛ B
    have relation_to_sigma_equivariant_maps_and_constructible_functions_2 : w ≤ x ^ r * w := Nat.le_mul_of_pos_left _ (by positivity)
    have pow_mul_le : x ^ r * w ≤ x ^ (r + 1) * w := by gcongr; omega
    have dimension_type : N ≤ c₂ * N := Nat.le_mul_of_pos_left _ c_lower_bound
    have e1 : c₂ ^ r * (c₂ * N) = c₂ ^ (r + 1) * N := by ring
    have e2 : c₂ ^ r * (c * U) * (c₂ * N) = c * (c₂ ^ (r + 1) * U * N) := by ring
    have h_lambda_nonneg_2 := (rank_mono_2 pow_mul_le).trans hΛ
    have B' := ih (i + 3) (c * U) (c₂ * N) (τ + C) (by omega) (by omega) (e1 ▸ hN) (by omega)
      (le_of_eq_of_le (by ring) hw) (hU.trans (Nat.le_mul_of_pos_left _ c1)) (le_of_eq_of_le (by ring) hT)
      (h_degree_le_n.trans dimension_type) (by rw [e2, mul_assoc c]; exact ratio_le_sum_cross.trans (Nat.le_mul_of_pos_left _ c1))
      (by
        calc c₂ ^ r * (c * U) * (c₂ * N) * (x ^ r * w) = c * (c₂ ^ (r + 1) * U * N * (x ^ r * w)) := by ring
          _ ≤ x * (c₂ ^ (r + 1) * U * N * (x ^ r * w)) := by gcongr
          _ = c₂ ^ (r + 1) * U * N * (x ^ (r + 1) * w) := by ring
          _ ≤ R := hR)
      h_lambda_nonneg_2 (by convert B using 1 <;> ring)
    have hR' : c₂ ^ (r + 1) * U * N * (x ^ r * w) ≤ R := le_trans (by gcongr) hR
    have S := H V dual_basis_structure_galois_valuation_descent T h i₀ i₁ v₀ K n E i (c₂ ^ (r + 1) * U) (c₂ ^ r * (c * U)) N k τ (x ^ r * w) _ hi (by omega)
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans hN) hτ
      (le_trans (Nat.mul_le_mul_left C (by omega)) (hw.trans relation_to_sigma_equivariant_maps_and_constructible_functions_2)) (hn.mul_left _) (hn'.trans relation_to_sigma_equivariant_maps_and_constructible_functions_2)
      (hU.trans (Nat.le_mul_of_pos_left _ (by positivity)))
      (le_trans (Nat.mul_le_mul_left C (Nat.le_mul_of_pos_left _ (by positivity))) hT)
      (h_degree_le_n.trans (Nat.le_mul_of_pos_right _ (period_matrix_col0.trans relation_to_sigma_equivariant_maps_and_constructible_functions_2))) (ratio_le_sum_cross.trans (by gcongr)) (le_of_eq (by ring)) B'
    have a1 : C * K * (c₂ ^ (r + 1) * U * N * (x ^ r * w)) * r_log_bound (x ^ r * w) ≤ C * K * R * Λ := by gcongr
    have a2 : x * (c₂ ^ (r + 1) * U * N * (x ^ r * w)) ≤ x * R := by gcongr
    refine polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.mono S ?_ (flat_subinterval_iterative_descent_bounds E.1 hi (by simpa using hi')) le_rfl le_rfl le_rfl (le_of_eq (by ring))
    simp only [box_parameter.Le, add_2_x, cm_add, s_add, alpha_add, capital_S_add, make_step_parameter, add_one_mul]
    omega

def shifted_cl_index (C : ℕ) : ℕ := 5 * C + 60

lemma w_divisibility_existence {k r : ℕ} (n0 : 0 < n) (hn : n ≤ k) (hr : r * C + 1 ≤ k) :
    ∃ w, n ∣ w ∧ 48 * n ≤ w ∧ C * (4 * k + r * C + 1) ≤ w ∧ k ≤ w ∧ 4 * k + r * C + w + 2 * (2 * k) + 3 ≤ shifted_cl_index C * k := by
  have h1 := Nat.lt_mul_div_succ ((5 * C + 48) * k) n0
  have h2 := Nat.mul_div_le ((5 * C + 48) * k) n
  have h3 : C * (4 * k + r * C + 1) ≤ C * (5 * k) := Nat.mul_le_mul_left _ (by omega)
  refine ⟨n * ((5 * C + 48) * k / n + 1), dvd_mul_right _ _, ?_, ?_, ?_, ?_⟩
  · nlinarith [(C * k).zero_le]
  · nlinarith [(C * k).zero_le]
  · nlinarith [(C * k).zero_le]
  · rw [shifted_cl_index]; nlinarith [(C * k).zero_le]

lemma descent_step_with_explicit_bounds (H : inductive_step_propagation x c c₂ C) (E : flatness_bound_condition V dual_basis_structure_galois_valuation_descent x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (cast_to_complex : c ≤ x) (xC : x ≤ C)
    (c_lower_bound : 1 ≤ c₂) {i U N k r w Λ R : ℕ} {p : box_parameter} (hn : n ∣ w) (hn' : 48 * n ≤ w)
    (hw : C * (4 * k + r * C + 1) ≤ w) (hw' : 4 * k + r * C + w + 2 * (2 * k) + 3 ≤ shifted_cl_index C * k) (hi : i₀ ≤ i)
    (hi' : i + (3 * r + p.poly_range_in_domain) ≤ i₁) (hN : c₂ ^ r * N ≤ 2 ^ (2 * k)) (hU : 2 ^ (T / 2 + C) ≤ U) (h_degree_le_n : T ≤ N)
    (ratio_le_sum_cross : v₀ ≤ c₂ ^ r * U * N * w) (hR : c₂ ^ r * U * N * (x ^ r * w) ≤ R)
    (hR' : c ^ r * U * 2 ^ (2 * k) * (shifted_cl_index C * k) ≤ R) (hT : C * R ≤ 2 ^ T) (hΛ : r_log_bound (x ^ r * w) ≤ Λ)
    (B : box_bound_combined dual_basis_structure_galois_valuation_descent T h (i + 3 * r) p (c ^ r * U) (2 ^ (2 * k)) (shifted_cl_index C * k)) :
    polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds dual_basis_structure_galois_valuation_descent T h i (p + make_tuple K (3 * r) ((r * C + 2) * Λ * R)) (c₂ ^ r * U) N (4 * k) (x ^ r * w) := by
  have period_matrix_col0 : 1 ≤ w := le_trans (by have := E.2.2.2.1; omega) hn'
  have K1 : 1 ≤ K := E.2.2.2.2.2.1
  have h_lambda_2 : 1 ≤ Λ := (gl_lift_to_subring_positive _).trans hΛ
  have symmetry_condition := box_bound_combined.power_basis_from_adjoin B le_rfl hw'
  have etale_lifting := polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.mono symmetry_condition (q := p + ⟨0, R, R + R, 0, 0⟩)
    (by simp only [box_parameter.Le, add_2_x, cm_add, s_add, alpha_add, capital_S_add]; omega)
    (flat_subinterval_iterative_descent_bounds E.1 (by omega) (by simp only [add_2_x]; omega)) le_rfl hN le_rfl le_rfl
  have a0 : c ^ r * (c₂ ^ r * U * N) ≤ R :=
    calc c ^ r * (c₂ ^ r * U * N) = c₂ ^ r * U * N * (c ^ r * 1) := by ring
      _ ≤ c₂ ^ r * U * N * (x ^ r * w) := by gcongr
      _ ≤ R := hR
  have uniform_bounded_choice := subexponential_growth_iterate H E c1 cast_to_complex c_lower_bound hn hn' r i U N (4 * k) hi (by simp only [add_2_x]; omega) hN (by omega) hw hU
    ((Nat.mul_le_mul_left C a0).trans hT) h_degree_le_n ratio_le_sum_cross hR hΛ etale_lifting
  have a1 : R ≤ Λ * R := Nat.le_mul_of_pos_left _ h_lambda_2
  have a2 : Λ * R ≤ K * (Λ * R) := Nat.le_mul_of_pos_left _ K1
  have a3 : r * (x * R) ≤ r * (C * (Λ * R)) := by gcongr
  have e1 : K * ((r * C + 2) * Λ * R) = r * (C * K * R * Λ) + 2 * (K * (Λ * R)) := by ring
  have e2 : (r * C + 2) * Λ * R = r * (C * (Λ * R)) + 2 * (Λ * R) := by ring
  refine polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.mono uniform_bounded_choice ?_ (flat_subinterval_iterative_descent_bounds E.1 hi (by simp only [add_2_x, make_tuple]; omega)) le_rfl le_rfl le_rfl le_rfl
  simp only [box_parameter.Le, add_2_x, cm_add, s_add, alpha_add, capital_S_add, make_tuple]
  omega

lemma descent_with_log_parameter (H : section_data x C C') (E : flatness_bound_condition V dual_basis_structure_galois_valuation_descent x C T h i₀ i₁ v₀ K n) {i W N τ w l Λ R : ℕ} (hi : i₀ ≤ i)
    (hi' : i + 3 * l ≤ i₁) (hl : Nat.log 2 T + 3 ≤ l) (theta_nonvanishing_bound : 0 < N) (hN : N ≤ 2 ^ (3 * T)) (hτ : τ ≤ 3 * T)
    (x1 : 1 ≤ x) (hn : n ∣ w) (hw : C' * (7 * T) ^ 5 ≤ w) (hW : 2 ^ (T / 2 + C') ≤ W)
    (ratio_le_sum_cross : C' * v₀ ≤ W * N * (x ^ l * w)) (hR : W * N * (x ^ l * w) ≤ R) (hT : C' * (2 * R) ≤ 2 ^ T)
    (hΛ : r_log_bound (x ^ l * w) ≤ Λ) : polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds dual_basis_structure_galois_valuation_descent T h i (make_tuple K (3 * l) (2 * C' * l * Λ * R)) W N τ (x ^ l * w) := by
  obtain ⟨k, nat_index_eq, pair_two_eq_add, pair_three_eq_mul⟩ : ∃ k, N ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * N ∧ k ≤ 3 * T := by
    refine ⟨Nat.clog 2 N, Nat.le_pow_clog one_lt_two N, ?_, (Nat.clog_le_iff_le_pow one_lt_two).2 hN⟩
    rcases Nat.eq_or_lt_of_le (show 1 ≤ N from theta_nonvanishing_bound) with rfl | height_bound_implications
    · simp
    · have := Nat.pow_pred_clog_lt_self one_lt_two height_bound_implications
      have e : Nat.clog 2 N = (Nat.clog 2 N).pred + 1 := (Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two height_bound_implications)).symm
      rw [e, pow_succ]; omega
  have spec_condition_a : T ≠ 0 := by have := E.2.2.1; omega
  have Ll : Nat.log 2 k + 1 ≤ l := by
    have h1 : Nat.log 2 k ≤ Nat.log 2 (T * 2 * 2) := Nat.log_mono_right (by omega)
    rw [Nat.log_mul_base one_lt_two (by omega), Nat.log_mul_base one_lt_two spec_condition_a] at h1
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le Ll
  have exists_derivative_operator : x ^ (Nat.log 2 k + 1) * (x ^ d * w) = x ^ l * w := by rw [hd]; ring
  have B := H V dual_basis_structure_galois_valuation_descent T h i₀ i₁ v₀ K n E i W N k τ (x ^ d * w) _ (W * 2 ^ k * (x ^ l * w)) hi (by omega) rfl nat_index_eq
    (le_trans (by gcongr; omega) (hw.trans (Nat.le_mul_of_pos_left _ (by positivity)))) (hn.mul_left _) (by rw [exists_derivative_operator])
    (by rw [exists_derivative_operator]; gcongr) (ratio_le_sum_cross.trans (by gcongr))
  have a0 : W * 2 ^ k * (x ^ l * w) ≤ 2 * R :=
    calc W * 2 ^ k * (x ^ l * w) ≤ W * (2 * N) * (x ^ l * w) := by gcongr
      _ = 2 * (W * N * (x ^ l * w)) := by ring
      _ ≤ 2 * R := by gcongr
  have B' := B ((Nat.mul_le_mul_left _ a0).trans hT)
  rw [exists_derivative_operator] at B'
  have h_lambda_2 : 1 ≤ Λ := (gl_lift_to_subring_positive _).trans hΛ
  have a1 : C' * K * (Nat.log 2 k + 1) * (W * 2 ^ k * (x ^ l * w)) * r_log_bound (x ^ l * w) ≤ K * (2 * C' * l * Λ * R) :=
    calc _ ≤ C' * K * l * (2 * R) * Λ := by gcongr
      _ = _ := by ring
  have a2 : C' * (Nat.log 2 k + 1) * (W * 2 ^ k * (x ^ l * w)) ≤ 2 * C' * l * Λ * R :=
    calc _ ≤ C' * l * (2 * R) := by gcongr
      _ = 2 * C' * l * 1 * R := by ring
      _ ≤ _ := by gcongr
  exact polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.mono B' ⟨Nat.mul_le_mul_left 3 Ll, a1, a1, le_rfl, a2⟩ (flat_subinterval_iterative_descent_bounds E.1 hi hi') le_rfl le_rfl le_rfl le_rfl

end iterative_descent_bounds
end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
