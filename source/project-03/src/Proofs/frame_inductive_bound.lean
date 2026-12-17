module

public import Proofs.frame_proposal_bounds
public import Proofs.complexity_bound_encoding
import Proofs.iterative_descent_bounds_3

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

def prime_ideal_approximation (e x C C' : ℕ) : Prop := ∀ (V : Val) (dual_pair_separation : Frame) (T h i₀ i₁ v₀ K n : ℕ), flatness_bound_condition V dual_pair_separation x C T h i₀ i₁ v₀ K n →
  ∀ (i W k k₀ z lam v : ℕ), i₀ ≤ i → i + lam ≤ i₁ → k ≤ T → k ^ 2 ≤ z ^ e → C' ≤ z → (Nat.log 2 T + 2) ^ C' ≤ lam →
    C' * (n + (Nat.log 2 T + 2) ^ 2) ≤ k₀ → W * 2 ^ (2 * k) * (k + 1) ≤ v → 2 ^ (T / 2 + 2 * k + k₀) * T ^ C' ≤ v →
    C' * v₀ ≤ v → z ^ 2 * lam * v ≤ 2 ^ T →
    box_bound_combined dual_pair_separation T h i ⟨lam, z ^ 2 * lam * K * v, z ^ 2 * lam * K * v * (k₀ + 1) ^ 2, 0, z ^ 2 * lam * v⟩ W (2 ^ (2 * k)) k

open iterative_descent_bounds in
theorem exists_frame_bound {e x c c₂ C C' : ℕ} (h0 : 1 ≤ e) (h1 : 2 ≤ c) (h2 : c ^ e ≤ x) (h3 : c₂ ^ 2 ≤ 2 ^ C) (h4 : x ≤ C)
    (h5 : 2 ≤ c₂) (H : inductive_step_propagation x c c₂ C) (H' : section_data x C C') : ∃ C'', prime_ideal_approximation e x C C'' := by
  have embed_real_to_complex_complex_exponential_fundamentals : c ≤ x := (Nat.le_self_pow (by omega) c).trans h2
  have h_coeff_ge : 60 ≤ shifted_cl_index C := Nat.le_add_left _ _
  obtain ⟨r, μ, poly_f, μ2, hX, hA⟩ := exists_r_mu_bound (32 * (2 * shifted_cl_index C + 1)) (4 * shifted_cl_index C + 2) (by omega) (by omega)
    (h1.trans embed_real_to_complex_complex_exponential_fundamentals) h2
  obtain ⟨A, eA⟩ : ∃ A, A = 32 * (2 * shifted_cl_index C + 1) * c ^ r := ⟨_, rfl⟩
  obtain ⟨h_decay_bound_2, eβ⟩ : ∃ g, g = 2 * x + (C' + 1) + 11 := ⟨_, rfl⟩
  obtain ⟨γ, eγ⟩ : ∃ γ, γ = r * C + 1 + (nu_bound_definition C μ * 4 * c₂ ^ r + h_decay_bound_2) := ⟨_, rfl⟩
  obtain ⟨D₁, h_d1_eq⟩ : ∃ D₁, D₁ = 8 * nu_bound_definition C μ * x ^ r * shifted_cl_index C := ⟨_, rfl⟩
  obtain ⟨δ, h_delta_eq⟩ : ∃ δ, δ = (r * C + 2 + 4 * C' + 3 * 10 ^ 8) * (h_decay_bound_2 + (x ^ r * shifted_cl_index C + 1) + 1) ^ 3 * D₁ := ⟨_, rfl⟩
  obtain ⟨C'', q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product, field_extension_rational_function_closure, pointwise_has_witness⟩ : ∃ C'', γ * μ ≤ C'' ∧ A ≤ C'' ∧ δ + 4 ≤ C'' ∧ 3 * r + 6 + 2 ≤ C'' ∧
      2 * (C' + 1) ≤ C'' ∧ C ≤ C'' := ⟨γ * μ + A + (δ + 4) + (3 * r + 8) + 2 * (C' + 1) + C, by omega⟩
  refine ⟨C'', fun V dual_pair_separation T h i₀ i₁ v₀ K n E i W k k₀ z lam v hi hi' hk hz h_shifted_threshold is_homogeneous_3 hk₀ hv1 global_presentation_existence_conjecture_trivial h_projection h_four_le_v => ?_⟩
  have equivariant_pair_congruence : 10 ^ 8 ≤ T := E.2.2.1
  have n0 : 0 < n := E.2.2.2.1
  have A2 : 2 ≤ A := eA ▸ le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨l, el⟩ : ∃ l, l = Nat.log 2 T + 2 := ⟨_, rfl⟩
  rw [← el] at is_homogeneous_3 hk₀
  have H1_pi_plus_terms_le_exp_T : 3 ≤ l := by have := Nat.log_pos one_lt_two (show 2 ≤ T by omega); omega
  have hT : T ≤ 2 ^ l := (Nat.lt_pow_succ_log_self one_lt_two T).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have height_of_nat_inv_le_two : ∀ a, a ≤ C'' → l ^ a ≤ lam := fun a ha => (Nat.pow_le_pow_right (by omega) ha).trans is_homogeneous_3
  have hβ := polynomial_exponential_bound_iterative_descent_bounds (x := x) (a := C' + 1) H1_pi_plus_terms_le_exp_T hT E.2.2.2.2.1
  rw [← eβ] at hβ
  have period_matrix_col0 : (C' + 1) * (7 * T) ^ 5 ≤ n * ((C' + 1) * (7 * T) ^ 5) := Nat.le_mul_of_pos_left _ n0
  have between_points_inequality : T ≤ (C' + 1) * (7 * T) ^ 5 :=
    (le_trans (by omega) (Nat.le_self_pow (by omega) (7 * T))).trans (Nat.le_mul_of_pos_left _ C'.succ_pos)
  have weight_vector_root_height_bounds_3_3 : n ∣ n * ((C' + 1) * (7 * T) ^ 5) := dvd_mul_right _ _
  generalize n * ((C' + 1) * (7 * T) ^ 5) = w₀ at *
  have hΛ : log_cubed_bound (x ^ (l + 1) * w₀ * (x ^ r * (shifted_cl_index C * T))) ≤ (h_decay_bound_2 + (x ^ r * shifted_cl_index C + 1) + 1) ^ 3 * l ^ 3 := by
    refine valuation_linear_upper_bound (by omega) ?_
    rw [add_mul, add_one_mul, pow_add 2, pow_add 2, ← mul_assoc (x ^ r)]
    gcongr
    exact nat_le_two_pow_mul (by omega) _
  have h_kappa_witness : n + l ^ 2 ≤ γ * (n + l ^ 2) := Nat.le_mul_of_pos_left _ (by omega)
  have witness_b : γ * l ≤ γ * (n + l ^ 2) := Nat.mul_le_mul_left _ (le_add_left (Nat.le_self_pow two_ne_zero l))
  have h_gamma_le_mul : γ ≤ γ * l := Nat.le_mul_of_pos_right _ (by omega)
  have nu_bound_le : nu_bound_definition C μ * (4 * (x ^ (l + 1) * w₀) * c₂ ^ r) ≤ 2 ^ (γ * (n + l ^ 2)) :=
    calc _ = nu_bound_definition C μ * 4 * c₂ ^ r * (x ^ (l + 1) * w₀) := by ring
      _ ≤ 2 ^ (nu_bound_definition C μ * 4 * c₂ ^ r * l) * 2 ^ (h_decay_bound_2 * l) := Nat.mul_le_mul (nat_le_two_pow_mul (by omega) _) hβ
      _ ≤ 2 ^ (γ * l) := by rw [← pow_add, ← add_mul]; gcongr; omega
      _ ≤ _ := Nat.pow_le_pow_right two_pos witness_b
  have c_le_k0 : C'' ≤ k₀ := (Nat.le_mul_of_pos_right _ (by omega)).trans hk₀
  have Lv := step_three H H' E (by omega) embed_real_to_complex_complex_exponential_fundamentals h4 (by omega) (l := l + 1) (κ := γ * (n + l ^ 2)) (k₀ := k₀)
    (W₀ := 2 ^ (T / 2 + k₀)) poly_f (by omega) hX (by omega) weight_vector_root_height_bounds_3_3 (le_trans (by gcongr; omega) period_matrix_col0) (between_points_inequality.trans period_matrix_col0) le_rfl
    (le_trans (by rw [mul_right_comm]; gcongr) hk₀) (by omega) (by omega) nu_bound_le
    (Nat.pow_le_pow_right two_pos (by omega)) (Nat.pow_le_pow_right two_pos (by omega)) le_rfl
  rw [← eA, ← h_d1_eq] at Lv
  have h_lambda_2 := gl_lift_to_subring_positive (x ^ (l + 1) * w₀ * (x ^ r * (shifted_cl_index C * T)))
  generalize log_cubed_bound (x ^ (l + 1) * w₀ * (x ^ r * (shifted_cl_index C * T))) = Λ at *
  obtain ⟨D, scaled_product_param⟩ : ∃ D, D = (r * C + 2 + 2 * C' * (l + 1) + 3 * 10 ^ 8) * Λ * D₁ := ⟨_, rfl⟩
  rw [← scaled_product_param] at Lv
  have D1 : 4000 * (shifted_cl_index C + 1) ≤ D :=
    calc 4000 * (shifted_cl_index C + 1) ≤ (0 + 3 * 10 ^ 8) * 1 * (8 * 1 * 1 * shifted_cl_index C) := by omega
      _ ≤ D := by
          rw [scaled_product_param, h_d1_eq]
          gcongr
          exacts [Nat.zero_le _, Nat.succ_pos _, Nat.one_le_pow _ _ (by omega)]
  have D2 : D ≤ lam :=
    calc D ≤ (r * C + 2 + 4 * C' + 3 * 10 ^ 8) * l * ((h_decay_bound_2 + (x ^ r * shifted_cl_index C + 1) + 1) ^ 3 * l ^ 3) * D₁ := by
          rw [scaled_product_param]
          gcongr
          have a1 : r * C + 2 + 3 * 10 ^ 8 ≤ (r * C + 2 + 3 * 10 ^ 8) * l := Nat.le_mul_of_pos_right _ (by omega)
          have a2 : C' * (l + 1) ≤ C' * (2 * l) := Nat.mul_le_mul_left _ (by omega)
          linarith
      _ = δ * l ^ 4 := by rw [h_delta_eq]; ring
      _ ≤ l ^ δ * l ^ 4 := Nat.mul_le_mul_right _ (tower_bound_iterated (by omega) δ)
      _ ≤ lam := by rw [← pow_add]; exact height_of_nat_inv_le_two _ ev_negation_identity
  have hj : (Nat.log μ k + 1) * (3 * r + 3 * (l + 1)) ≤ lam :=
    calc _ ≤ l * ((3 * r + 6) * l) := by
          have a1 := (Nat.log_anti_left (n := k) one_lt_two μ2).trans (Nat.log_mono_right hk)
          have a2 : r ≤ r * l := Nat.le_mul_of_pos_right _ (by omega)
          exact Nat.mul_le_mul (by omega) (by linarith)
      _ = (3 * r + 6) * l ^ 2 := by ring
      _ ≤ l ^ (3 * r + 6) * l ^ 2 := Nat.mul_le_mul_right _ (tower_bound_iterated (by omega) _)
      _ ≤ lam := by rw [← pow_add]; exact height_of_nat_inv_le_two _ four_arg_typed_product
  have hg := log_mu_power_bound (μ := μ) h0 (eA ▸ hA) hz (by omega) (pm_identity.trans h_shifted_threshold)
  have P0 : 0 < 2 ^ (2 * k) * (k + 1) := by positivity
  have tree_eval_degree_bound : W ≤ v / (2 ^ (2 * k) * (k + 1)) := (Nat.le_div_iff_mul_le P0).2 (mul_assoc W _ _ ▸ hv1)
  have matrix_determinant_diophantine_approximation : 2 ^ (T / 2 + k₀) ≤ v / (2 ^ (2 * k) * (k + 1)) := by
    refine (Nat.le_div_iff_mul_le P0).2 (le_trans ?_ global_presentation_existence_conjecture_trivial)
    rw [← mul_assoc, ← pow_add, add_right_comm]
    refine Nat.mul_le_mul_left _ (le_trans ?_ (Nat.pow_le_pow_right (by omega) (show 2 ≤ C'' by omega)))
    have := Nat.mul_le_mul_right T (show 2 ≤ T by omega)
    rw [sq]; omega
  have descent_approximation_framework := Nat.div_mul_le_self v (2 ^ (2 * k) * (k + 1))
  have smoothness_elimination_density := Nat.lt_mul_div_succ v P0
  generalize v / (2 ^ (2 * k) * (k + 1)) = W' at *
  have lie_algebra_analytic : 2 ^ (2 * k) * (k + 1) ≤ W' * (2 ^ (2 * k) * (k + 1)) :=
    Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by positivity) matrix_determinant_diophantine_approximation)
  rw [mul_add_one, mul_comm _ W'] at smoothness_elimination_density
  rw [← mul_assoc W'] at descent_approximation_framework smoothness_elimination_density lie_algebra_analytic
  change atom_2 W' k ≤ v at descent_approximation_framework
  have polynomial_growth_bound : v ≤ 2 * atom_2 W' k := by rw [atom_2]; omega
  have y : A ^ (Nat.log μ k + 1) * D * atom_2 W' k ≤ z ^ 2 * lam * v := by gcongr
  have adjoined_root : K * (A ^ (Nat.log μ k + 1) * D * atom_2 W' k) ≤ z ^ 2 * lam * K * v :=
    (Nat.mul_le_mul_left K y).trans (le_of_eq (by ring))
  have B := inf_step_bound Lv E.1 E.2.2.2.2.2.1 (by omega) (by omega) A2 D1 (Nat.log μ k + 1) i W' k hi (by omega)
    (Nat.lt_pow_succ_log_self μ2 k) hk matrix_determinant_diophantine_approximation (by have := Nat.mul_le_mul_right v₀ field_extension_rational_function_closure; linarith) (y.trans h_four_le_v)
  exact box_bound_combined.mono B ⟨hj, adjoined_root, Nat.mul_le_mul_right _ adjoined_root, le_rfl, y⟩ (flat_subinterval_iterative_descent_bounds E.1 hi hi') tree_eval_degree_bound le_rfl
    (Nat.le_mul_of_pos_left _ (by omega))

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
