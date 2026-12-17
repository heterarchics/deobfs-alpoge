module

public import Proofs.iterative_descent_bounds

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

variable {V : Val} {dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame} {T h i₀ i₁ K : ℕ}

lemma inductive_step_iterated {b μ e A E D k₀ W₀ v₁ : ℕ} (H : iterate_bound_arithmetic V dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i₀ i₁ K b μ e A E D k₀ W₀ v₁)
    (hF : dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Flat i₀ i₁ h) (K1 : 1 ≤ K) (mu_is_nonzero : 0 < μ) (exponential_bound_k_bounded_field_degree_framework : e ≤ E) (A2 : 2 ≤ A)
    (hD : 4000 * (b + 1) ≤ D) (j : ℕ) : ∀ i W k, i₀ ≤ i →
    i + j * E ≤ i₁ → k < μ ^ j → k ≤ T → W₀ ≤ W → v₁ ≤ lub_value W k → A ^ j * D * lub_value W k ≤ 2 ^ T →
    box_combined_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i ⟨j * E, K * (A ^ j * D * lub_value W k), K * (A ^ j * D * lub_value W k) * (k₀ + 1) ^ 2, 0,
      A ^ j * D * lub_value W k⟩ W (2 ^ (2 * k)) (b * k) := by
  induction j <;> intro i W k hi hj hk hT hW boolean_component_weight hY <;> rcases le_or_gt k k₀ with transition_matrix_existence | transition_matrix_existence
  any_goals
    guard_hyp transition_matrix_existence : k ≤ k₀
    refine box_combined_bound.mono (box_combined_bound.pair_bounded (W := W) (N := 2 ^ (2 * k)) (b := b * k) (k := 2 * k) le_rfl)
      ⟨Nat.zero_le _, Nat.zero_le _, ?_, le_rfl, Nat.zero_le _⟩ (flat_subinterval_iterative_descent_bounds hF hi hj)
      le_rfl le_rfl le_rfl
    dsimp only
    calc _ ≤ W * (1000 * 2 ^ (2 * k) * ((b + 1) * (k + 1)) * (2 * (k₀ + 1)) ^ 2) := by
          gcongr <;> [nlinarith; omega]
      _ = 1 * (1 * (4000 * (b + 1)) * lub_value W k) * (k₀ + 1) ^ 2 := by unfold lub_value; ring
      _ ≤ _ := by gcongr <;> first | assumption | exact Nat.one_le_pow _ _ (by omega)
  · simp at hk; omega
  rename_i j ih
  rw [add_one_mul] at hj
  obtain ⟨Y, hY'⟩ : ∃ Y, Y = A ^ (j + 1) * D * lub_value W k := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = D * lub_value W k := ⟨_, rfl⟩
  have h_section_relation : 2 * z ≤ Y := by
    rw [hz, hY', pow_succ, mul_assoc]
    exact Nat.mul_le_mul_right _ (le_mul_of_one_le_of_le (Nat.one_le_pow _ _ (by omega)) A2)
  obtain ⟨W', hW', hv', hA', hs⟩ := H i W k hi transition_matrix_existence hT hW boolean_component_weight (by omega)
  obtain ⟨y, hy⟩ : ∃ y, y = A ^ j * D * lub_value W' (k / μ) := ⟨_, rfl⟩
  have h_two_y_is_unit : 2 * y ≤ Y := by
    rw [hy, hY', pow_succ]; linarith [Nat.mul_le_mul_left (A ^ j * D) hA']
  have B := ih (i + e) W' (k / μ) (by omega) (by omega)
    ((Nat.div_lt_iff_lt_mul mu_is_nonzero).2 (by rwa [← pow_succ])) ((Nat.div_le_self _ _).trans hT)
    (hW.trans hW') (boolean_component_weight.trans hv') (by omega)
  rw [← hy] at B
  have hyz : y + z ≤ Y := by omega
  rw [← hY']
  refine box_combined_bound.mono (hs _ (by show i + (j * E + E) ≤ i₁; omega) B) ⟨?_, ?_, ?_, le_rfl, ?_⟩
    (flat_subinterval_iterative_descent_bounds hF hi (by rw [add_one_mul]; omega)) le_rfl le_rfl le_rfl <;>
    simp only [add_2_x, cm_add, s_add, capital_S_add, make_tuple, add_one_mul, ← hz] <;>
    linarith [Nat.mul_le_mul_left K hyz,
      Nat.mul_le_mul_right ((k₀ + 1) ^ 2) (Nat.mul_le_mul_left K hyz),
      Nat.le_mul_of_pos_right (K * z) (by positivity : 0 < (k₀ + 1) ^ 2)]

lemma exists_r_mu_with_size_bounds {e x c : ℕ} (a d : ℕ) (a0 : 0 < a) (d0 : 0 < d) (c0_prime_bound : 2 ≤ x) (h : c ^ e ≤ x) :
    ∃ r μ, 0 < r ∧ 2 ≤ μ ∧ d * μ ≤ x ^ r ∧ (a * c ^ r) ^ e ≤ μ ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = a ^ e * d := ⟨_, rfl⟩
  have half_rank : d ≤ m := hm ▸ Nat.le_mul_of_pos_left d (pow_pos a0 e)
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = x ^ (2 * m) / d := ⟨_, rfl⟩
  have double_poly_map : 2 * m ≤ μ := by
    rw [hμ, Nat.le_div_iff_mul_le d0]
    have h2 : 2 * m ≤ 2 ^ m := by
      have := Nat.lt_pow_self (n := m - 1) (by norm_num : 1 < 2)
      have e2 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
      omega
    calc 2 * m * d ≤ 2 * m * (2 * m) := by gcongr; omega
      _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul h2 h2
      _ = 2 ^ (2 * m) := by ring
      _ ≤ x ^ (2 * m) := Nat.pow_le_pow_left c0_prime_bound _
  refine ⟨2 * m, μ, by omega, by omega, hμ ▸ Nat.mul_div_le _ _, ?_⟩
  calc (a * c ^ (2 * m)) ^ e = a ^ e * (c ^ e) ^ (2 * m) := by
        rw [mul_pow, pow_right_comm]
    _ ≤ a ^ e * x ^ (2 * m) := by gcongr
    _ ≤ a ^ e * (d * (μ + 1)) := by gcongr; rw [hμ]; exact (Nat.lt_mul_div_succ _ d0).le
    _ ≤ a ^ e * (d * (2 * μ)) := by gcongr; omega
    _ = 2 * m * μ := by rw [hm]; ring
    _ ≤ μ ^ 2 := by rw [sq]; gcongr

lemma log_power_bound_iterative_descent_bounds {e A μ k z : ℕ} (e1 : 1 ≤ e) (hA : A ^ e ≤ μ ^ 2) (hk : k ^ 2 ≤ z ^ e) (derivation_pair_in_closure : 1 ≤ z)
    (hz : A ≤ z) : A ^ (Nat.log μ k + 1) ≤ z ^ 2 := by
  have hL : A ^ Nat.log μ k ≤ z := by
    rcases Nat.eq_zero_or_pos k with rfl | drop_first_var_aeval
    · simpa using derivation_pair_in_closure
    rw [← Nat.pow_le_pow_iff_left (by omega : e ≠ 0)]
    calc (A ^ Nat.log μ k) ^ e = (A ^ e) ^ Nat.log μ k := pow_right_comm _ _ _
      _ ≤ (μ ^ 2) ^ Nat.log μ k := Nat.pow_le_pow_left hA _
      _ = (μ ^ Nat.log μ k) ^ 2 := pow_right_comm _ _ _
      _ ≤ k ^ 2 := Nat.pow_le_pow_left (Nat.pow_log_le_self μ (by omega)) _
      _ ≤ z ^ e := hk
  rw [pow_succ, sq]; exact Nat.mul_le_mul hL hz

lemma a_le_two_pow_a_times_l {l : ℕ} (l1 : 1 ≤ l) (a : ℕ) : a ≤ 2 ^ (a * l) :=
  (Nat.lt_pow_self (by norm_num : 1 < 2)).le.trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right a l1))

lemma polynomial_exponential_upper_bound {x a n T l : ℕ} (choice_H_pi_plus_terms_le_2T : 3 ≤ l) (hT : T ≤ 2 ^ l) (hn : n ≤ T) :
    x ^ (l + 1) * (n * (a * (7 * T) ^ 5)) ≤ 2 ^ ((2 * x + a + 11) * l) := by
  have hx : x ^ (l + 1) ≤ (2 ^ x) ^ (2 * l) :=
    (Nat.pow_le_pow_left (Nat.lt_pow_self (by norm_num : 1 < 2)).le _).trans
      (Nat.pow_le_pow_right (by positivity) (by omega))
  have h7 : 7 ≤ 2 ^ l :=
    (by norm_num : 7 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by norm_num) choice_H_pi_plus_terms_le_2T)
  calc x ^ (l + 1) * (n * (a * (7 * T) ^ 5))
      ≤ (2 ^ x) ^ (2 * l) * (2 ^ l * (2 ^ (a * l) * (2 ^ l * 2 ^ l) ^ 5)) := by
        gcongr
        · omega
        · exact a_le_two_pow_a_times_l (by omega) a
    _ = 2 ^ ((2 * x + a + 11) * l) := by ring

lemma log_bound_by_cubic {y g l : ℕ} (l1 : 1 ≤ l) (h : y ≤ 2 ^ (g * l)) : is_pow_of_succ y ≤ (g + 1) ^ 3 * l ^ 3 := by
  have h1 : Nat.log 2 y ≤ g * l := (Nat.log_mono_right h).trans (Nat.log_pow (by norm_num) _).le
  unfold is_pow_of_succ
  calc (Nat.log 2 y + 1) ^ 3 ≤ ((g + 1) * l) ^ 3 :=
        Nat.pow_le_pow_left (by rw [add_one_mul]; omega) 3
    _ = (g + 1) ^ 3 * l ^ 3 := mul_pow _ _ _

end iterative_descent_bounds
end
end entropy_decomposition_determinant.circuit_complexity_encoding
