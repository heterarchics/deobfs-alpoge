module
public import Proofs.decay_rate_existence
public import Proofs.bounded_coefficient_cond

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem expansion_additive_combinatorics_sieve_3 (γ : ℝ → ℝ) {e : ℝ} (he : 0 ≤ e) :
    fold_list γ e 1 = zero_or_gamma_selector fun μ => (max (max (γ μ) 0 / 2 - e) 0 / 2).toNNReal := by
  have hz : max (-e) 0 = 0 := max_eq_right (neg_nonpos.mpr he)
  funext i μ
  rcases i with _ | i
  · simp [fold_list, zero_or_gamma_selector, iterate_step_gap_bounds.fold_list, iterate_step_gap_bounds.scaled_length, iterate_step_gap_bounds.scaled_error_bound_gamma, iterate_step_gap_bounds.error_bound_no_gamma, iterate_step_gap_bounds.fin_pred, hz]
  · simp [fold_list, zero_or_gamma_selector, iterate_step_gap_bounds.fold_list, iterate_step_gap_bounds.scaled_length, iterate_step_gap_bounds.scaled_error_bound_gamma, iterate_step_gap_bounds.error_bound_no_gamma, iterate_step_gap_bounds.fin_pred, hz]

theorem upper_bound_additive_combinatorics_sieve_4 {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (is_homogeneous_2 : 0 < lam) (μ : ℝ) :
    decay_rate_function k lam μ ≤ 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have e1 : μ * k / lam = μ / lam * k := by ring
  have e2 : 2 * μ / lam = 2 * (μ / lam) := by ring
  unfold decay_rate_function
  rw [e1, e2]
  rcases le_or_gt 0 μ with hμ | hμ
  · have := min_le_left 1 (μ / lam * k)
    have : 0 ≤ μ / lam := div_nonneg hμ is_homogeneous_2.le
    linarith
  · have := min_le_right 1 (μ / lam * k)
    have ht : μ / lam < 0 := div_neg_of_neg_of_pos hμ is_homogeneous_2
    nlinarith

theorem lower_bound_additive_combinatorics_sieve {k : ℕ} (hk : (16 : ℝ) ≤ k) {l μ : ℝ} (hl : 0 < l)
    (hμ : μ ∈ Set.Icc (l / 2) (2 * l)) : 1 / 2 ≤ decay_rate_function k (8 * l) μ := by
  obtain ⟨h1, h2⟩ := hμ
  have exists_orthogonal_nilpotent_element : min 1 (μ * k / (8 * l)) = 1 := by
    apply min_eq_left
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hk (by linarith : (0 : ℝ) ≤ μ)]
  unfold decay_rate_function
  rw [exists_orthogonal_nilpotent_element]
  have : 2 * μ / (8 * l) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

theorem bounded_log_product_bound {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {g : ℝ → ℝ≥0} (hg : Measurable g) {M : ℝ}
    (hM : 0 ≤ M) (h_vec_mul_zero_2 : ∀ μ, (g μ : ℝ) ≤ M) (bounded_lie_approx : M ≤ S) (hn : 1 ≤ n) (hS : 1 ≤ S)
    (hP : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    bounded_coefficient_condition_additive_combinatorics_sieve ω S n (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector g) := by
  unfold bounded_coefficient_condition_additive_combinatorics_sieve decreasing_truncated_sequence_prop
  refine ⟨fun P _ => ⟨fun _ => ⟨fun m => ?_, ⟨⟨M, hM⟩, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    fun _ m μ => ?_⟩, by simpa using hS, hP⟩
  · simp only [zero_or_gamma_selector]
    split_ifs
    · exact hg
    · exact measurable_const
  · simp only [zero_or_gamma_selector]
    split_ifs
    · exact NNReal.coe_le_coe.mp (h_vec_mul_zero_2 μ)
    · exact zero_le
  · simp [zero_or_gamma_selector]
  · have : m ≠ 0 := by omega
    simp [zero_or_gamma_selector, this]
  · simp only [zero_or_gamma_selector]
    split_ifs
    · exact (h_vec_mul_zero_2 μ).trans bounded_lie_approx
    · simp only [Pi.zero_apply, NNReal.coe_zero]
      linarith

theorem truncated_properties {k : ℕ} (hk : (16 : ℝ) ≤ k) {l : ℝ} (hl : 0 < l) :
    Measurable (fun μ => (max (max (decay_rate_function k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal) ∧
    (∀ μ, ((max (max (decay_rate_function k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal : ℝ) ≤ 1 / 4) ∧
    ∀ μ ∈ Set.Icc (l / 2) (2 * l),
      (1 : ℝ) / 16 ≤ ((max (max (decay_rate_function k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal : ℝ) := by
  have from_membership : 1 ≤ k := by exact_mod_cast (by linarith : (1 : ℝ) ≤ k)
  have h_card_sum_2 : Measurable (decay_rate_function k (8 * l)) := by
    unfold decay_rate_function
    fun_prop
  have hgr : ∀ μ, ((max (max (decay_rate_function k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal : ℝ) =
      max (max (decay_rate_function k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2 := fun μ =>
    Real.coe_toNNReal _ (div_nonneg (le_max_right _ _) (by norm_num))
  refine ⟨by fun_prop, fun μ => ?_, fun μ hμ => ?_⟩
  · rw [hgr]
    have h1 := upper_bound_additive_combinatorics_sieve_4 from_membership (by linarith : (0 : ℝ) < 8 * l) μ
    have h2 : max (decay_rate_function k (8 * l) μ) 0 ≤ 1 := max_le h1 zero_le_one
    have h3 : max (max (decay_rate_function k (8 * l) μ) 0 / 2 - 1 / 8) 0 ≤ 3 / 8 :=
      max_le (by linarith) (by norm_num)
    linarith
  · rw [hgr]
    have h1 := lower_bound_additive_combinatorics_sieve hk hl hμ
    have h2 : 1 / 2 ≤ max (decay_rate_function k (8 * l) μ) 0 := le_max_of_le_left h1
    have h3 : 1 / 8 ≤ max (max (decay_rate_function k (8 * l) μ) 0 / 2 - 1 / 8) 0 :=
      le_max_of_le_left (by linarith)
    linarith

theorem exists_k_power_bound {S l : ℝ} (c : ℕ) (hS : 100 ≤ S) (hl : S ^ (c * c + 4 * c + 40) ≤ l) :
    ∃ k : ℕ, (16 : ℝ) ≤ k ∧ S ^ c ≤ k ∧ ((k : ℝ) * S) ^ c ≤ 8 * l / k := by
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have house_pow_le_pow_house : ∀ m ≤ c * c + 4 * c + 40, S ^ m ≤ l := fun m hm => (pow_le_pow_right₀ hS1 hm).trans hl
  have h_smooth_number_bound : S ≤ l := by simpa using house_pow_le_pow_house 1 (by omega)
  refine ⟨⌈S ^ (c + 1)⌉₊, ?_⟩
  have one_le_pow_8 : S ≤ S ^ (c + 1) := le_self_pow₀ hS1 (by omega)
  have h_local_property : S ^ (c + 1) ≤ (⌈S ^ (c + 1)⌉₊ : ℝ) := Nat.le_ceil _
  have transfer_prop_a : (⌈S ^ (c + 1)⌉₊ : ℝ) ≤ S ^ (c + 2) := by
    have := Nat.ceil_lt_add_one (pow_nonneg hS0 (c + 1))
    have e : S ^ (c + 2) = S ^ (c + 1) * S := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hS (pow_nonneg hS0 (c + 1)), one_le_pow₀ (n := c + 1) hS1]
  have transition_matrix_existence : (0 : ℝ) < ⌈S ^ (c + 1)⌉₊ := by linarith
  refine ⟨by linarith, (pow_le_pow_right₀ hS1 (by omega : c ≤ c + 1)).trans h_local_property, ?_⟩
  rw [le_div_iff₀ transition_matrix_existence]
  have h1 : (⌈S ^ (c + 1)⌉₊ : ℝ) * S ≤ S ^ (c + 3) := by
    have e : S ^ (c + 3) = S ^ (c + 2) * S := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right transfer_prop_a hS0
  have h2 : ((⌈S ^ (c + 1)⌉₊ : ℝ) * S) ^ c ≤ S ^ ((c + 3) * c) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (mul_nonneg transition_matrix_existence.le hS0) h1 c
  have h3 := mul_le_mul h2 transfer_prop_a transition_matrix_existence.le (pow_nonneg hS0 _)
  have h4 : S ^ ((c + 3) * c) * S ^ (c + 2) ≤ l := by
    rw [← pow_add]
    exact house_pow_le_pow_house _ (by nlinarith)
  linarith

theorem polynomial_inequality_chain {S G L l : ℝ} (c : ℕ) (hS : 40000 ≤ S) (hL2 : 2 ≤ L) (h_finrank_le_s : 100 * L ≤ S)
    (hl : S ^ (c * c + 4 * c + 40) ≤ l) (log_4_le_3 : l ^ 4 ≤ G) :
    12800 * (l * L ^ (c + 1)) + 4 * S ^ 30 ≤ G ∧
      12800 * (l * L ^ (c + 1)) + 4 * S ^ 30 ≤ l * L ^ (c * c + 4 * c + 40) := by
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have l_pos : 0 ≤ L := by linarith
  have house_pow_le_pow_house : ∀ m ≤ c * c + 4 * c + 40, S ^ m ≤ l := fun m hm => (pow_le_pow_right₀ hS1 hm).trans hl
  have h_smooth_number_bound : S ≤ l := by simpa using house_pow_le_pow_house 1 (by omega)
  have h_last_bound_4 : 0 < l := by linarith
  have complexification_tensor_lift_2 : 1 ≤ L ^ (c + 1) := one_le_pow₀ (by linarith)
  have k_log_pos : l ≤ l * L ^ (c + 1) := le_mul_of_one_le_right h_last_bound_4.le complexification_tensor_lift_2
  have h_poly_bound_8 : L ^ (c + 1) ≤ S ^ (c + 1) := pow_le_pow_left₀ l_pos (by linarith) _
  have hS2 : (12800 : ℝ) ≤ S ^ 2 := by nlinarith
  have last_witness : 12800 * L ^ (c + 1) ≤ l := by
    calc 12800 * L ^ (c + 1) ≤ S ^ 2 * S ^ (c + 1) := mul_le_mul hS2 h_poly_bound_8 (pow_nonneg l_pos _) (by positivity)
      _ = S ^ (c + 3) := by ring
      _ ≤ l := house_pow_le_pow_house _ (by nlinarith)
  have t_pow_bound_2 : 4 * S ^ 30 ≤ l := by
    calc 4 * S ^ 30 ≤ S * S ^ 30 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hS0 30)
      _ = S ^ 31 := by ring
      _ ≤ l := house_pow_le_pow_house _ (by nlinarith)
  constructor
  · have h1 : 12800 * (l * L ^ (c + 1)) ≤ l * l := by
      have := mul_le_mul_of_nonneg_left last_witness h_last_bound_4.le
      linarith
    have h2 : l * l + l ≤ l ^ 4 := by
      have e : l ^ 4 = (l * l) * (l * l) := by ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ l * l by nlinarith) (by positivity : (0 : ℝ) ≤ l * l)]
    linarith
  · have h_measure_bound_4 : L ^ (c + 1) * 16384 ≤ L ^ (c * c + 4 * c + 40) := by
      have e : L ^ (c * c + 4 * c + 40) = L ^ (c + 1) * L ^ (c * c + 3 * c + 39) := by
        rw [← pow_add]
        congr 1
        ring
      rw [e]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg l_pos _)
      calc (16384 : ℝ) = 2 ^ 14 := by norm_num
        _ ≤ L ^ 14 := pow_le_pow_left₀ (by norm_num) hL2 14
        _ ≤ L ^ (c * c + 3 * c + 39) := pow_le_pow_right₀ (by linarith) (by nlinarith)
    have h1 : (l * L ^ (c + 1)) * 16384 ≤ l * L ^ (c * c + 4 * c + 40) := by
      calc (l * L ^ (c + 1)) * 16384 = l * (L ^ (c + 1) * 16384) := by ring
        _ ≤ l * L ^ (c * c + 4 * c + 40) := mul_le_mul_of_nonneg_left h_measure_bound_4 h_last_bound_4.le
    linarith

theorem exists_large_Q {ω : prime_weight_structure} {S L : ℝ} {Y q : ℕ} [NeZero q] (hS : 40000 ≤ S) (hL2 : 2 ≤ L)
    (sl_condition : Real.log S ≤ L) (h_finrank_le_s : 100 * L ≤ S) (h_r_bound_le_qy : (1 : ℝ) ≤ Y) (h_log_y_eq : Real.log Y ≤ L)
    (nat_bound : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ≤ 2 * Y) (h_q_ne_zero : Real.log q ≤ L) :
    ∃ Q : ℕ, Q ≠ 0 ∧ (∀ m ≤ 13, parameter_size_constraints_complexity_degree_bounds ω S m (fun _ : Unit => Q)) ∧
      (∀ P ∈ ω.S, 8 * ((P : ℕ) : ℝ) ^ 1 * S ^ 40 ≤ Q) ∧ (q : ℝ) * S ^ 20 ≤ Q ∧ Real.log Q ≤ 100 * L := by
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have h_strict_witness : Y ≠ 0 := by rintro rfl; norm_num at h_r_bound_le_qy
  have hs0 : 0 < ⌈S⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hsS : S ≤ (⌈S⌉₊ : ℝ) := Nat.le_ceil S
  have pfaffian_as_determinant_of_submatrix : (⌈S⌉₊ : ℝ) ≤ 2 * S := by linarith [Nat.ceil_lt_add_one hS0]
  have hs1 : (1 : ℝ) ≤ ⌈S⌉₊ := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = q * (8 * (2 * Y) ^ 13 * ⌈S⌉₊ ^ 40) := ⟨_, rfl⟩
  have h_one_le_gr : (Q : ℝ) = q * (8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40) := by rw [hQ]; push_cast; ring
  refine ⟨Q, by rw [hQ]; exact Nat.mul_ne_zero (NeZero.ne q) (Nat.mul_ne_zero
    (Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ (by omega))) (pow_ne_zero _ (by omega))), ?_⟩
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have fin_succ_lt : (1 : ℝ) ≤ 2 * Y := by linarith
  have hA : (0 : ℝ) < (2 * Y) ^ 13 := pow_pos (by linarith) 13
  have hB : (0 : ℝ) < (⌈S⌉₊ : ℝ) ^ 40 := pow_pos (by linarith) 40
  have y_pow_bound := one_le_pow₀ (n := 13) fin_succ_lt
  have h_pow_bound_11 := one_le_pow₀ (n := 40) hs1
  have hM1 : (1 : ℝ) ≤ 8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40 := by nlinarith
  have q_in_span := mul_le_mul_of_nonneg_right integral_valued_implies_bounded_denominator (by linarith : (0 : ℝ) ≤ 8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40)
  have hAB := mul_pos hA hB
  have s_pow_20_pos : S ^ 20 ≤ (⌈S⌉₊ : ℝ) ^ 40 :=
    (pow_le_pow_left₀ hS0 hsS 20).trans (pow_le_pow_right₀ hs1 (by norm_num))
  have h_s_pow_le_lam : S ^ 40 ≤ (⌈S⌉₊ : ℝ) ^ 40 := pow_le_pow_left₀ hS0 hsS 40
  have h_log_eq : Real.log (q * (8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40)) ≤ 100 * L := by
    have z_sub_x_ne_zero : Real.log 8 ≤ 7 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have mem_inf_left : Real.log (2 * Y) ≤ 1 + L := by
      rw [Real.log_mul (by norm_num) (by linarith : (0 : ℝ) < Y).ne']
      linarith
    have group_action_jet_smoothness : Real.log (⌈S⌉₊ : ℝ) ≤ 1 + L := by
      have := Real.log_le_log (by linarith) pfaffian_as_determinant_of_submatrix
      rw [Real.log_mul (by norm_num) (by linarith : (0 : ℝ) < S).ne'] at this
      linarith
    rw [Real.log_mul (by linarith : (0 : ℝ) < q).ne' (by linarith : (0 : ℝ) < 8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40).ne',
      Real.log_mul (mul_pos (by norm_num) hA).ne' hB.ne', Real.log_mul (by norm_num) hA.ne', Real.log_pow,
      Real.log_pow]
    push_cast
    linarith
  refine ⟨fun m hm => ?_, fun P hP => ?_, ?_, by rw [h_one_le_gr]; exact h_log_eq⟩
  · unfold parameter_size_constraints_complexity_degree_bounds
    intro α
    dsimp only
    rw [h_one_le_gr]
    refine ⟨by linarith, fun P hP => ?_⟩
    have h1 : ((P : ℕ) : ℝ) ^ m ≤ (2 * Y) ^ 13 :=
      (pow_le_pow_left₀ (by positivity) (nat_bound P hP) m).trans (pow_le_pow_right₀ fin_succ_lt hm)
    have h2 := mul_le_mul h1 s_pow_20_pos (pow_nonneg hS0 20) hA.le
    linarith
  · have h1 : ((P : ℕ) : ℝ) ≤ (2 * Y) ^ 13 := (nat_bound P hP).trans (le_self_pow₀ fin_succ_lt (by norm_num))
    have h2 := mul_le_mul h1 h_s_pow_le_lam (pow_nonneg hS0 40) hA.le
    rw [h_one_le_gr, pow_one]
    linarith
  · rw [h_one_le_gr]
    have z_sub_x_ne_zero : (1 : ℝ) ≤ 8 * (2 * Y) ^ 13 := by linarith
    have hX : S ^ 20 ≤ 8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40 := by
      nlinarith [mul_le_mul_of_nonneg_right z_sub_x_ne_zero hB.le]
    exact mul_le_mul_of_nonneg_left hX (by linarith)

end additive_combinatorics_sieve

