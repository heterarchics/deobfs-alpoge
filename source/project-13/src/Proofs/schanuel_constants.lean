import Proofs.sc_growth_conditions
import Proofs.central_binom_prime_bounds

section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.schanuel_constants_2
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

class growth_parameters where
  m : ℕ
  al : ℕ
  be : ℕ
  t : ℝ
  m_plus_four_le_al : m + 4 ≤ al
  h_be_lower_bound : 530 ≤ be
def growth_parameters.T [K : growth_parameters] : ℝ := 10 ^ 6 * ((K.m : ℝ) + 1) ^ 3
def scale_param [K : growth_parameters] (_s : Sc) : ℝ := K.t
def inv_sq [growth_parameters] (s : Sc) : ℝ := (bounded_height_framework.schanuel_constants_2.scale_param s)⁻¹ ^ 2
def scaled_lambda [growth_parameters] (s : Sc) (a : ℕ) : ℝ := (bounded_height_framework.schanuel_constants_2.scale_param s)⁻¹ ^ a
def growth_parameters.valid_encoding_structure_conditional_midpoint_protocol [K : growth_parameters] (s : Sc) : Prop := growth_parameters.T ≤ (bounded_height_framework.schanuel_constants_2.scale_param s) ∧ (bounded_height_framework.schanuel_constants_2.scale_param s) ^ K.al ≤
    s.lam ∧ s.lam ^ K.be ≤ s.J ∧ Real.log s.J ≤ (bounded_height_framework.schanuel_constants_2.scale_param s)
def sc_filter [growth_parameters] : Filter Sc := 𝓟 {s | growth_parameters.valid_encoding_structure_conditional_midpoint_protocol s}
class bounded_by_m [K : growth_parameters] (x : ℝ) : Prop where
  le : x ≤ K.m

variable [K : growth_parameters]

theorem sc_filter_eventually_iff {p : Sc → Prop} : (∀ᶠ s in sc_filter, p s) ↔ ∀ s : Sc, growth_parameters.valid_encoding_structure_conditional_midpoint_protocol s → p s :=
  eventually_principal
theorem one_le_m_plus_one : (1 : ℝ) ≤ (K.m : ℝ) + 1 := le_add_of_nonneg_left K.m.cast_nonneg
theorem bound_by_million_times_m_plus_one {x : ℝ} (h : x ≤ 10 ^ 6 * ((K.m : ℝ) + 1)) : x ≤ growth_parameters.T :=
  h.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ one_le_m_plus_one (by norm_num)) (by norm_num))
theorem bound_by_million {x : ℝ} (h : x ≤ 10 ^ 6) : x ≤ growth_parameters.T := bound_by_million_times_m_plus_one (by linarith [one_le_m_plus_one (K := K)])

theorem pair_lift_map {p : Prop} (h : K.m + 4 ≤ K.al → 530 ≤ K.be → p) : p := h K.m_plus_four_le_al K.h_be_lower_bound

section Sites
variable (x : ℝ) [hx : bounded_by_m x]
theorem x_le_schanuel_threshold : x ≤ growth_parameters.T := bound_by_million_times_m_plus_one (by linarith [hx.le, one_le_m_plus_one (K := K)])
theorem two_x_le_schanuel_threshold : 2 * x ≤ growth_parameters.T := bound_by_million_times_m_plus_one (by linarith [hx.le, one_le_m_plus_one (K := K)])
theorem eight_x_le_threshold_T : 8 * x ≤ growth_parameters.T := bound_by_million_times_m_plus_one (by linarith [hx.le, one_le_m_plus_one (K := K)])
theorem six_plus_six_x_le_T : 6 + 6 * x ≤ growth_parameters.T := bound_by_million_times_m_plus_one (by linarith [hx.le, one_le_m_plus_one (K := K)])
theorem two_x_plus_two_le_T : 2 * x + 2 ≤ growth_parameters.T := bound_by_million_times_m_plus_one (by linarith [hx.le, one_le_m_plus_one (K := K)])
end Sites
section Nat
variable (n : ℕ) [hn : bounded_by_m (n : ℝ)]
theorem n_plus_one_le_T : (n : ℝ) + 1 ≤ growth_parameters.T := bound_by_million_times_m_plus_one (by linarith [hn.le, one_le_m_plus_one (K := K)])
variable (C₀ : ℕ) [hC : bounded_by_m (C₀ : ℝ)]
theorem product_bound_by_T {x y : ℝ} (hx : x ≤ 400 * (2 * n + 52)) (hy₀ : 0 ≤ y) (hy : y ≤ (n + 4) * C₀ + 23) :
    x * y ≤ growth_parameters.T := by
  have hm : (0 : ℝ) ≤ K.m := K.m.cast_nonneg
  have h₁ : x ≤ 20800 * ((K.m : ℝ) + 1) := by linarith [hn.le]
  have h₂ : ((n : ℝ) + 4) * C₀ ≤ (K.m + 4) * K.m :=
      mul_le_mul (by linarith [hn.le]) hC.le C₀.cast_nonneg (by linarith)
  have h₃ : y ≤ 23 * ((K.m : ℝ) + 1) ^ 2 := by nlinarith [mul_nonneg hm hm]
  calc x * y ≤ 20800 * ((K.m : ℝ) + 1) * (23 * ((K.m : ℝ) + 1) ^ 2) :=
        mul_le_mul h₁ h₃ hy₀ (by positivity)
    _ = 478400 * ((K.m : ℝ) + 1) ^ 3 := by ring
    _ ≤ growth_parameters.T := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
theorem n_times_C0_plus_one_le_threshold_T : (n : ℝ) * (C₀ + 1) ≤ growth_parameters.T :=
  product_bound_by_T n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
    (by nlinarith [n.cast_nonneg (α := ℝ), C₀.cast_nonneg (α := ℝ)])
theorem threshold_bound_schanuel_constants_3 : ((n : ℝ) + 4) * C₀ + 21 ≤ growth_parameters.T :=
  (one_mul _).symm.trans_le (product_bound_by_T n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
      (by linarith))
theorem double_n_plus_52_times_affine_le_threshold_T : (2 * (n : ℝ) + 52) * ((n + 4) * C₀ + 21) ≤ growth_parameters.T :=
  product_bound_by_T n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith)
theorem n_times_n_plus_four_C0_plus_22_le_threshold_T : (n : ℝ) * ((n + 4) * C₀ + 22) ≤ growth_parameters.T :=
  product_bound_by_T n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith)
end Nat

theorem growth_parameters.valid_encoding_structure_conditional_midpoint_protocol.power_le_lambda {s : Sc} (h : growth_parameters.valid_encoding_structure_conditional_midpoint_protocol s) {a : ℕ} (ha : a ≤ K.al) : (bounded_height_framework.schanuel_constants_2.scale_param s) ^ a ≤
    s.lam :=
  (pow_le_pow_right₀ ((bound_by_million (by norm_num)).trans h.1) ha).trans h.2.1
theorem growth_parameters.valid_encoding_structure_conditional_midpoint_protocol.good_scale_lam_pow_le_J {s : Sc} (h : growth_parameters.valid_encoding_structure_conditional_midpoint_protocol s) {a : ℕ} (ha : a ≤ K.be) : s.lam ^ a ≤ s.J :=
  (pow_le_pow_right₀ (by simpa using h.power_le_lambda (Nat.zero_le _)) ha).trans h.2.2.1
theorem eventually_satisfies_predicate : ∀ᶠ s : Sc in sc_filter, growth_parameters.valid_encoding_structure_conditional_midpoint_protocol s := sc_filter_eventually_iff.2 fun _ h => h
theorem log_le_function_eventually : ∀ᶠ s : Sc in sc_filter, Real.log s.J ≤ (bounded_height_framework.schanuel_constants_2.scale_param s) :=
  eventually_satisfies_predicate.mono fun _ h => h.2.2.2
theorem sc_t_lower_bound_eventually (c : ℝ) (hc : c ≤ growth_parameters.T) : ∀ᶠ s : Sc in sc_filter, c ≤ (bounded_height_framework.schanuel_constants_2.scale_param s) :=
  eventually_satisfies_predicate.mono fun _ h => hc.trans h.1
theorem lam_dominates_poly_in_t (c : ℝ) (a : ℕ) (hT : c ≤ growth_parameters.T) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in sc_filter,
    c * (bounded_height_framework.schanuel_constants_2.scale_param s) ^ a ≤ s.lam := by
  filter_upwards [sc_t_lower_bound_eventually c hT, sc_t_lower_bound_eventually 0 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)), eventually_satisfies_predicate] with s hc h0 h
  calc c * (bounded_height_framework.schanuel_constants_2.scale_param s) ^ a ≤ (bounded_height_framework.schanuel_constants_2.scale_param s) * (bounded_height_framework.schanuel_constants_2.scale_param s) ^ a := by gcongr
    _ = (bounded_height_framework.schanuel_constants_2.scale_param s) ^ (a + 1) := by ring
    _ ≤ s.lam := h.power_le_lambda ha
theorem lam_dominates_constant (c : ℝ) (hT : c ≤ growth_parameters.T) : ∀ᶠ s : Sc in sc_filter, c ≤ s.lam := by
  simpa using lam_dominates_poly_in_t c 0 hT (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega))
theorem J_dominates_poly_in_lam (c : ℝ) (a : ℕ) (hT : c ≤ growth_parameters.T) (ha : a + 1 ≤ K.be) : ∀ᶠ s : Sc in sc_filter, c * s.lam ^ a ≤
    s.J := by
  filter_upwards [lam_dominates_constant c hT, lam_dominates_constant 0 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)), eventually_satisfies_predicate] with
      s hc h0 h
  calc c * s.lam ^ a ≤ s.lam * s.lam ^ a := by gcongr
    _ = s.lam ^ (a + 1) := by ring
    _ ≤ s.J := h.good_scale_lam_pow_le_J ha
theorem J_dominates_constant (c : ℝ) (hT : c ≤ growth_parameters.T) : ∀ᶠ s : Sc in sc_filter, c ≤ s.J := by
  simpa using J_dominates_poly_in_lam c 0 hT (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega))
theorem ordering_chain_eventually : ∀ᶠ s : Sc in sc_filter, 2 ≤ (bounded_height_framework.schanuel_constants_2.scale_param s) ∧ (bounded_height_framework.schanuel_constants_2.scale_param s) ≤ s.lam ∧ s.lam ≤
    s.J := by
  filter_upwards [sc_t_lower_bound_eventually 2 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)), eventually_satisfies_predicate] with s h2 h
  exact ⟨h2, by simpa using h.power_le_lambda (a := 1) (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega)), by
      simpa using h.good_scale_lam_pow_le_J (a := 1) (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega))⟩
theorem exponential_lower_bound_J (n : ℕ) [hn : bounded_by_m (n : ℝ)] : ∀ᶠ s : Sc in sc_filter, 2 ^ (n + 3) ≤ s.J := by
  have : n ≤ K.m := by exact_mod_cast hn.le
  filter_upwards [ordering_chain_eventually, eventually_satisfies_predicate] with s ⟨h2, _, left_kernel_of_one_minus_eps⟩ h
  exact (pow_le_pow_left₀ (by norm_num) h2 _).trans
      ((h.power_le_lambda (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega))).trans left_kernel_of_one_minus_eps)
omit K in
private theorem power_inverse_inequality_schanuel_constants_2 {c x : ℝ} (hx : 0 < x) (hc : c ≤ x) (b a : ℕ) :
    c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x⁻¹ ^ a :=
  calc c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x * x ^ b * x⁻¹ ^ (a + b + 1) := by gcongr
    _ = (x * x⁻¹) ^ (b + 1) * x⁻¹ ^ a := by ring
    _ = x⁻¹ ^ a := by rw [mul_inv_cancel₀ hx.ne', one_pow, one_mul]
theorem t_power_times_seq_decay (c : ℝ) (b a : ℕ) (hT : c ≤ growth_parameters.T) : ∀ᶠ s : Sc in sc_filter,
    c * (bounded_height_framework.schanuel_constants_2.scale_param s) ^ b * (bounded_height_framework.schanuel_constants_2.scaled_lambda s) (a + b + 1) ≤ (bounded_height_framework.schanuel_constants_2.scaled_lambda s) a := by
  filter_upwards [sc_t_lower_bound_eventually c hT, sc_t_lower_bound_eventually 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))] with s hc h1
  exact power_inverse_inequality_schanuel_constants_2 (one_pos.trans_le h1) hc b a
theorem lam_power_times_seq_decay (c : ℝ) (b a : ℕ) (hT : c ≤ growth_parameters.T) : ∀ᶠ s : Sc in sc_filter,
    c * s.lam ^ b * s.sc_inv_lam_pow_c (a + b + 1) ≤ s.sc_inv_lam_pow_c a := by
  filter_upwards [lam_dominates_constant c hT, lam_dominates_constant 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))] with s hc h1
  exact power_inverse_inequality_schanuel_constants_2 (one_pos.trans_le h1) hc b a
theorem iterated_one_le_value (c : ℝ) (a : ℕ) (hT : c ≤ growth_parameters.T) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in sc_filter,
    c * s.sc_inv_lam_pow_c 1 ≤ (bounded_height_framework.schanuel_constants_2.scaled_lambda s) a := by
  filter_upwards [lam_dominates_poly_in_t c a hT ha, sc_t_lower_bound_eventually 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
      lam_dominates_constant 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))] with s hc ht hl
  have hypotheses_imply_all_satisfying : 0 < (bounded_height_framework.schanuel_constants_2.scale_param s) ^ a := by positivity
  rw [Sc.sc_inv_lam_pow_c, bounded_height_framework.schanuel_constants_2.scaled_lambda, pow_one, inv_pow, ← div_eq_mul_inv, ← one_div,
      div_le_div_iff₀ (by positivity) hypotheses_imply_all_satisfying, one_mul]
  exact hc
theorem seqs_positive_antitone : ∀ᶠ s : Sc in sc_filter, (∀ a, 0 < (bounded_height_framework.schanuel_constants_2.scaled_lambda s) a) ∧
    Antitone (bounded_height_framework.schanuel_constants_2.scaled_lambda s) ∧ (∀ a, 0 < s.sc_inv_lam_pow_c a) ∧ Antitone s.sc_inv_lam_pow_c := by
  filter_upwards [sc_t_lower_bound_eventually 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
      lam_dominates_constant 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))] with s ht hl
  refine ⟨fun a => by unfold bounded_height_framework.schanuel_constants_2.scaled_lambda; positivity, fun a b hab => ?_,
      fun a => by unfold Sc.sc_inv_lam_pow_c; positivity,
    fun a b hab => ?_⟩
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht) hab
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl) hab
theorem combined_triple_inequality (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) [bounded_by_m (n : ℝ)] : ∀ᶠ s : Sc in sc_filter, 20 ≤ s.sc_log_nat_ceil_bound n C₀ ∧
    s.sc_log_nat_ceil_bound n C₀ ≤ ((n + 4) * C₀ + 21) * (bounded_height_framework.schanuel_constants_2.scale_param s) ∧ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 ≤
        s.pair_def n C₀ := by
  filter_upwards [J_dominates_constant 2 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)), exponential_lower_bound_J n, log_le_function_eventually,
      J_dominates_constant 3 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))] with s h2 hn h_log_norm_eq_2 h3
  set N := (n + 4) * C₀ + 20 with hN
  have left_kernel_of_one_minus_eps : 0 < s.J := by linarith
  have h_commute : 1 ≤ s.J ^ N := one_le_pow₀ (by linarith)
  have ideal_restriction_norm_bound : s.J ^ N ≤ s.pair_def n C₀ := Nat.le_ceil _
  have bound_monotone_exponent : (s.pair_def n C₀ : ℝ) ≤ s.J ^ (N + 1) :=
    calc (s.pair_def n C₀ : ℝ) ≤ s.J ^ N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ s.J ^ N * 2 := by linarith
      _ ≤ s.J ^ N * s.J := by gcongr
      _ = s.J ^ (N + 1) := (pow_succ _ _).symm
  refine ⟨?_, ?_, le_trans ?_ ideal_restriction_norm_bound⟩
  · have one : 1 ≤ Real.log s.J := (Real.le_log_iff_exp_le left_kernel_of_one_minus_eps).2 (by linarith [Real.exp_one_lt_d9])
    have n_at_least_20 : (20 : ℝ) ≤ N := by exact_mod_cast Nat.le_add_left _ _
    calc (20 : ℝ) ≤ (N : ℝ) * Real.log s.J := n_at_least_20.trans (le_mul_of_one_le_right N.cast_nonneg one)
      _ = Real.log (s.J ^ N) := (Real.log_pow _ _).symm
      _ ≤ s.sc_log_nat_ceil_bound n C₀ := Real.log_le_log (by positivity) ideal_restriction_norm_bound
  · calc s.sc_log_nat_ceil_bound n C₀ ≤ Real.log (s.J ^ (N + 1)) := Real.log_le_log (by linarith) bound_monotone_exponent
      _ = ((n + 4) * C₀ + 21) * Real.log s.J := by rw [Real.log_pow, hN]; push_cast; ring
      _ ≤ ((n + 4) * C₀ + 21) * (bounded_height_framework.schanuel_constants_2.scale_param s) :=
          mul_le_mul_of_nonneg_left h_log_norm_eq_2 (by positivity)
  · have hC : (2 : ℝ) ^ (n + 3) ≤ s.J ^ C₀ := hn.trans (le_self_pow₀ (by linarith) (by omega))
    calc (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 =
          2 ^ (n + 3) * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by ring
      _ ≤ s.J ^ C₀ * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by gcongr
      _ = s.J ^ N := by rw [hN]; ring
theorem J_power_le_iterated {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in sc_filter, s.J ^ 9 ≤ prime_count_in_interval C₀ s.J := by
  filter_upwards [J_dominates_constant (361 ^ 2) (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))] with s left_kernel_of_one_minus_eps
  have h1 : 1 ≤ s.J := le_trans (by norm_num) left_kernel_of_one_minus_eps
  have hx : 1 ≤ s.J ^ C₀ := one_le_pow₀ h1
  set m := ⌊s.J ^ C₀⌋₊
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hlt : s.J ^ C₀ < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ s.J ^ C₀ := Nat.floor_le (by positivity)
  have hsub : ultrafilter_data.primes_in_interval_prime_counting_binomial_bounds m ⊆ (Finset.Icc ⌈s.J ^ C₀⌉₊ ⌊2 * s.J ^ C₀⌋₊).filter
      Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast integral_valued_implies_bounded_denominator)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast norm_inv_two_rat_le_one
    linarith
  have h_pow_le : s.J ^ 10 ≤ 2 * m := by linarith [pow_le_pow_right₀ h1 h]
  exact (ultrafilter_data.prime_count_lower_bound_prime_counting_binomial_bounds left_kernel_of_one_minus_eps h_pow_le).trans (by exact_mod_cast Finset.card_le_card hsub)
theorem prime_count_pos_eventually {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in sc_filter, 0 < prime_count_in_interval C₀ s.J := by
  filter_upwards [J_power_le_iterated h, J_dominates_constant 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))] with s hs h1
  exact_mod_cast (one_pos.trans_le (one_le_pow₀ h1)).trans_le hs

end bounded_height_framework.schanuel_constants_2
