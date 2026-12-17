module

public import Proofs.sc_growth_conditions
import Proofs.central_binom_prime_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.schanuel_constants_2
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

class growth_parameters where
  m : ℕ
  al : ℕ
  be : ℕ
  t : ℝ
  m_plus_four_le_al : m + 4 ≤ al
  h_be_lower_bound : 530 ≤ be
def growth_parameters.T [K : growth_parameters] : ℝ := 10 ^ 6 * ((K.m : ℝ) + 1) ^ 3
def tower_monotonicity_hilbert_irreducibility_nullstellensatz [K : growth_parameters] (_s : Sc) : ℝ := K.t
def inv_sq [growth_parameters] (s : Sc) : ℝ := (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⁻¹ ^ 2
def scaled_lambda [growth_parameters] (s : Sc) (a : ℕ) : ℝ := (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⁻¹ ^ a
def sq_2 [growth_parameters] (s : Sc) (r : ℕ) : ℝ≥0 := ((bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ r).toNNReal
def ceil_t_pow [growth_parameters] (s : Sc) (κ : ℕ) : ℕ := ⌈(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ κ⌉₊
def growth_parameters.density_condition_good_points_density [K : growth_parameters] (s : Sc) : Prop := growth_parameters.T ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ∧ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ K.al ≤ s.lam ∧ s.lam ^ K.be ≤ s.J ∧ Real.log s.J ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)
def good_filter [growth_parameters] : Filter Sc := 𝓟 {s | growth_parameters.density_condition_good_points_density s}
class bounded_by_m [K : growth_parameters] (x : ℝ) : Prop where
  le : x ≤ K.m

variable [K : growth_parameters]

theorem eventually_iff_forall_good {p : Sc → Prop} : (∀ᶠ s in good_filter, p s) ↔ ∀ s : Sc, growth_parameters.density_condition_good_points_density s → p s := eventually_principal
theorem one_le_m_plus_one : (1 : ℝ) ≤ (K.m : ℝ) + 1 := le_add_of_nonneg_left K.m.cast_nonneg
theorem bound_by_million_times_m_plus_one {x : ℝ} (h : x ≤ 10 ^ 6 * ((K.m : ℝ) + 1)) : x ≤ growth_parameters.T :=
  h.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ one_le_m_plus_one (by norm_num)) (by norm_num))
theorem bound_by_million {x : ℝ} (h : x ≤ 10 ^ 6) : x ≤ growth_parameters.T := bound_by_million_times_m_plus_one (by linarith [one_le_m_plus_one (K := K)])

theorem conditional_on_K_parameters {p : Prop} (h : K.m + 4 ≤ K.al → 530 ≤ K.be → p) : p := h K.m_plus_four_le_al K.h_be_lower_bound

section Sites
variable (x : ℝ) [hx : bounded_by_m x]
theorem x_le_schanuel_threshold : x ≤ growth_parameters.T := bound_by_million_times_m_plus_one (by linarith [hx.le, one_le_m_plus_one (K := K)])
theorem two_x_le_schanuel_threshold : 2 * x ≤ growth_parameters.T := bound_by_million_times_m_plus_one (by linarith [hx.le, one_le_m_plus_one (K := K)])
theorem four_x_le_threshold_T : 4 * x ≤ growth_parameters.T := bound_by_million_times_m_plus_one (by linarith [hx.le, one_le_m_plus_one (K := K)])
theorem eight_x_le_threshold_T : 8 * x ≤ growth_parameters.T := bound_by_million_times_m_plus_one (by linarith [hx.le, one_le_m_plus_one (K := K)])
theorem six_plus_six_x_le_T : 6 + 6 * x ≤ growth_parameters.T := bound_by_million_times_m_plus_one (by linarith [hx.le, one_le_m_plus_one (K := K)])
theorem three_x_plus_one_le_T : 3 * x + 1 ≤ growth_parameters.T := bound_by_million_times_m_plus_one (by linarith [hx.le, one_le_m_plus_one (K := K)])
theorem two_x_plus_two_le_T : 2 * x + 2 ≤ growth_parameters.T := bound_by_million_times_m_plus_one (by linarith [hx.le, one_le_m_plus_one (K := K)])
end Sites
section Nat
variable (n : ℕ) [hn : bounded_by_m (n : ℝ)]
theorem n_plus_one_le_T : (n : ℝ) + 1 ≤ growth_parameters.T := bound_by_million_times_m_plus_one (by linarith [hn.le, one_le_m_plus_one (K := K)])
theorem sixteen_hundred_n_plus_one_le_T : 1600 * ((n : ℝ) + 1) ≤ growth_parameters.T := bound_by_million_times_m_plus_one (by linarith [hn.le, one_le_m_plus_one (K := K)])
theorem nine_hundred_twenty_eight_sqrt_n_sq_le_T : (928 * √(n : ℝ)) ^ 2 ≤ growth_parameters.T := by
  rw [mul_pow, Real.sq_sqrt n.cast_nonneg]
  exact bound_by_million_times_m_plus_one (by linarith [hn.le, one_le_m_plus_one (K := K)])
theorem two_sqrt_n_plus_one_le_T : 2 * √((n : ℝ) + 1) ≤ growth_parameters.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have : √((n : ℝ) + 1) ≤ n + 1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  exact bound_by_million_times_m_plus_one (by linarith [hn.le, one_le_m_plus_one (K := K)])
theorem seven_hundred_sixty_eight_sqrt_n_le_T : 768 * √(n : ℝ) ≤ growth_parameters.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have : √(n : ℝ) ≤ n + 1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  exact bound_by_million_times_m_plus_one (by linarith [hn.le, one_le_m_plus_one (K := K)])
theorem four_n_x_le_T (x : ℝ) [hx : bounded_by_m x] : 4 * n * x ≤ growth_parameters.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hm : (0 : ℝ) ≤ K.m := K.m.cast_nonneg
  have h₁ : (n : ℝ) * x ≤ K.m * K.m := (mul_le_mul_of_nonneg_left hx.le h0).trans (mul_le_mul_of_nonneg_right hn.le hm)
  unfold growth_parameters.T
  nlinarith [mul_nonneg hm hm, mul_nonneg hm (mul_nonneg hm hm)]
variable (C₀ : ℕ) [hC : bounded_by_m (C₀ : ℝ)]
theorem product_xy_le_T {x y : ℝ} (hx : x ≤ 400 * (2 * n + 52)) (hy₀ : 0 ≤ y) (hy : y ≤ (n + 4) * C₀ + 23) : x * y ≤ growth_parameters.T := by
  have hm : (0 : ℝ) ≤ K.m := K.m.cast_nonneg
  have h₁ : x ≤ 20800 * ((K.m : ℝ) + 1) := by linarith [hn.le]
  have h₂ : ((n : ℝ) + 4) * C₀ ≤ (K.m + 4) * K.m := mul_le_mul (by linarith [hn.le]) hC.le C₀.cast_nonneg (by linarith)
  have h₃ : y ≤ 23 * ((K.m : ℝ) + 1) ^ 2 := by nlinarith [mul_nonneg hm hm]
  calc x * y ≤ 20800 * ((K.m : ℝ) + 1) * (23 * ((K.m : ℝ) + 1) ^ 2) := mul_le_mul h₁ h₃ hy₀ (by positivity)
    _ = 478400 * ((K.m : ℝ) + 1) ^ 3 := by ring
    _ ≤ growth_parameters.T := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
theorem scaled_linear_product_le_T {m : ℕ} (hm : m ≤ 2 * n + 51) : 400 * (((m : ℝ) + 1) * ((n + 4) * C₀ + 21)) ≤ growth_parameters.T := by
  have : (m : ℝ) ≤ 2 * n + 51 := by exact_mod_cast hm
  rw [← mul_assoc]
  exact product_xy_le_T n C₀ (by linarith) (by positivity) (by linarith)
theorem scaled_k_product_le_T {k : ℕ} (hm : k ≤ 2 * n + 51) : 100 * ((k : ℝ) * ((n + 4) * C₀ + 21) + 2) ≤ growth_parameters.T := by
  refine le_trans ?_ (scaled_linear_product_le_T n C₀ hm)
  have h₁ : (0 : ℝ) ≤ ((n : ℝ) + 4) * C₀ := by positivity
  have h₂ : (0 : ℝ) ≤ (k : ℝ) * ((n + 4) * C₀ + 21) := by positivity
  nlinarith
theorem n_times_C0_plus_one_le_threshold_T : (n : ℝ) * (C₀ + 1) ≤ growth_parameters.T :=
  product_xy_le_T n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
    (by nlinarith [n.cast_nonneg (α := ℝ), C₀.cast_nonneg (α := ℝ)])
theorem n_plus_four_C0_plus_21_le_threshold_T : ((n : ℝ) + 4) * C₀ + 21 ≤ growth_parameters.T :=
  (one_mul _).symm.trans_le (product_xy_le_T n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith))
theorem double_n_plus_52_times_affine_le_threshold_T : (2 * (n : ℝ) + 52) * ((n + 4) * C₀ + 21) ≤ growth_parameters.T :=
  product_xy_le_T n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith)
theorem n_times_n_plus_four_C0_plus_22_le_threshold_T : (n : ℝ) * ((n + 4) * C₀ + 22) ≤ growth_parameters.T :=
  product_xy_le_T n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith)
end Nat

theorem growth_parameters.density_condition_good_points_density.t_pow_a_le_lam {s : Sc} (h : growth_parameters.density_condition_good_points_density s) {a : ℕ} (ha : a ≤ K.al) : (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ a ≤ s.lam :=
  (pow_le_pow_right₀ ((bound_by_million (by norm_num)).trans h.1) ha).trans h.2.1
theorem growth_parameters.density_condition_good_points_density.lam_pow_a_le_J {s : Sc} (h : growth_parameters.density_condition_good_points_density s) {a : ℕ} (ha : a ≤ K.be) : s.lam ^ a ≤ s.J :=
  (pow_le_pow_right₀ (by simpa using h.t_pow_a_le_lam (Nat.zero_le _)) ha).trans h.2.2.1
theorem eventually_satisfies_predicate : ∀ᶠ s : Sc in good_filter, growth_parameters.density_condition_good_points_density s := eventually_iff_forall_good.2 fun _ h => h
theorem eventually_log_J_le_scale : ∀ᶠ s : Sc in good_filter, Real.log s.J ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := eventually_satisfies_predicate.mono fun _ h => h.2.2.2
theorem eventually_c_le_t (c : ℝ) (hc : c ≤ growth_parameters.T) : ∀ᶠ s : Sc in good_filter, c ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := eventually_satisfies_predicate.mono fun _ h => hc.trans h.1
theorem lam_dominates_poly_in_t (c : ℝ) (a : ℕ) (hT : c ≤ growth_parameters.T) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in good_filter, c * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ a ≤ s.lam := by
  filter_upwards [eventually_c_le_t c hT, eventually_c_le_t 0 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)), eventually_satisfies_predicate] with s hc h0 h
  calc c * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ a ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ a := by gcongr
    _ = (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ (a + 1) := by ring
    _ ≤ s.lam := h.t_pow_a_le_lam ha
theorem eventually_c_le_lam (c : ℝ) (hT : c ≤ growth_parameters.T) : ∀ᶠ s : Sc in good_filter, c ≤ s.lam := by simpa using lam_dominates_poly_in_t c 0 hT (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
theorem J_dominates_poly_in_lam (c : ℝ) (a : ℕ) (hT : c ≤ growth_parameters.T) (ha : a + 1 ≤ K.be) : ∀ᶠ s : Sc in good_filter, c * s.lam ^ a ≤ s.J := by
  filter_upwards [eventually_c_le_lam c hT, eventually_c_le_lam 0 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)), eventually_satisfies_predicate] with s hc h0 h
  calc c * s.lam ^ a ≤ s.lam * s.lam ^ a := by gcongr
    _ = s.lam ^ (a + 1) := by ring
    _ ≤ s.J := h.lam_pow_a_le_J ha
theorem eventually_c_le_J (c : ℝ) (hT : c ≤ growth_parameters.T) : ∀ᶠ s : Sc in good_filter, c ≤ s.J := by simpa using J_dominates_poly_in_lam c 0 hT (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
theorem eventually_t_le_lam_le_J : ∀ᶠ s : Sc in good_filter, 2 ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ∧ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ≤ s.lam ∧ s.lam ≤ s.J := by
  filter_upwards [eventually_c_le_t 2 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)), eventually_satisfies_predicate] with s h2 h
  exact ⟨h2, by simpa using h.t_pow_a_le_lam (a := 1) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)), by simpa using h.lam_pow_a_le_J (a := 1) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))⟩
theorem two_pow_n_plus_three_le_j (n : ℕ) [hn : bounded_by_m (n : ℝ)] : ∀ᶠ s : Sc in good_filter, 2 ^ (n + 3) ≤ s.J := by
  have : n ≤ K.m := by exact_mod_cast hn.le
  filter_upwards [eventually_t_le_lam_le_J, eventually_satisfies_predicate] with s ⟨h2, _, left_kernel_of_one_minus_eps⟩ h
  exact (pow_le_pow_left₀ (by norm_num) h2 _).trans ((h.t_pow_a_le_lam (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))).trans left_kernel_of_one_minus_eps)
omit K in
private theorem power_inverse_inequality_schanuel_constants_2 {c x : ℝ} (hx : 0 < x) (hc : c ≤ x) (b a : ℕ) :
    c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x⁻¹ ^ a :=
  calc c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x * x ^ b * x⁻¹ ^ (a + b + 1) := by gcongr
    _ = (x * x⁻¹) ^ (b + 1) * x⁻¹ ^ a := by ring
    _ = x⁻¹ ^ a := by rw [mul_inv_cancel₀ hx.ne', one_pow, one_mul]
theorem t_power_times_seq_decay (c : ℝ) (b a : ℕ) (hT : c ≤ growth_parameters.T) : ∀ᶠ s : Sc in good_filter, c * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ b * (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) (a + b + 1) ≤ (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a := by
  filter_upwards [eventually_c_le_t c hT, eventually_c_le_t 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))] with s hc h1
  exact power_inverse_inequality_schanuel_constants_2 (one_pos.trans_le h1) hc b a
theorem c_lam_pow_b_w_succ_le_w (c : ℝ) (b a : ℕ) (hT : c ≤ growth_parameters.T) : ∀ᶠ s : Sc in good_filter, c * s.lam ^ b * s.sc_inv_lam_pow_c (a + b + 1) ≤ s.sc_inv_lam_pow_c a := by
  filter_upwards [eventually_c_le_lam c hT, eventually_c_le_lam 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))] with s hc h1
  exact power_inverse_inequality_schanuel_constants_2 (one_pos.trans_le h1) hc b a
theorem eventually_lam_one_le (c : ℝ) (a : ℕ) (hT : c ≤ growth_parameters.T) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in good_filter, c * s.sc_inv_lam_pow_c 1 ≤ (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a := by
  filter_upwards [lam_dominates_poly_in_t c a hT ha, eventually_c_le_t 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)), eventually_c_le_lam 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))] with s hc ht hl
  have hypotheses_imply_all_satisfying : 0 < (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ a := by positivity
  rw [Sc.sc_inv_lam_pow_c, bounded_height_framework_2.schanuel_constants_2.scaled_lambda, pow_one, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) hypotheses_imply_all_satisfying, one_mul]
  exact hc
theorem seq1_times_lam_ge_one (a : ℕ) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in good_filter, 1 ≤ (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a * s.lam := by
  filter_upwards [lam_dominates_poly_in_t 1 a (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) ha, eventually_c_le_t 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))] with s hc ht
  rw [bounded_height_framework_2.schanuel_constants_2.scaled_lambda, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hc
theorem seqs_positive_antitone : ∀ᶠ s : Sc in good_filter, (∀ a, 0 < (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a) ∧ Antitone (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) ∧ (∀ a, 0 < s.sc_inv_lam_pow_c a) ∧ Antitone s.sc_inv_lam_pow_c := by
  filter_upwards [eventually_c_le_t 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)), eventually_c_le_lam 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))] with s ht hl
  refine ⟨fun a => by unfold bounded_height_framework_2.schanuel_constants_2.scaled_lambda; positivity, fun a b hab => ?_, fun a => by unfold Sc.sc_inv_lam_pow_c; positivity,
    fun a b hab => ?_⟩
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht) hab
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl) hab
theorem triple_bound_on_w_and_v (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) [bounded_by_m (n : ℝ)] : ∀ᶠ s : Sc in good_filter, 20 ≤ s.sc_log_nat_ceil_bound n C₀ ∧
    s.sc_log_nat_ceil_bound n C₀ ≤ ((n + 4) * C₀ + 21) * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ∧ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 ≤ s.lift_to_extended_index n C₀ := by
  filter_upwards [eventually_c_le_J 2 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)), two_pow_n_plus_three_le_j n, eventually_log_J_le_scale, eventually_c_le_J 3 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))] with s h2 hn h_log_norm_eq_2 h3
  set N := (n + 4) * C₀ + 20 with hN
  have left_kernel_of_one_minus_eps : 0 < s.J := by linarith
  have h_commute_5 : 1 ≤ s.J ^ N := one_le_pow₀ (by linarith)
  have ideal_restriction_norm_bound : s.J ^ N ≤ s.lift_to_extended_index n C₀ := Nat.le_ceil _
  have homogeneous_poly_norm_bound_variety_ideal_tools : (s.lift_to_extended_index n C₀ : ℝ) ≤ s.J ^ (N + 1) :=
    calc (s.lift_to_extended_index n C₀ : ℝ) ≤ s.J ^ N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ s.J ^ N * 2 := by linarith
      _ ≤ s.J ^ N * s.J := by gcongr
      _ = s.J ^ (N + 1) := (pow_succ _ _).symm
  refine ⟨?_, ?_, le_trans ?_ ideal_restriction_norm_bound⟩
  · have one : 1 ≤ Real.log s.J := (Real.le_log_iff_exp_le left_kernel_of_one_minus_eps).2 (by linarith [Real.exp_one_lt_d9])
    have n_at_least_20 : (20 : ℝ) ≤ N := by exact_mod_cast Nat.le_add_left _ _
    calc (20 : ℝ) ≤ (N : ℝ) * Real.log s.J := n_at_least_20.trans (le_mul_of_one_le_right N.cast_nonneg one)
      _ = Real.log (s.J ^ N) := (Real.log_pow _ _).symm
      _ ≤ s.sc_log_nat_ceil_bound n C₀ := Real.log_le_log (by positivity) ideal_restriction_norm_bound
  · calc s.sc_log_nat_ceil_bound n C₀ ≤ Real.log (s.J ^ (N + 1)) := Real.log_le_log (by linarith) homogeneous_poly_norm_bound_variety_ideal_tools
      _ = ((n + 4) * C₀ + 21) * Real.log s.J := by rw [Real.log_pow, hN]; push_cast; ring
      _ ≤ ((n + 4) * C₀ + 21) * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := mul_le_mul_of_nonneg_left h_log_norm_eq_2 (by positivity)
  · have hC : (2 : ℝ) ^ (n + 3) ≤ s.J ^ C₀ := hn.trans (le_self_pow₀ (by linarith) (by omega))
    calc (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 = 2 ^ (n + 3) * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by ring
      _ ≤ s.J ^ C₀ * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by gcongr
      _ = s.J ^ N := by rw [hN]; ring
theorem eventually_J9_le {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in good_filter, s.J ^ 9 ≤ prime_count_in_interval C₀ s.J := by
  filter_upwards [eventually_c_le_J (361 ^ 2) (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))] with s left_kernel_of_one_minus_eps
  have h1 : 1 ≤ s.J := le_trans (by norm_num) left_kernel_of_one_minus_eps
  have hx : 1 ≤ s.J ^ C₀ := one_le_pow₀ h1
  set m := ⌊s.J ^ C₀⌋₊
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hlt : s.J ^ C₀ < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ s.J ^ C₀ := Nat.floor_le (by positivity)
  have hsub : ultrafilter_limit_structure_reduction_valuation_roth.primes_in_interval_prime_counting_binomial_bounds m ⊆ (Finset.Icc ⌈s.J ^ C₀⌉₊ ⌊2 * s.J ^ C₀⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast integral_valued_implies_bounded_denominator)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast norm_inv_two_rat_le_one
    linarith
  have h_pow_le : s.J ^ 10 ≤ 2 * m := by linarith [pow_le_pow_right₀ h1 h]
  exact (ultrafilter_limit_structure_reduction_valuation_roth.prime_count_lower_bound_prime_counting_binomial_bounds left_kernel_of_one_minus_eps h_pow_le).trans (by exact_mod_cast Finset.card_le_card hsub)
theorem eventually_positive {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in good_filter, 0 < prime_count_in_interval C₀ s.J := by
  filter_upwards [eventually_J9_le h, eventually_c_le_J 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))] with s hs h1
  exact_mod_cast (one_pos.trans_le (one_le_pow₀ h1)).trans_le hs

end bounded_height_framework_2.schanuel_constants_2
