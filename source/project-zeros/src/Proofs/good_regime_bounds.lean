module

public import Proofs.zmod_approximation_equidistribution

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_data_field_galois_approximation
open normed_smul_metric_space

structure good_regime_structure (s : Sc) : Prop where
  t : 100 ≤ s.t
  lam : 100 * s.t ^ 2 ≤ s.lam
  J : s.lam ≤ s.J
theorem eventually_property_good_regime_eventual_bounds_5 : ∀ᶠ s : Sc in filter_at_infinity, good_regime_structure s := by
  filter_upwards [t_eventually_ge_const 100, lam_dominates_const_times_t_pow 100 2, J_dominates_const_times_lam_pow 1 1] with s h₁ h₂ h₃
    using ⟨h₁, h₂, by simpa using h₃⟩

namespace good_regime_structure
variable {s : Sc} (h : good_regime_structure s)
include h
theorem good_regime_t_positive : 0 < s.t := by linarith [h.t]
theorem good_regime_t_squared_bound : 100 * s.t ≤ s.t ^ 2 := by nlinarith [h.t]
theorem lambda_at_least_100 : 100 ≤ s.lam := by nlinarith [h.t, h.lam]
theorem one_le_of_nonzero_T : 1 ≤ s.lam := by linarith [h.lambda_at_least_100]
theorem lam_is_positive : 0 < s.lam := by linarith [h.lambda_at_least_100]
theorem scaled_lambda_positive (a : ℕ) : 0 < s.sc_inv_t_pow_a a := pow_pos (inv_pos.2 h.good_regime_t_positive) a
theorem sc_inv_lam_pow_positive_good_regime_parameter_bounds_2 (c : ℕ) : 0 < s.sc_inv_lam_pow_c c := pow_pos (inv_pos.2 h.lam_is_positive) c
theorem antitone_good_regime_parameter_bounds_2 {a b : ℕ} (hab : a ≤ b) : s.sc_inv_t_pow_a b ≤ s.sc_inv_t_pow_a a :=
  pow_le_pow_of_le_one (inv_nonneg.2 h.good_regime_t_positive.le) (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
theorem antitone_good_regime_parameter_bounds_3 {a b : ℕ} (hab : a ≤ b) : s.sc_inv_lam_pow_c b ≤ s.sc_inv_lam_pow_c a :=
  pow_le_pow_of_le_one (inv_nonneg.2 h.lam_is_positive.le) (inv_le_one_of_one_le₀ h.one_le_of_nonzero_T) hab
theorem bounded_by_one_good_regime_parameter_bounds_3 (c : ℕ) : s.sc_inv_lam_pow_c c ≤ 1 :=
  pow_le_one₀ (inv_nonneg.2 h.lam_is_positive.le) (inv_le_one_of_one_le₀ h.one_le_of_nonzero_T)
theorem lambda_times_one_eq_one : s.lam * s.sc_inv_lam_pow_c 1 = 1 := by
  rw [Sc.sc_inv_lam_pow_c, pow_one, mul_inv_cancel₀ h.lam_is_positive.ne']
theorem t_power_times_shift (r a : ℕ) : s.t ^ r * s.sc_inv_t_pow_a (a + r) = s.sc_inv_t_pow_a a := by
  rw [Sc.sc_inv_t_pow_a, Sc.sc_inv_t_pow_a, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.good_regime_t_positive.ne', one_pow,
    mul_one]
theorem step_decay (a : ℕ) : 100 * s.sc_inv_t_pow_a (a + 1) ≤ s.sc_inv_t_pow_a a := by
  have h₁ : 100 * s.t⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one h.good_regime_t_positive]; exact h.t
  rw [Sc.sc_inv_t_pow_a, Sc.sc_inv_t_pow_a, pow_succ]; nlinarith [pow_pos (inv_pos.2 h.good_regime_t_positive) a]
theorem strict_decay_good_regime_parameter_bounds_3 {a b : ℕ} (hab : a < b) : 100 * s.sc_inv_t_pow_a b ≤ s.sc_inv_t_pow_a a :=
  (mul_le_mul_of_nonneg_left (h.antitone_good_regime_parameter_bounds_2 hab) (by norm_num)).trans (h.step_decay a)
theorem positive_index_bound {a : ℕ} (ha : 0 < a) : 100 * s.sc_inv_t_pow_a a ≤ 1 := by
  simpa [Sc.sc_inv_t_pow_a] using h.strict_decay_good_regime_parameter_bounds_3 ha
theorem two_pow_q_leq_C {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.one_le_of_nonzero_T hab
theorem lambda_power_antitone {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b := by
  have := h.two_pow_q_leq_C hab; rw [pow_succ'] at this; nlinarith [h.lambda_at_least_100, pow_pos h.lam_is_positive a]
theorem lam_pow_at_least_one (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.one_le_of_nonzero_T
theorem sum_lambda_powers_bounded {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.lambda_power_antitone ha, h.lambda_power_antitone hb, pow_pos h.lam_is_positive m]
theorem lam_t_sq_bound : 100 * (s.lam * s.t ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.lam_is_positive]
theorem J_le_J_cubed_good_regime_parameter_bounds_4 : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.one_le_of_nonzero_T.trans h.J) (by norm_num)
theorem J_le_two_J_squared_good_regime_parameter_bounds_3 : s.J ≤ 2 * s.J ^ 2 := by
  nlinarith [le_self_pow₀ (h.one_le_of_nonzero_T.trans h.J) two_ne_zero, sq_nonneg s.J]

end good_regime_structure

theorem eventually_bounded (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in filter_at_infinity, 1 ≤ s.pred_B n C₀ := by
  filter_upwards [J_eventually_ge_const 1] with s hs using Nat.ceil_pos.2 (pow_pos (by linarith) _)
theorem log_bound_eventually_good_regime_eventual_bounds_5 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ) : ∀ᶠ s : Sc in filter_at_infinity, ∀ k ≤ m,
    400 * Real.log (s.pred_B n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [eventually_bounded_quantities n h, eventually_bounded n h, t_eventually_ge_const (800 + 400 * m * ((n + 4) * C₀ + 21)), t_eventually_ge_const 1]
    with s hD hb hc h₁ k hk
  have hB : (1 : ℝ) ≤ s.pred_B n C₀ := by exact_mod_cast hb
  have log_height_upper_bound_height_bounds_and_monotonicity : ((s.pred_B n C₀ ^ k + 2 : ℕ) : ℝ) ≤ 3 * (s.pred_B n C₀ : ℝ) ^ m := by
    push_cast; linarith [pow_le_pow_right₀ hB hk, one_le_pow₀ (n := m) hB]
  have hl := Real.log_le_log (by positivity) log_height_upper_bound_height_bounds_and_monotonicity
  rw [Real.log_mul (by norm_num) (pow_pos (by linarith) m).ne', Real.log_pow] at hl
  have h3 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num)
  have hm := mul_le_mul_of_nonneg_left hD.2.1 (Nat.cast_nonneg m)
  have ht := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ s.t)
  rw [Sc.sc_log_nat_ceil_bound] at hm
  nlinarith

theorem axiom_of_choice_for_approximate_existence {C₀ : ℕ} {J ε : ℝ} {α : divisibility_constraints_full C₀ J → Type*} [∀ p, Nonempty (α p)]
    {Q : ∀ p, α p → Prop}
    (h : weight_exception_sum_bound ε fun p => ∃ x, Q p x) : ∃ f : ∀ p, α p, weight_exception_sum_bound ε fun p => Q p (f p) := by
  classical
  refine ⟨fun p => if hp : ∃ x, Q p x then hp.choose else Classical.arbitrary _, h.mono le_rfl ?_⟩
  exact fun p hp => by simpa only [hp, ↓reduceDIte] using hp.choose_spec

theorem shift_preserves_property_good_regime_eventual_bounds {q : ℕ} [NeZero q] (hq : 2 ≤ q) (l : ℕ) : uniform_random_variable (crt_push_filter q l) :=
  independent_family_measure.is_and_card_implies_surjective_independent_family_measure_3 (is_probabilistic_independence_bounds_3 hq l)
    ((independent_family_measure.card_singleton_partition hq l).trans (ZMod.card q).symm)
theorem locality_preserved_under_transform {q : ℕ} {X : product_finite_type → ZMod q} (h : Loc X) : Loc (lift_vec_to_O X) := h.comp fun x => (x.val : ℤ)
theorem zmod_lift_abs_le_q {q : ℕ} [NeZero q] (X : product_finite_type → ZMod q) (ω : product_finite_type) : |(lift_vec_to_O X ω : ℝ)| ≤ q := by
  show |(((X ω).val : ℤ) : ℝ)| ≤ q
  rw [Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (ZMod.val_lt (X ω)).le
theorem independent_shift_preserves_property {q : ℕ} [NeZero q] {X : product_finite_type → ZMod q} {V : product_finite_type → ℤ} (hX : uniform_random_variable X)
    (hi : Indep X V) : uniform_random_variable (shift_label X V) :=
  (hi.rel_update hX fun v => Equiv.addRight (v : ZMod q)).1
theorem group_action_cancel {Γ : Type} (g : equiv_relabeling_as_monodromy_matrix) (Z : product_finite_type → Γ) : loc_action g⁻¹ (loc_action g Z) = Z := by
  rw [← independent_family_measure.rename_mul, inv_mul_cancel]; rfl
theorem rename_involutive {Γ : Type} (g : equiv_relabeling_as_monodromy_matrix) (Z : product_finite_type → Γ) : loc_action g (loc_action g⁻¹ Z) = Z := by
  rw [← independent_family_measure.rename_mul, mul_inv_cancel]; rfl
theorem exists_not_in_range_good_regime_eventual_bounds_3 (q : ℕ) (m : pair_index_type_entropy_decomposition_determinant) : ∃ l, m ≠ index_split q l :=
  ⟨m.2 + 1, fun e => Nat.succ_ne_self m.2 (congrArg Prod.snd e).symm⟩

theorem potential_decrease_lemma {Y : Type*} {St : ℕ → Y → Prop} {good_function_structure_probabilistic_independence_bounds : Y → Prop} {N : Y → ℝ}
    {M : ℕ} {κ N₀ : ℝ}
    (hκ : 0 ≤ κ) (hN : ∀ y, 0 ≤ N y) (hM : N₀ < M * κ) (start : ∃ y, St 0 y ∧ N y ≤ N₀)
    (step : ∀ i < M, ∀ y, St i y → N y ≤ N₀ → good_function_structure_probabilistic_independence_bounds y ∨ ∃ y', St (i + 1) y' ∧ N y' ≤ N y - κ) :
    ∃ i < M, ∃ y, St i y ∧ good_function_structure_probabilistic_independence_bounds y := by
  by_contra hno
  push Not at hno
  have key : ∀ i ≤ M, ∃ y, St i y ∧ N y ≤ N₀ - i * κ := by
    intro i
    induction i with
    | zero => intro _; obtain ⟨y, hy, hy'⟩ := start; exact ⟨y, hy, by simpa using hy'⟩
    | succ i ih =>
      intro hi
      obtain ⟨y, hy, hy'⟩ := ih (Nat.le_of_succ_le hi)
      rcases step i hi y hy (by nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
        with hg | ⟨y', hy₂, common_multiple⟩
      · exact absurd hg (hno i hi y hy)
      · exact ⟨y', hy₂, by push_cast; linarith⟩
  obtain ⟨y, -, hy⟩ := key M le_rfl
  linarith [hN y]

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_data_field_galois_approximation
