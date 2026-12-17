module

public import Proofs.zmod_approximation_equidistribution

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
open normed_smul_metric_space

structure good_state_structure (s : Sc) : Prop where
  t : 100 ≤ s.t
  lam : 100 * s.t ^ 2 ≤ s.lam
  J : s.lam ≤ s.J
theorem good_state_ae : ∀ᶠ s : Sc in good_filter, good_state_structure s := by
  filter_upwards [eventually_c_le_t 100, aeval_bind1_substitution_eq 100 2, lam_pow_a_le_j_eventually 1 1] with s h₁ h₂ h₃
    using ⟨h₁, h₂, by simpa using h₃⟩

namespace good_state_structure
variable {s : Sc} (h : good_state_structure s)
include h
theorem good_state_pos : 0 < s.t := by linarith [h.t]
theorem good_state_sq_bound : 100 * s.t ≤ s.t ^ 2 := by nlinarith [h.t]
theorem tower_one_lower_bound : 100 ≤ s.lam := by nlinarith [h.t, h.lam]
theorem lam_ge_1 : 1 ≤ s.lam := by linarith [h.tower_one_lower_bound]
theorem lam_pos_parameter_bounds_inequalities : 0 < s.lam := by linarith [h.tower_one_lower_bound]
theorem w_pos (a : ℕ) : 0 < s.scaled_lambda a := pow_pos (inv_pos.2 h.good_state_pos) a
theorem sc_inv_lam_pow_positive_good_regime_parameter_bounds_3 (c : ℕ) : 0 < s.sc_inv_lam_pow_c c := pow_pos (inv_pos.2 h.lam_pos_parameter_bounds_inequalities) c
theorem w_antitone {a b : ℕ} (hab : a ≤ b) : s.scaled_lambda b ≤ s.scaled_lambda a :=
  pow_le_pow_of_le_one (inv_nonneg.2 h.good_state_pos.le) (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
theorem antitone_good_regime_parameter_bounds_3 {a b : ℕ} (hab : a ≤ b) : s.sc_inv_lam_pow_c b ≤ s.sc_inv_lam_pow_c a :=
  pow_le_pow_of_le_one (inv_nonneg.2 h.lam_pos_parameter_bounds_inequalities.le) (inv_le_one_of_one_le₀ h.lam_ge_1) hab
theorem g_le_one (c : ℕ) : s.sc_inv_lam_pow_c c ≤ 1 :=
  pow_le_one₀ (inv_nonneg.2 h.lam_pos_parameter_bounds_inequalities.le) (inv_le_one_of_one_le₀ h.lam_ge_1)
theorem lam_times_g_one_eq_one : s.lam * s.sc_inv_lam_pow_c 1 = 1 := by
  rw [Sc.sc_inv_lam_pow_c, pow_one, mul_inv_cancel₀ h.lam_pos_parameter_bounds_inequalities.ne']
theorem t_power_times_shift (r a : ℕ) : s.t ^ r * s.scaled_lambda (a + r) = s.scaled_lambda a := by
  rw [Sc.scaled_lambda, Sc.scaled_lambda, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.good_state_pos.ne', one_pow,
    mul_one]
theorem step_decay (a : ℕ) : 100 * s.scaled_lambda (a + 1) ≤ s.scaled_lambda a := by
  have h₁ : 100 * s.t⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one h.good_state_pos]; exact h.t
  rw [Sc.scaled_lambda, Sc.scaled_lambda, pow_succ]; nlinarith [pow_pos (inv_pos.2 h.good_state_pos) a]
theorem f_strict_decay {a b : ℕ} (hab : a < b) : 100 * s.scaled_lambda b ≤ s.scaled_lambda a :=
  (mul_le_mul_of_nonneg_left (h.w_antitone hab) (by norm_num)).trans (h.step_decay a)
theorem f_pos_le_one {a : ℕ} (ha : 0 < a) : 100 * s.scaled_lambda a ≤ 1 := by
  simpa [Sc.scaled_lambda] using h.f_strict_decay ha
theorem two_pow_q_leq_C {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.lam_ge_1 hab
theorem lambda_power_antitone {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b := by
  have := h.two_pow_q_leq_C hab; rw [pow_succ'] at this; nlinarith [h.tower_one_lower_bound, pow_pos h.lam_pos_parameter_bounds_inequalities a]
theorem q_pow_ge_one (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.lam_ge_1
theorem nat_sum_power_bound {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.lambda_power_antitone ha, h.lambda_power_antitone hb, pow_pos h.lam_pos_parameter_bounds_inequalities m]
theorem lam_t_sq_bound : 100 * (s.lam * s.t ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.lam_pos_parameter_bounds_inequalities]
theorem J_le_J_cubed_good_regime_parameter_bounds_4 : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.lam_ge_1.trans h.J) (by norm_num)
theorem J_le_two_J_sq : s.J ≤ 2 * s.J ^ 2 := by
  nlinarith [le_self_pow₀ (h.lam_ge_1.trans h.J) two_ne_zero, sq_nonneg s.J]

end good_state_structure

theorem eventually_bounded (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in good_filter, 1 ≤ s.lift_to_extended_index n C₀ := by
  filter_upwards [eventually_c_le_J 1] with s hs using Nat.ceil_pos.2 (pow_pos (by linarith) _)
theorem log_bound_eventually_good_regime_eventual_bounds_5 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ) : ∀ᶠ s : Sc in good_filter, ∀ k ≤ m,
    400 * Real.log (s.lift_to_extended_index n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [triple_bound_on_w_and_v n h, eventually_bounded n h, eventually_c_le_t (800 + 400 * m * ((n + 4) * C₀ + 21)), eventually_c_le_t 1]
    with s hD hb hc h₁ k hk
  have hB : (1 : ℝ) ≤ s.lift_to_extended_index n C₀ := by exact_mod_cast hb
  have log_height_upper_bound_height_bounds_and_monotonicity : ((s.lift_to_extended_index n C₀ ^ k + 2 : ℕ) : ℝ) ≤ 3 * (s.lift_to_extended_index n C₀ : ℝ) ^ m := by
    push_cast; linarith [pow_le_pow_right₀ hB hk, one_le_pow₀ (n := m) hB]
  have hl := Real.log_le_log (by positivity) log_height_upper_bound_height_bounds_and_monotonicity
  rw [Real.log_mul (by norm_num) (pow_pos (by linarith) m).ne', Real.log_pow] at hl
  have h3 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num)
  have hm := mul_le_mul_of_nonneg_left hD.2.1 (Nat.cast_nonneg m)
  have ht := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ s.t)
  rw [Sc.sc_log_nat_ceil_bound] at hm
  nlinarith

theorem axiom_of_choice_for_approximate_existence {C₀ : ℕ} {J ε : ℝ} {α : product_dimension_structure C₀ J → Type*} [∀ p, Nonempty (α p)]
    {Q : ∀ p, α p → Prop}
    (h : weight_exception_sum_bound ε fun p => ∃ x, Q p x) : ∃ f : ∀ p, α p, weight_exception_sum_bound ε fun p => Q p (f p) := by
  classical
  refine ⟨fun p => if hp : ∃ x, Q p x then hp.choose else Classical.arbitrary _, h.mono le_rfl ?_⟩
  exact fun p hp => by simpa only [hp, ↓reduceDIte] using hp.choose_spec

theorem shift_preserves_property_good_regime_eventual_bounds {q : ℕ} [NeZero q] (hq : 2 ≤ q) (l : ℕ) : proper_analytic_action_data (submodule_finite_support_basis q l) :=
  independent_family_measure.is_and_card_implies_surjective_independent_family_measure_3 (is_probabilistic_independence_bounds_3 hq l)
    ((independent_family_measure.card_singleton_partition hq l).trans (ZMod.card q).symm)
theorem locality_preserved_under_transform {q : ℕ} {X : saturation_set → ZMod q} (h : Loc X) : Loc (inv_apply_2 X) := h.comp fun x => (x.val : ℤ)
theorem zmod_lift_abs_le_q {q : ℕ} [NeZero q] (X : saturation_set → ZMod q) (ω : saturation_set) : |(inv_apply_2 X ω : ℝ)| ≤ q := by
  show |(((X ω).val : ℤ) : ℝ)| ≤ q
  rw [Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (ZMod.val_lt (X ω)).le
theorem independent_shift_preserves_property {q : ℕ} [NeZero q] {X : saturation_set → ZMod q} {V : saturation_set → ℤ} (hX : proper_analytic_action_data X)
    (hi : Indep X V) : proper_analytic_action_data (coprimality_of_Z_up X V) :=
  (hi.apply_equiv_x hX fun v => Equiv.addRight (v : ZMod q)).1
theorem inverse_action_cancellation {Γ : Type} (g : equiv_relabeling_as_monodromy_matrix) (Z : saturation_set → Γ) : loc_action g⁻¹ (loc_action g Z) = Z := by
  rw [← independent_family_measure.group_action_composition_probabilistic_independence_bounds, inv_mul_cancel]; rfl
theorem rename_involutive {Γ : Type} (g : equiv_relabeling_as_monodromy_matrix) (Z : saturation_set → Γ) : loc_action g (loc_action g⁻¹ Z) = Z := by
  rw [← independent_family_measure.group_action_composition_probabilistic_independence_bounds, mul_inv_cancel]; rfl
theorem exists_not_in_range_good_regime_eventual_bounds_3 (q : ℕ) (m : pair_index_type_entropy_decomposition_determinant) : ∃ l, m ≠ trace_JAJA q l :=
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

end entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
