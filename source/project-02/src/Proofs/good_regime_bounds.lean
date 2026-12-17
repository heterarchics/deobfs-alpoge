module

public import Proofs.local_approximation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
open normed_smul_metric_space

structure tree_data_validity (s : Sc) : Prop where
  t : 100 ≤ s.t
  lam : 100 * s.t ^ 2 ≤ s.lam
  J : s.lam ≤ s.J
theorem good_state_ae : ∀ᶠ s : Sc in good_filter, tree_data_validity s := by
  filter_upwards [eventually_c_le_t 100, lam_dominates_poly_in_t 100 2, eventually_t_le_lam_le_J] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩

namespace tree_data_validity
variable {s : Sc} (h : tree_data_validity s)
include h
theorem good_state_pos : 0 < s.t := by linarith [h.t]
theorem good_state_sq_bound : 100 * s.t ≤ s.t ^ 2 := by nlinarith [h.t]
theorem sigma_tendsto_at_top : 100 ≤ s.lam := by nlinarith [h.t, h.lam, h.good_state_sq_bound]
theorem lam_ge_1 : 1 ≤ s.lam := by linarith [h.sigma_tendsto_at_top]
theorem lam_pos_parameter_bounds_inequalities : 0 < s.lam := by linarith [h.sigma_tendsto_at_top]
theorem w_pos (a : ℕ) : 0 < s.scaled_lambda a := pow_pos (inv_pos.2 h.good_state_pos) a
theorem sc_inv_lam_pow_positive_good_regime_parameter_bounds_3 (c : ℕ) : 0 < s.sc_inv_lam_pow_c c := pow_pos (inv_pos.2 h.lam_pos_parameter_bounds_inequalities) c
theorem w_antitone {a b : ℕ} (hab : a ≤ b) : s.scaled_lambda b ≤ s.scaled_lambda a :=
  pow_le_pow_of_le_one (inv_pos.2 h.good_state_pos).le (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
theorem sc_inv_lam_pow_antitone_good_regime_parameter_bounds_3 {a b : ℕ} (hab : a ≤ b) : s.sc_inv_lam_pow_c b ≤ s.sc_inv_lam_pow_c a :=
  pow_le_pow_of_le_one (inv_pos.2 h.lam_pos_parameter_bounds_inequalities).le (inv_le_one_of_one_le₀ h.lam_ge_1) hab
theorem g_le_one (c : ℕ) : s.sc_inv_lam_pow_c c ≤ 1 := h.sc_inv_lam_pow_antitone_good_regime_parameter_bounds_3 (Nat.zero_le c)
theorem lam_times_g_one_eq_one : s.lam * s.sc_inv_lam_pow_c 1 = 1 := by rw [Sc.sc_inv_lam_pow_c, pow_one, mul_inv_cancel₀ h.lam_pos_parameter_bounds_inequalities.ne']
theorem t_pow_times_shift (r a : ℕ) : s.t ^ r * s.scaled_lambda (a + r) = s.scaled_lambda a := by
  rw [Sc.scaled_lambda, Sc.scaled_lambda, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.good_state_pos.ne', one_pow, mul_one]
theorem succ_bound (a : ℕ) : 100 * s.scaled_lambda (a + 1) ≤ s.scaled_lambda a := by
  rw [← h.t_pow_times_shift 1 a, pow_one]
  exact mul_le_mul_of_nonneg_right h.t (h.w_pos _).le
theorem f_strict_decay {a b : ℕ} (hab : a < b) : 100 * s.scaled_lambda b ≤ s.scaled_lambda a :=
  le_trans (mul_le_mul_of_nonneg_left (h.w_antitone hab) (by norm_num)) (h.succ_bound a)
theorem pos_bounded {a : ℕ} (ha : 0 < a) : 100 * s.scaled_lambda a ≤ 1 := h.f_strict_decay ha
theorem two_pow_q_le_C {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.lam_ge_1 hab
theorem lam_pow_strict_growth_good_regime_parameter_bounds_3 {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b :=
  calc 100 * s.lam ^ a ≤ s.lam * s.lam ^ a := mul_le_mul_of_nonneg_right h.sigma_tendsto_at_top (pow_pos h.lam_pos_parameter_bounds_inequalities a).le
    _ = s.lam ^ (a + 1) := (pow_succ' _ _).symm
    _ ≤ s.lam ^ b := h.two_pow_q_le_C hab
theorem q_pow_ge_one (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.lam_ge_1
theorem nat_sum_power_bound {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.lam_pow_strict_growth_good_regime_parameter_bounds_3 ha, h.lam_pow_strict_growth_good_regime_parameter_bounds_3 hb, h.q_pow_ge_one m]
theorem lam_t_sq_bound : 100 * (s.lam * s.t ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.lam_pos_parameter_bounds_inequalities]
theorem J_le_J_cubed_good_regime_parameter_bounds_3 : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.lam_ge_1.trans h.J) three_ne_zero
theorem J_le_two_J_sq : s.J ≤ 2 * s.J ^ 2 := by nlinarith [h.J, h.lam_ge_1]
end tree_data_validity

theorem log_bound_eventually_good_regime_eventual_bounds_4 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ) : ∀ᶠ s : Sc in good_filter, ∀ k ≤ m,
    400 * Real.log (s.lift_to_extended_index n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [triple_bound_on_w_and_v n h, eventually_c_le_t (400 * ((m + 1) * ((n + 4) * C₀ + 21))), eventually_c_le_t 1] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.lift_to_extended_index n C₀ := by
    have := Real.log_le_self (x := s.lift_to_extended_index n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.restricted_involution_structure at this
    linarith
  have house_pow_le_pow_house : (1 : ℝ) ≤ s.lift_to_extended_index n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.lift_to_extended_index n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.lift_to_extended_index n C₀ ^ (m + 1) :=
    calc ((s.lift_to_extended_index n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.lift_to_extended_index n C₀ * s.lift_to_extended_index n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.lift_to_extended_index n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀       (by linarith) (by omega)
  calc 400 * Real.log (s.lift_to_extended_index n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.restricted_involution_structure n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.restricted_involution_structure
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * s.t)) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * s.t := by ring
    _ ≤ s.t ^ 2 := by rw [sq]; gcongr
theorem prime_power_bound_eventually (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in good_filter, 1 ≤ s.lift_to_extended_index n C₀ := by
  filter_upwards [triple_bound_on_w_and_v n h, eventually_c_le_t 1] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.restricted_involution_structure, h0, Nat.cast_zero, Real.log_zero] at this
  linarith

theorem axiom_of_choice_for_frequent_property {C₀ : ℕ} {J ε : ℝ} {α : divisibility_constraints_full C₀ J → Type*} [∀ p, Nonempty (α p)] {Q : ∀ p, α p → Prop}
    (h : almost_every_def ε fun p => ∃ x, Q p x) : ∃ f : ∀ p, α p, almost_every_def ε fun p => Q p (f p) :=
  ⟨fun p => Classical.epsilon (Q p), h.mono le_rfl fun _ hp => Classical.epsilon_spec hp⟩

theorem construction_satisfies_property_good_regime_eventual_bounds {q : ℕ} [NeZero q] (hq : 2 ≤ q) (l : ℕ) : uniform_random_variable (mv_polynomial_var_image q l) :=
  (well_behaved_via_embedding hq (σ := Unit) ⟨fun _ => l, fun _ _ _ => rfl⟩).comp (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.funUnique Unit _))
theorem locality_preserved_under_transform {q : ℕ} {X : product_finite_type → ZMod q} (h : Loc X) : Loc (zmod_to_int_lift X) := h.comp fun x => (x.val : ℤ)
theorem int_lift_abs_le_q {q : ℕ} [NeZero q] (X : product_finite_type → ZMod q) (ω : product_finite_type) : |(zmod_to_int_lift X ω : ℝ)| ≤ q := by
  rw [zmod_to_int_lift, Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (ZMod.val_lt _).le
theorem property_preserved_under_combination {q : ℕ} [NeZero q] {X : product_finite_type → ZMod q} {V : product_finite_type → ℤ} (hX : uniform_random_variable X) (hi : Indep X V) : uniform_random_variable (shift_label X V) :=
  (Indep.shear_map hX hi fun v => Equiv.addRight (v : ZMod q)).1
theorem action_inv_cancel {Γ : Type} (g : equiv_relabeling_as_monodromy_matrix) (Z : product_finite_type → Γ) : loc_rename g⁻¹ (loc_rename g Z) = Z :=
  funext fun ω => congrArg Z (g.1.symm_apply_apply ω)
theorem rename_inv {Γ : Type} (g : equiv_relabeling_as_monodromy_matrix) (Z : product_finite_type → Γ) : loc_rename g (loc_rename g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)
theorem exists_not_in_range_good_regime_eventual_bounds_2 (q : ℕ) (m : pair_index_type_entropy_decomposition_determinant) : ∃ l, m ≠ index_shift_fn q l :=
  (index_not_in_finite_set q {m}).imp fun _ h e => h (Finset.mem_singleton.2 e.symm)

theorem potential_function_termination {Y : Type*} {St : ℕ → Y → Prop} {good_function_structure_probabilistic_independence_bounds : Y → Prop} {N : Y → ℝ} {M : ℕ} {κ N₀ : ℝ}
    (hκ : 0 ≤ κ) (hN : ∀ y, 0 ≤ N y) (hM : N₀ < M * κ) (start : ∃ y, St 0 y ∧ N y ≤ N₀)
    (step : ∀ i < M, ∀ y, St i y → N y ≤ N₀ → good_function_structure_probabilistic_independence_bounds y ∨ ∃ y', St (i + 1) y' ∧ N y' ≤ N y - κ) :
    ∃ i < M, ∃ y, St i y ∧ good_function_structure_probabilistic_independence_bounds y := by
  by_contra none
  have h_degree_bound_35 : ∀ i ≤ M, ∃ y, St i y ∧ N y ≤ N₀ - i * κ := by
    intro i hi
    induction i with
    | zero => simpa using start
    | succ i ih =>
      obtain ⟨y, hy, ih_result_3⟩ := ih (by omega)
      have : 0 ≤ (i : ℝ) * κ := by positivity
      rcases step i hi y hy (by linarith) with good | ⟨y', hy', hN'⟩
      · exact absurd ⟨i, hi, y, hy, good⟩ none
      · exact ⟨y', hy', by push_cast; linarith⟩
  obtain ⟨y, -, hy⟩ := h_degree_bound_35 M le_rfl
  linarith [hN y]

end entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
