import Proofs.lift_induction_assembly
import Proofs.tower_function_bounds

namespace bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.E bounded_height_framework.E.hydra_growth_complexity_bounds diophantine_approximation_height_bounds

theorem iterate_ack_bound_algebraic_independence_bounding (m n b : ℕ) : (ack m)^[n] b ≤ ack (m + 1) (n + b) := by
  induction n with
  | zero => simpa using (lt_ack_right _ _).le
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.add_right_comm, ack_succ_succ]
    exact ack_mono_right m ih

theorem ack_lower_bound_exp {m : ℕ} (hm : 3 ≤ m) (x : ℕ) : 8 * 2 ^ x ≤ ack m x + 3 := by
  have h := ack_mono_left x hm
  have h₀ : 0 < 2 ^ x := Nat.two_pow_pos x
  simp only [ack_three, pow_add] at h
  omega

theorem iterate_bound_for_dominated_function {G : ℕ → ℕ} {m : ℕ} (hm : 4 ≤ m) (hG : ∀ b, G b ≤ (ack m)^[5] b) (b : ℕ) :
    iterated_99_composition G b ≤ (ack (m + 1))^[5] b := by
  have iter : ∀ n, G^[n] b ≤ ack (m + 1) (5 * n + b) := fun n => by
    refine le_trans (((ack_mono_right m).iterate 5).le_iterate_of_le hG n b) ?_
    rw [← Function.iterate_mul]
    exact iterate_ack_bound_algebraic_independence_bounding m _ b
  have mono := ack_mono_right (m + 1)
  have h₁ : b + 6 ≤ ack (m + 1) b := by have := add_add_one_le_ack (m + 1) b; omega
  have h₂ : 5 * 99 + b ≤ ack (m + 1) (ack (m + 1) b) := by
    have h₃ := ack_lower_bound_exp (m := m + 1) (by omega) (b + 6)
    have h₄ : b < 2 ^ b := Nat.lt_two_pow_self
    have h₅ := mono h₁
    rw [pow_add] at h₃
    omega
  have h₆ := (iter 99).trans (mono h₂)
  have h₇ : b ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) b)) :=
    le_trans (by omega) (lt_ack_right (m + 1) (ack (m + 1) (ack (m + 1) b))).le
  refine (iter _).trans (mono ?_)
  change _ ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) (ack (m + 1) b)))
  generalize ack (m + 1) (ack (m + 1) (ack (m + 1) b)) = M at h₆ h₇ ⊢
  have h₈ := ack_lower_bound_exp (m := m + 1) (by omega) M
  have h₉ : M < 2 ^ M := Nat.lt_two_pow_self
  omega

theorem iterate_iterate_ack_bound {G : ℕ → ℕ} (hG : ∀ b, G b ≤ (ack 4)^[5] b) (i b : ℕ) : iterated_99_composition^[i] G b ≤ (ack (4 + i))^[5] b := by
  induction i generalizing b with
  | zero => exact hG b
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact iterate_bound_for_dominated_function (by omega) ih b

theorem helper_function_bounded_by_ack4 (h y : ℕ) : is_scalar_tower_map h y ≤ ack 4 (h + y) := by
  refine le_trans ?_ (iterate_ack_bound_algebraic_independence_bounding 3 h y)
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply', is_scalar_tower_map]
    have h₁ := ack_lower_bound_exp le_rfl (is_scalar_tower_map h y)
    have h₂ := ack_mono_right 3 ih
    have h₃ := Nat.two_pow_pos (is_scalar_tower_map h y)
    omega

theorem goodstein_like_bound_at_tower_function (k : ℕ) : equiv_structure 6 (k + 20) 170 (tower_bound_function_algebraic_independence_bounding e_base_sequence combined_degree_bound_bounded_height_framework k) := by
  have hy : 20 ≤ k + 20 := by omega
  have small : ∀ {h j : ℕ}, j ≤ k + 2 → equiv_structure h (k + 20) 0 j := fun hj =>
    tower_bound_of_single_exp (le_trans (by omega) (Nat.lt_two_pow_self (n := k + 20 + 0)).le)
  have term : ∀ j ∈ Finset.range (k + 1), (e_base_sequence (combined_degree_bound_bounded_height_framework j) + 1) * (combined_degree_bound_bounded_height_framework j + 1) ≤ 2 ^ 2 ^ is_scalar_tower_map 6 (k + 20 + 164) := by
    intro j hj
    have hs : equiv_structure 0 (k + 20) 30 (combined_degree_bound_bounded_height_framework j) := base_bound hy (small (by have := Finset.mem_range.1 hj; omega))
    have hB := (bound_tower_function_bounds_4 (le_add_right hy) hs.shift_y).shift_y_back
    exact ((hB.add (small (by omega))).mul (hs.up.up.up.up.up.up.add (small (by omega)))).mono (by decide)
  have hsum := Finset.sum_le_card_nsmul _ _ _ term
  rw [Finset.card_range, smul_eq_mul] at hsum
  have H_product_rule : equiv_structure 6 (k + 20) _ _ := ((small (by omega : k + 1 ≤ k + 2)).mul
    (show equiv_structure 6 (k + 20) 164 (2 ^ 2 ^ is_scalar_tower_map 6 (k + 20 + 164)) from le_rfl)).Le_antitone hsum
  exact ((((small le_rfl).pow_step (small (h := 5) le_rfl))).add H_product_rule).mono (by decide)

theorem tower_bound_bounded_by_iterated_ack4 (k : ℕ) : tower_bound_function_algebraic_independence_bounding e_base_sequence combined_degree_bound_bounded_height_framework k ≤ (ack 4)^[5] k := by
  refine le_trans (goodstein_like_bound_at_tower_function k) (le_trans (helper_function_bounded_by_ack4 8 (k + 20 + 170)) ?_)
  rw [Function.iterate_succ_apply']
  refine ack_mono_right 4 ?_
  have h₁ : k + 5 ≤ ack 4 k := by have := add_add_one_le_ack 4 k; omega
  have h₂ := ack_lower_bound_exp (m := 4) (by omega) (k + 5)
  have h₃ : k < 2 ^ k := Nat.lt_two_pow_self
  have h₄ := ack_mono_right 4 h₁
  have h₅ := lt_ack_right 4 (ack 4 (ack 4 k))
  have h₆ := lt_ack_right 4 (ack 4 (ack 4 (ack 4 k)))
  rw [pow_add] at h₂
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  omega

theorem iterated_tower_bound_by_ack12 (g : ℕ) : iterated_tower_bound_algebraic_independence_bounding e_base_sequence combined_degree_bound_bounded_height_framework g ≤ ack 12 (g + 5) := by
  rw [Nat.add_comm]
  exact (iterate_iterate_ack_bound tower_bound_bounded_by_iterated_ack4 7 g).trans (iterate_ack_bound_algebraic_independence_bounding 11 5 g)

theorem computation_termination_result (base : tower_bound_monotonicity_2) (next : lift_preserves_jacobian_perturbation) (size : triple_lift_preserves_all_properties) (gate : triple_lift_gate_property) (step : single_lift_elimination_bound)
    (reduce_to_single_pivot : double_lift_direct_vanishing) (extend_nnreal_function : single_lift_goodness_transfer) {B combined_degree_bound_bounded_height_framework : ℕ → ℕ} (bound_with_fin_indices : finite_type_bound_property B) (pass : oracle_property combined_degree_bound_bounded_height_framework) :
    lift_chain_structure (iterated_tower_bound_algebraic_independence_bounding B combined_degree_bound_bounded_height_framework) all_height_bounds_conjunction_algebraic_independence_bounding := by
  obtain ⟨h₀, hc⟩ := base B combined_degree_bound_bounded_height_framework bound_with_fin_indices pass
  unfold iterated_tower_bound_algebraic_independence_bounding
  generalize tower_bound_function_algebraic_independence_bounding B combined_degree_bound_bounded_height_framework = G at h₀ hc
  have mid : ∀ i j, level_relation j (iterated_99_composition^[i] G) (iterated_99_composition^[j + i] G) := fun i j =>
    ⟨h₀.iterate_f_omega_is_fast_growing i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : elimination_bound_property (iterated_99_composition^[4] G) :=
    step _ _ (mid 3 1) (fun _ h => size _ _ ⟨h₀, h⟩) fun _ h => gate _ _ ⟨h₀, h⟩ hc
  have hn : iterative_reduction_property (iterated_99_composition^[4] G) := next _ _ (level_relation.lift (i := 0) ⟨h₀, h₀.iterate_f_omega_monotone 1 3⟩)
  exact fun _ hG => extend_nnreal_function _ _ ⟨h₀.iterate_f_omega_is_fast_growing 6, fun b => ((mid 6 1).2 b).trans (hG b)⟩
    (fun _ h => size _ _ ⟨h₀, fun b => (h₀.iterate_f_omega_monotone 3 3 b).trans (h b)⟩)
    fun _ h => reduce_to_single_pivot _ _ ⟨h₀.iterate_f_omega_is_fast_growing 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

end bounded_height_framework.V.algebraic_independence_bounding
