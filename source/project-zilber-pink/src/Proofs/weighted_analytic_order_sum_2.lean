module
public import Proofs.iterate_step_gap_bounds

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.iterate_step_gap_bounds

namespace weighted_analytic_order_sum

def def_weighted_analytic_order_sum (e : ℝ) (B : ℕ) (i : ℕ) : ℝ := 2 * e * (max ((B : ℝ) - 1 - i) 0) ^ 2

theorem nonneg_depth_threshold_counting_4 (γ e : ℝ) (om : ℕ → ℝ) (i : ℕ) : 0 ≤ scaled_length γ e om i := by
  have h₁ := le_max_right ((fin_pred γ om i + om i) / 2 - e) 0
  have h₂ := le_max_right ((om i + om (i + 1)) / 2 - e) 0
  simp only [scaled_length, scaled_error_bound_gamma, error_bound_no_gamma]
  linarith

theorem mono_weighted_analytic_order_sum {γ γ' e : ℝ} (hγ : max γ 0 ≤ max γ' 0) {om subspace_membership_implies_domain : ℕ → ℝ} (h : ∀ j, om j ≤ subspace_membership_implies_domain j) (i : ℕ) :
    scaled_length γ e om i ≤ scaled_length γ' e subspace_membership_implies_domain i := by
  have hp : fin_pred γ om i ≤ fin_pred γ' subspace_membership_implies_domain i := by
    unfold fin_pred
    split_ifs
    · linarith [h 0]
    · exact h _
  have hx : scaled_error_bound_gamma γ e om i ≤ scaled_error_bound_gamma γ' e subspace_membership_implies_domain i := by
    unfold scaled_error_bound_gamma
    exact max_le_max (by linarith [h i]) le_rfl
  have hy : error_bound_no_gamma e om i ≤ error_bound_no_gamma e subspace_membership_implies_domain i := by
    unfold error_bound_no_gamma
    exact max_le_max (by linarith [h i, h (i + 1)]) le_rfl
  simp only [scaled_length]
  linarith

theorem identity_weighted_analytic_order_sum_2 {e : ℝ} (he : 0 ≤ e) {B : ℕ} (hB : 1 ≤ B) (i : ℕ) :
    fin_pred (2 * e * (2 * B - 1)) (def_weighted_analytic_order_sum e B) i = 2 * e * (max ((B : ℝ) - i) 0) ^ 2 := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [fin_pred, ↓reduceIte, def_weighted_analytic_order_sum, Nat.cast_zero, sub_zero]
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - 1), max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ)),
      max_eq_left (by nlinarith : (0 : ℝ) ≤ 2 * e * (2 * B - 1))]
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp only [fin_pred, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, def_weighted_analytic_order_sum, Nat.cast_add, Nat.cast_one]
    rw [show (B : ℝ) - ((j : ℝ) + 1) = (B : ℝ) - 1 - j by ring]

theorem identity_weighted_analytic_order_sum_3 {e : ℝ} (he : 0 ≤ e) {B : ℕ} (hB : 1 ≤ B) (i : ℕ) :
    scaled_length (2 * e * (2 * B - 1)) e (def_weighted_analytic_order_sum e B) i = def_weighted_analytic_order_sum e B i := by
  have hp := identity_weighted_analytic_order_sum_2 he hB i
  simp only [scaled_length, scaled_error_bound_gamma, error_bound_no_gamma]
  rw [hp]
  simp only [def_weighted_analytic_order_sum, Nat.cast_add, Nat.cast_one]
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rcases le_or_gt ((i : ℝ) + 2) B with h | h
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - i), max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - 1 - i),
      max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - 1 - (i + 1))]
    have hm : (1 : ℝ) ≤ (B : ℝ) - 1 - i := by linarith
    have hX : (2 * e * ((B : ℝ) - i) ^ 2 + 2 * e * ((B : ℝ) - 1 - i) ^ 2) / 2 - e =
        2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - i) := by ring
    have hY : (2 * e * ((B : ℝ) - 1 - i) ^ 2 + 2 * e * ((B : ℝ) - 1 - (i + 1)) ^ 2) / 2 - e =
        2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - 1 - i - 1) := by ring
    have h_log_height_nonneg_3 : 0 ≤ 2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - i) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two he) (by linarith)) (by linarith)
    have log_height_nonneg_2 : 0 ≤ 2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - 1 - i - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two he) (by linarith)) (by linarith)
    rw [hX, hY, max_eq_left h_log_height_nonneg_3, max_eq_left log_height_nonneg_2]
    ring
  · have hn : B < i + 2 := by exact_mod_cast h
    have hn' : (B : ℝ) ≤ i + 1 := by exact_mod_cast (show B ≤ i + 1 by omega)
    rw [max_eq_right (by linarith : (B : ℝ) - 1 - i ≤ 0), max_eq_right (by linarith : (B : ℝ) - 1 - (i + 1) ≤ 0)]
    have ha : max ((B : ℝ) - i) 0 ≤ 1 := max_le (by linarith) zero_le_one
    have ha0 : 0 ≤ max ((B : ℝ) - i) 0 := le_max_right _ _
    have hsq : max ((B : ℝ) - i) 0 ^ 2 ≤ 1 := by nlinarith
    have hX : (2 * e * max ((B : ℝ) - i) 0 ^ 2 + 2 * e * (0 : ℝ) ^ 2) / 2 - e ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hsq he]
    have hY : (2 * e * (0 : ℝ) ^ 2 + 2 * e * (0 : ℝ) ^ 2) / 2 - e ≤ 0 := by nlinarith
    rw [max_eq_right hX, max_eq_right hY]
    ring

theorem nonneg_weighted_analytic_order_sum_3 {e : ℝ} (he : 0 ≤ e) (B i : ℕ) : 0 ≤ def_weighted_analytic_order_sum e B i := by
  unfold def_weighted_analytic_order_sum
  positivity

theorem bound_weighted_analytic_order_sum {γ e : ℝ} (he : 0 ≤ e) {B : ℕ} (hB : 1 ≤ B) (hγ : max γ 0 ≤ max (2 * e * (2 * B - 1)) 0)
    (N : ℕ) : ∀ i, 0 ≤ fold_list γ e N i ∧ fold_list γ e N i ≤ def_weighted_analytic_order_sum e B i := by
  induction N with
  | zero => intro i; simp only [fold_list, Function.iterate_zero, id, Pi.zero_apply]; exact ⟨le_rfl, nonneg_weighted_analytic_order_sum_3 he B i⟩
  | succ N ih =>
    intro i
    have h_defect_zero : fold_list γ e (N + 1) = scaled_length γ e (fold_list γ e N) := by
      simp only [fold_list]
      exact Function.iterate_succ_apply' _ _ _
    rw [h_defect_zero]
    refine ⟨nonneg_depth_threshold_counting_4 _ _ _ _, ?_⟩
    calc scaled_length γ e (fold_list γ e N) i ≤ scaled_length (2 * e * (2 * B - 1)) e (def_weighted_analytic_order_sum e B) i :=
          mono_weighted_analytic_order_sum hγ (fun j => (ih j).2) i
      _ = def_weighted_analytic_order_sum e B i := identity_weighted_analytic_order_sum_3 he hB i

end weighted_analytic_order_sum

theorem vanishes_explicit {γ : ℝ} (hγ : γ ≤ 1) {B : ℕ} (hB : 1 ≤ B) (N : ℕ) {i : ℕ} (hi : B ≤ i) :
    fold_list γ (1 / (2 * B)) N i = 0 := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have he : (0 : ℝ) ≤ 1 / (2 * B) := by positivity
  have hg : 2 * (1 / (2 * (B : ℝ))) * (2 * B - 1) = 2 - 1 / B := by
    field_simp
  have hγ' : max γ 0 ≤ max (2 * (1 / (2 * (B : ℝ))) * (2 * B - 1)) 0 := by
    rw [hg]
    have : (1 : ℝ) / B ≤ 1 := by rw [div_le_one (by linarith)]; exact hB'
    exact max_le_max (by linarith) le_rfl
  obtain ⟨h0, h1⟩ := weighted_analytic_order_sum.bound_weighted_analytic_order_sum he hB hγ' N i
  have hz : weighted_analytic_order_sum.def_weighted_analytic_order_sum (1 / (2 * B)) B i = 0 := by
    have hi' : (B : ℝ) ≤ i := by exact_mod_cast hi
    simp only [weighted_analytic_order_sum.def_weighted_analytic_order_sum]
    rw [max_eq_right (by linarith : (B : ℝ) - 1 - i ≤ 0)]
    ring
  linarith

end additive_combinatorics_sieve.iterate_step_gap_bounds
