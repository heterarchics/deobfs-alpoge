import Mathlib
set_option autoImplicit false

theorem theta_abelian_variety_heights.P.h_ceil_p_ratio.le_of_le_default {t : ℕ → ℕ → ℕ} (h2 : ∀ k R, R + 65536 ≤ t k R) (h3 : ∀ k R x, x ≤ t k R → (x ^ x ^ x ^ x ^ x).factorial ≤ t (k + 1) R)
    (h5 : ∀ k ≤ 99, ∀ R, 0 < R → t k R ≤ ack 5 R) (g : ℕ) : (0 < g → 9 * (1 + t 1 g) * (ack 8 (ack 5 g) + ack 7 (8 * g)) ≤ ack 10 g ∧
      9 * (1 + t 1 g) * (ack 11 (8 * g) + ack 10 g) ≤ ack 13 g ∧ 9 * t 9 g * ack 7 (t 9 g) ≤ ack 8 g) ∧
    ∀ d, 0 < d → 4 * ((2 * d) ^ ack 13 g) ^ 3 + ack 31 g * (2 * d) ^ ack 13 g ≤ (2 * d) ^ ack 32 g := by
  have curry_pair : ∀ j y, 5 ≤ j → 0 < y → 9 * (1 + y) * (y + y) ≤ ack j y := fun j y a b => by
    have p : y + 17 ≠ 0 := by omega
    refine le_trans ?_ ((((Nat.pow_le_pow_right (Nat.pos_of_ne_zero p) ((by omega : 3 ≤ y + 17).trans (Nat.le_self_pow (pow_ne_zero _ p) _))).trans
      (Nat.self_le_factorial _)).trans (h3 0 y _ ((by omega : y + 17 ≤ y + 65536).trans (h2 0 y)))).trans ((h5 1 (by omega) y b).trans (ack_mono_left y a)))
    nlinarith [Nat.zero_le (y ^ 3)]
  refine ⟨fun g_at_base => ?_, fun d d0 => ?_⟩
  · have fourier_transform_sum_b_identity : ∀ j, ack j (ack j g) ≤ ack (j + 1) g := fun j => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero g_at_base.ne'
      exact (ack_mono_right j (ack_succ_right_le_ack_succ_left j n)).trans_eq (ack_succ_succ j n).symm
    have opaque_ten_hypothesis_implication_chain : ∀ j, 5 ≤ j → 8 * g ≤ ack j g := fun j a => le_trans (by nlinarith) (curry_pair j g a g_at_base)
    have w : ∀ j a b, 5 ≤ j → a ≤ ack j g → b ≤ ack j g → 9 * (1 + t 1 g) * (a + b) ≤ ack (j + 1) g := fun j a b c u v =>
      (Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.add_le_add_left ((h5 1 (by omega) g g_at_base).trans (ack_mono_left g c)) 1)) (Nat.add_le_add u v)).trans
        ((curry_pair j _ c (ack_pos _ _)).trans (fourier_transform_sum_b_identity j))
    refine ⟨w 9 _ _ (by omega) ((ack_mono_right 8 (ack_mono_left g (by omega : 5 ≤ 8))).trans (fourier_transform_sum_b_identity 8)) ((ack_le_ack (by omega : 7 ≤ 8) (opaque_ten_hypothesis_implication_chain 8 (by omega))).trans (fourier_transform_sum_b_identity 8)),
      w 12 _ _ (by omega) ((ack_mono_right 11 (opaque_ten_hypothesis_implication_chain 11 (by omega))).trans (fourier_transform_sum_b_identity 11)) (ack_mono_left g (by omega : 10 ≤ 12)), ?_⟩
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 9 ((lt_ack_right 7 _).le.trans (Nat.le_add_left _ 1))) (Nat.le_add_right _ _)).trans ((curry_pair 6 _ (by omega) (ack_pos 7 _)).trans
      ((ack_succ_succ 6 _).symm.trans_le ((ack_mono_right 7 ((h5 9 (by omega) g g_at_base).trans_lt (ack_strictMono_left g (by omega : 5 < 7)))).trans (fourier_transform_sum_b_identity 7))))
  · have a : ack 13 g ≤ ack 31 g := ack_mono_left g (by omega : 13 ≤ 31)
    have index_three := ack_pos 31 g
    have c : 9 * (1 + ack 31 g) * (ack 31 g + ack 31 g) ≤ ack 32 g := (curry_pair 30 _ (by omega) index_three).trans ((ack_succ_succ 30 g).symm.trans_le (ack_succ_right_le_ack_succ_left 31 g))
    generalize ack 13 g = A, ack 31 g = B, ack 32 g = C at a index_three c ⊢
    have box_scalar_multiple : 2 ≤ 2 * d := by omega
    generalize 2 * d = b at box_scalar_multiple ⊢
    have p : 0 < b := by omega
    have u : 4 * (b ^ A) ^ 3 ≤ b ^ (3 * B + 2) := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left box_scalar_multiple 2)).trans (by
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right p (by omega))
    have v : B * b ^ A ≤ b ^ (3 * B + 2) := (Nat.mul_le_mul_right _ (Nat.lt_pow_self box_scalar_multiple).le).trans (by
      rw [← pow_add]
      exact Nat.pow_le_pow_right p (by omega))
    exact (Nat.add_le_add u v).trans (((mul_two _).symm.trans_le (Nat.mul_le_mul_left _ box_scalar_multiple)).trans (Nat.pow_le_pow_right p (show 3 * B + 2 + 1 ≤ C by nlinarith)))
