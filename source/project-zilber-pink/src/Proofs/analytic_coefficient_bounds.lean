import Proofs.analytic_growth_bounds_3

set_option autoImplicit false
set_option pp.maxSteps 150
noncomputable section
namespace fast_growing_bounds_algebraic.Z.analytic_approximation_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.Z almost_complex_lattice_automorphic.Z.weight_diagonal_matrix Matrix Filter Topology Metric

def six_condition_conjunction_structure (i N c : ℕ) : Prop := ∀ s (A : algebraic_element s → Fin s → algebraic_element s) p (z : algebraic_element s → algebraic_element N) (r B x : ℝ), AnalyticAt ℂ A p →
  AnalyticAt ℂ z p → 0 < r → r ≤ 1 → 1 ≤ B → 1 ≤ x →
  (∀ F : algebraic_element N → ℂ, AnalyticOnNhd ℂ F (ball (z p) r) → (∀ v ∈ ball (z p) r, ‖F v‖ ≤ B) →
    (∀ j, iterated_derivative_norm_bound A i (fun w => z w j - z p j) p x) → iterated_derivative_norm_bound A i (fun w => F (z w)) p ((2 * B * x / r) ^ c)) ∧
  ∀ U : algebraic_element N → algebraic_element N, AnalyticOnNhd ℂ U (ball (z p) r) → (∀ v ∈ ball (z p) r, ‖U v‖ ≤ B) → r ≤ ‖(fderiv ℂ U (z p)).det‖ →
    (∀ j, iterated_derivative_norm_bound A i (fun w => U (z w) j) p x) → ∀ j, iterated_derivative_norm_bound A i (fun w => z w j - z p j) p ((2 * B * x / r) ^ c)
theorem symplectic_block_from_XZ (i N : ℕ) : six_condition_conjunction_structure i N (main_result_step_two N i 1 + embed_inr_to_complex N 1 i) := fun s A p z r B x hA hz height_zero_real r1 germ_valuation_axioms x1 => by
  have e : r * (2 * B * x / r) ^ 1 = 2 * B * x := by rw [pow_one, mul_div_cancel₀ _ height_zero_real.ne']
  have l : 2 * B * x ≤ (2 * B * x / r) ^ 1 := (le_div_self (by positivity) height_zero_real r1).trans_eq (pow_one _).symm
  have hK : 2 ≤ 2 * B * x / r := le_trans (by nlinarith) (l.trans_eq (pow_one _))
  have a1 := e.ge.trans' (show 1 ≤ _ by nlinarith)
  have a2 := l.trans' (show B ≤ _ by nlinarith)
  have a3 := l.trans' (show x ≤ _ by nlinarith)
  exact ⟨fun F a b c => ((poly_q_is hK hA hz height_zero_real a1 a (fun v m => (b v m).trans a2) fun j => ⟨(analyticAt_pi_iff.1 hz j).sub
    analyticAt_const, fun l e => (c j l e).trans a3⟩).mono hK (Nat.le_add_right _ _)).2, fun U a b c d j =>
      ((p_ne_two_jet_integral_uniqueness hK hA hz height_zero_real a1 a (fun v m => (b v m).trans a2) c (fun j => ⟨analyticAt_pi_iff.1 ((a _ (mem_ball_self height_zero_real)).comp hz) j,
        fun l e => (d j l e).trans a3⟩) j).mono hK (Nat.le_add_left _ _)).2⟩
theorem tuple_x {p : ℕ → ℕ} (h : ∀ w, 6 * w + 4 ≤ p w) (h' : ∀ w, w.factorial + w * (w + w) + 1 ≤ p w) {i N y : ℕ} (a : N ≤ y) (b : i < y) :
    main_result_step_two N i 1 + embed_inr_to_complex N 1 i ≤ p^[y * (3 * y + 4) + 1] y := by
  have p_adic_prime_nonzero : id ≤ p := fun w => by have := h w; simp only [id]; omega
  have l : ∀ k w, w ≤ p^[k] w := Function.id_le_iterate_of_id_le p_adic_prime_nonzero
  have matrix_right_inverse : ∀ i x y, N ≤ y → i ≤ y → x ≤ y → main_result_step_two N i x ≤ p^[2 * i] y := fun i => by
    induction i with
    | zero => exact fun _ _ _ _ => id
    | succ i ih =>
      intro x y a b c
      have := h y
      have := ih (2 * x + 2) (p y) (by omega) (by omega) (by omega)
      have := l (2 * i) (p y)
      have := h (p^[2 * i] (p y))
      rw [Nat.mul_succ, Function.iterate_succ_apply', Function.iterate_succ_apply, main_result_step_two]; omega
  have matrix_left_inverse : ∀ i x y, i ≤ y → x ≤ y → int_to_complex_vec i x ≤ p^[i] y := fun i x y => by
    induction i with
    | zero => exact fun _ => id
    | succ i ih =>
      intro b c
      have := ih (by omega) c
      have := l i y
      have := h (p^[i] y)
      rw [Function.iterate_succ_apply', int_to_complex_vec]; omega
  have unit_shift_lemma : ∀ i x y, N ≤ y → i ≤ y → x ≤ y → weight_diagonal_matrix.to_lex_ordering N i x + 1 ≤ p y := fun i x y a b c =>
    le_trans (Nat.succ_le_succ (Nat.add_le_add (Nat.factorial_le a) (Nat.mul_le_mul a (Nat.add_le_add b c)))) (h' y)
  have pair_four_eq_neg_2 : ∀ i ≤ y, embed_inr_to_complex N 1 i ≤ p^[i * (3 * y + 4)] y := fun i => by
    induction i with
    | zero => exact fun _ => Nat.zero_le _
    | succ i ih =>
      intro b
      have u := ih (by omega)
      have u0 := l (i * (3 * y + 4)) y
      rw [Nat.succ_mul, add_comm (i * _), Function.iterate_add_apply, embed_inr_to_complex]
      generalize p^[i * (3 * y + 4)] y = w at *
      refine le_trans ?_ (Function.monotone_iterate_of_id_le p_adic_prime_nonzero (show 1 + (i + (2 + (2 * i + 1))) ≤ 3 * y + 4 by omega) w)
      simp only [Function.iterate_add_apply, Function.iterate_succ_apply, Function.iterate_zero_apply]
      have := h w
      have u1 := matrix_right_inverse i (2 * 1 + 2 + embed_inr_to_complex N 1 i) (p w) (by omega) (by omega) (by omega)
      have := l (2 * i) (p w)
      generalize p^[2 * i] (p w) = v, main_result_step_two N i (2 * 1 + 2 + embed_inr_to_complex N 1 i) = d at *
      have := h v
      have := h (p v)
      have := unit_shift_lemma i (d + 1) (p v) (by omega) (by omega) (by omega)
      have := matrix_left_inverse i _ _ (by omega) (unit_shift_lemma i d (p v) (by omega) (by omega) (by omega))
      have := l i (p (p v))
      have := h (p^[i] (p (p v)))
      omega
  have : _ ≤ p^[y * (3 * y + 4)] y := (matrix_right_inverse i 1 y a b.le (by omega)).trans
    (Function.monotone_iterate_of_id_le p_adic_prime_nonzero (show 2 * i ≤ y * (3 * y + 4) by nlinarith) y)
  have : _ ≤ p^[y * (3 * y + 4)] y := (pair_four_eq_neg_2 i b.le).trans (Function.monotone_iterate_of_id_le p_adic_prime_nonzero (Nat.mul_le_mul_right _ b.le) y)
  have := h (p^[y * (3 * y + 4)] y)
  rw [Function.iterate_succ_apply']; omega
end fast_growing_bounds_algebraic.Z.analytic_approximation_bounds
