import Proofs.monotone_in_bound
import Proofs.ominimal_definability
import Proofs.pos_def_reduction_bound
import Proofs.symplectic_reduction
import Proofs.ackermann_growth_bound
import Proofs.symplectic_mobius_action
import Proofs.ackermann_growth_bounds_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering
open Matrix

theorem ack5_bound_by_A1 {R : ℕ} (h : 1 ≤ R) : ack 5 (R + 10) ≤ A 1 R := by
  obtain ⟨m, rfl⟩ : ∃ m, R = m + 1 := ⟨R - 1, by omega⟩
  show ack 5 (m + 1 + 10) ≤ ack 6 (m + 1)
  rw [show ack 6 (m + 1) = ack 5 (ack 6 m) from ack_succ_succ 5 m]
  refine ack_mono_right 5 ?_
  have h1 : 2 ^ (m + 5) = 2 ^ m * 32 := by rw [pow_add]; norm_num
  have h2 := Nat.lt_two_pow_self (n := m)
  have h3 := Nat.lt_two_pow_self (n := 2 ^ (m + 5))
  have h4 := fast_growing_bounds_algebraic.N.tower_one_lower_bound m
  omega
theorem E_k_bound_by_A1 {k R : ℕ} (h : 1 ≤ R) (l : k ≤ 5) : approximation_growth_bounds.E k R ≤ A 1 R :=
  (approximation_growth_bounds.G.E_ack6_shift (lt_ack_right 5 R).le k).trans ((ack_mono_right 5 (by omega)).trans (ack5_bound_by_A1 h))
theorem N_bound_by_A1 {n R : ℕ} (hR : growth_param_conditions R) (hn : n ≤ R) : matrix_quadratic_form_bounds.N.truncated_composition_in_kernel n ≤ A 1 R := by
  have := approximation_growth_bounds.G.eight_times_le_E1 (R := R) (g := n) hR hn
  have := E_k_bound_by_A1 (k := 1) (R := R) (by unfold growth_param_conditions at hR; omega) (by norm_num)
  omega
theorem monotone_lower_diophantine_approximation_and_covering {κ : Type} [Fintype κ] {c c' : ℝ} {Q : Matrix κ κ ℝ} {χ : κ → ℝ} (h : matrix_quadratic_form_bounds.p_adic_condition c Q χ) (h0 : 0 ≤ c') (l : c' ≤ c) :
    matrix_quadratic_form_bounds.p_adic_condition c' Q χ := by
  obtain ⟨s, p, b, m⟩ := h
  refine ⟨s, p, fun i j => (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (b i j), fun v => le_trans ?_ (m v)⟩
  exact mul_le_mul_of_nonneg_right l (Finset.sum_nonneg fun i _ => mul_nonneg (p i).le (sq_nonneg _))
theorem positive_definite_diagonalization_holds : positive_definite_diagonalization := fun n R hR hn Q hQ => by
  obtain ⟨-, H⟩ := fast_growing_bounds_algebraic.W.level3_element_fixes_z matrix_quadratic_form_bounds.N.reduction_main_conjunction_holds_siegel_theta_bound_2 matrix_quadratic_form_bounds.helper_lemma n
  obtain ⟨P, χ, w⟩ := H Q hQ
  have height_zero_real : (0 : ℝ) < matrix_quadratic_form_bounds.N.truncated_composition_in_kernel n := by exact_mod_cast matrix_quadratic_form_bounds.N.positivity_siegel_theta_bound_2 n
  have r1 : (matrix_quadratic_form_bounds.N.truncated_composition_in_kernel n : ℝ) ≤ A 1 R := by exact_mod_cast N_bound_by_A1 hR hn
  exact ⟨P, χ, monotone_lower_diophantine_approximation_and_covering w (by positivity) (one_div_le_one_div_of_le height_zero_real r1)⟩

end fast_growing_bounds_algebraic.diophantine_approximation_and_covering
