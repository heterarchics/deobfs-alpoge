import Proofs.integrality_symplectic_height
import Proofs.diophantine_approx_bounds_2

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.homogeneous_vanishing_approximation
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic.K Matrix MvPolynomial
variable {σ κ ι β : Type} [Fintype σ] [Fintype κ] {Z j n w : ℕ} (z : growth_param_conditions Z) {P : MvPolynomial σ ℂ}
include z
theorem eval_polynomial_algebraic (l : Fintype.card σ ≤ Z) (p : analytic_path_structure Z P) {x : σ → ℂ} (s : ∀ i, vanishing_ideal_cone_geometry Z (x i)) : vanishing_ideal_cone_geometry (A 1 Z) (eval x P) := by
  classical
  have : sc_reaches_class (iterated_ack_right_bound z) (Fintype.card σ) 0 := ⟨l⟩
  have : algebraic_element ℂ (iterated_ack_right_bound z) x 0 := ⟨fun i => s i.1⟩
  have := transcendental_witness.mv_polynomial_eval (s := iterated_ack_right_bound z) p
  exact elem_pred_monotone (K.cons_bit (K := ℂ) (iterated_ack_right_bound z) 99 (b := eval x P) (by decide) ()) (iterated_ack_right_bound_bounded_by_A1 z 99)
theorem pderiv_rename_2 (p : analytic_path_structure Z P) (o : σ) : analytic_path_structure (A 1 Z) (pderiv o P) :=
  tower_exp_and_integral_bounds.mv_poly_height_bound_mono (arithmetical_definability.derivative_coefficient_valuation_bound p (le_trans (by decide) z) o) (((iterated_ack_right_bound z).approx_star 0 4).trans (iterated_ack_right_bound_bounded_by_A1 z 1))
theorem product_power_algebraic_integer (l : n ≤ Z) (l' : w ≤ Z) {b : Fin n → ℂ} (s : ∀ i, vanishing_ideal_cone_geometry Z (b i)) : vanishing_ideal_cone_geometry (A 1 Z) ((∏ i, (0 - b i)) ^ w) := by
  have : sc_reaches_class (iterated_ack_right_bound z) n 0 := ⟨l⟩
  have : sc_reaches_class (iterated_ack_right_bound z) w 0 := ⟨l'⟩
  have : ∀ i, algebraic_element ℂ (iterated_ack_right_bound z) (b i) 0 := fun i => ⟨fun _ => s i⟩
  exact elem_pred_monotone (K.cons_bit (K := ℂ) (iterated_ack_right_bound z) 99 (b := (∏ i, (0 - b i)) ^ w) (by decide) ()) (iterated_ack_right_bound_bounded_by_A1 z 99)
theorem det_power_algebraic_integer (l : n ≤ Z) (l' : w ≤ Z) {a : Matrix (Fin n) (Fin n) ℂ} (s : ∀ i k, vanishing_ideal_cone_geometry Z (a i k)) : vanishing_ideal_cone_geometry (A 1 Z) (a.det ^ w) := by
  have : sc_reaches_class (iterated_ack_right_bound z) n 0 := ⟨l⟩
  have : sc_reaches_class (iterated_ack_right_bound z) w 0 := ⟨l'⟩
  have : algebraic_element ℂ (iterated_ack_right_bound z) a 0 := ⟨fun i => s i.1 i.2.1⟩
  exact elem_pred_monotone (K.cons_bit (K := ℂ) (iterated_ack_right_bound z) 99 (b := a.det ^ w) (by decide) ()) (iterated_ack_right_bound_bounded_by_A1 z 99)
theorem root_of_power_implies_root (p : 0 < w) (l : w ≤ Z) {t u : ℂ} (s : vanishing_ideal_cone_geometry Z u) (e : t ^ w = u) : vanishing_ideal_cone_geometry (A 2 Z) t := by
  have : sc_reaches_class (iterated_ack_right_bound z) w 0 := ⟨l⟩
  have : algebraic_element ℂ (iterated_ack_right_bound z) u 0 := ⟨fun _ => s⟩
  have proj_omega_action : hermitian_complex_structure ℂ ((iterated_ack_right_bound z).tower_10_pow_100 99) fun p : Unit × ℂ => p.2 ^ w - u := filter_add_step _ 99
  have n : ∃ t : ℂ, t ^ w - u ≠ 0 := (eq_or_ne u 0).elim (fun q => ⟨1, by simp [q]⟩) fun q => ⟨0, by simp [q, p.ne']⟩
  exact elem_pred_monotone (holds_free_lattice_evaluation.bounded_field_operations_property_holds.1 Unit ℂ _ ((iterated_ack_right_bound z).f_preserves_bound 99) (Nat.zero_le _) (count_in_set _ _ 99) () t (·.elim) (bounded_polynomial_root_bound proj_omega_action (sub_eq_zero.2 e) n) ())
    ((ackermann_monotone_in_level 1 (iterated_ack_right_bound_bounded_by_A1 z 99)).trans_eq (tower_additivity 1 1 Z))
omit [Fintype κ] in
theorem pointwise_power_preserves_bounded (l : w ≤ Z) {x : κ → ℂ} (h : contraction_like_map Z x) : contraction_like_map (A 1 Z) fun i => x i ^ w :=
  let ⟨s, a, b⟩ := h.2
  ⟨fun e => h.1 (funext fun i => eq_zero_of_pow_eq_zero (congrFun e i)), s ^ w, pow_ne_zero _ a, fun i => by
    have := det_power_algebraic_integer z (n := 1) (le_trans (by decide) z) l (a := of fun _ _ => s * x i) fun _ _ => b i
    rwa [det_fin_one, of_apply, mul_pow] at this⟩
end fast_growing_bounds_algebraic.irreducible_triple_structure.homogeneous_vanishing_approximation
