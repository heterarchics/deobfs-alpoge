import Proofs.ackermann_function_growth
import Proofs.adic_approximation_represent
import Proofs.composed_map_nonvanishing
import Proofs.ackermann_valuation_transfer

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.algebraic_integrality_bounds
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic.K MvPolynomial
theorem homogeneous_poly_scaling_algebraic_integrality_bounds_2 {σ : Type} [Fintype σ] {j : ℕ} {P : MvPolynomial σ ℂ} (p : P.IsHomogeneous j) (s : ℂ) (x : σ → ℂ) :
    eval (fun i => s * x i) P = s ^ j * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = j := by rw [← p (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem eval_polynomial_algebraic {Z r : ℕ} {P : MvPolynomial (Fin r) ℂ} (z : growth_param_conditions Z) (l : r ≤ Z) (p : analytic_path_structure Z P) {x : Fin r → ℂ} (s : ∀ i, vanishing_ideal_cone_geometry Z (x i)) :
    vanishing_ideal_cone_geometry (A 1 Z) (eval x P) := by
  have : sc_reaches_class (iterated_ack_right_bound z) r 0 := ⟨l⟩
  have : algebraic_element ℂ (iterated_ack_right_bound z) x 0 := ⟨fun y => s y.1⟩
  have := transcendental_witness.mv_polynomial_eval (s := iterated_ack_right_bound z) p
  exact elem_pred_monotone (K.cons_bit (K := ℂ) (iterated_ack_right_bound z) 99 (b := eval x P) (by decide) ()) (iterated_ack_right_bound_bounded_by_A1 z 99)
theorem product_preserves_algebraic_integrality {Z j r : ℕ} (z : growth_param_conditions Z) (l : j ≤ Z) {x : Fin r → ℂ} (s : ∀ i, vanishing_ideal_cone_geometry Z (x i)) (I : Fin j → Fin r) :
    vanishing_ideal_cone_geometry (A 1 Z) (∏ l, x (I l)) := by
  have : sc_reaches_class (iterated_ack_right_bound z) j 0 := ⟨l⟩
  have : ∀ i, algebraic_element ℂ (iterated_ack_right_bound z) (x i) 0 := fun i => ⟨fun _ => s i⟩
  exact elem_pred_monotone (K.cons_bit (K := ℂ) (iterated_ack_right_bound z) 99 (b := ∏ l, x (I l)) (by decide) ()) (iterated_ack_right_bound_bounded_by_A1 z 99)
theorem final_growth_property (mul_e2_eq_self : divisibility_base_property) (commutator_x : smoothness_elimination_density.m_def_5) (pr : matrix_determinant_diophantine_approximation.compact_escape_bound) (bool_flag_fin4 : base_property_from_nonvanishing_cover_approximation_hypotheses_valuation_definitions) {F : ℕ → ℕ} (g : fast_growing_structure F) (wr : jacobian_determinant_bound_group_action_analytic_solution F) : double_iteration_property F := by
  intro D R q h B l M m v m0 power_bound_formula
  obtain ⟨w, r, η, d, sz, triple_y_one_one_y_inv, va⟩ := h B l M m v m0 power_bound_formula
  obtain ⟨β, hβ⟩ := (commutator_x D).1
  obtain ⟨cd, c⟩ := smoothness_elimination_density.K.ex commutator_x hβ
  obtain ⟨t, P, t0, hP⟩ := wr D R q h (F B) (l.trans (eval_le_constant_bound g B)) M w r η β (good_parameters_monotone_in_ring v (eval_le_constant_bound g B)) sz triple_y_one_one_y_inv
    (fun B' b => va B' ((eval_le_constant_bound g B).trans b)) hβ
  have energy_function_graded_submodule_complex_bounds : fast_growing_structure (iterate_99 F) := iterate_positive_growth g (j := 99) (by omega)
  have constraint_function : ∀ x, F x ≤ iterate_99 F x := iterate_monotone_in_steps g (j := 1) (k := 99) (by omega)
  generalize iterate_99 F = G at hP energy_function_graded_submodule_complex_bounds constraint_function ⊢
  have a1 : ∀ x, A 1 x ≤ G x := fun x => (ackermann_level_ordering (by omega) x).trans (energy_function_graded_submodule_complex_bounds.le x)
  have top : ∀ x, G (G (G x)) ≤ iterate_99 G x := iterate_monotone_in_steps energy_function_graded_submodule_complex_bounds (j := 3) (k := 99) (by omega)
  have nz : ∀ y ∈ D.X, ∃ I, eval (η y) (P I) ≠ 0 := fun y x => (homogeneous_vanishing_approximation.derivative_injectivity c mul_e2_eq_self v.1 v.2.1 triple_y_one_one_y_inv.2 x).imp fun I n =>
    right_ne_zero_of_mul (((hP I).2.2 y x).symm.trans_ne (pow_ne_zero w n))
  obtain ⟨k, matrix_right_inverse, e, u, θ, u0, ball_norm_equivalence, hθ⟩ := homogeneous_vanishing_approximation.homogeneous_multivariate_bounded_representation bool_flag_fin4 v.1 v.2.1 triple_y_one_one_y_inv.2 (Nat.succ_pos _) (Q := P) (fun I => ⟨(hP I).1, fun t' =>
    homogeneous_vanishing_approximation.predicate_closed_under_pow (pr D M w r η β I v.1 v.2.1 (homogeneous_vanishing_approximation.coordinate_projection_preserves_bound triple_y_one_one_y_inv.2) hβ).2.1 (t' / t) fun y x =>
      ((congrArg (t' / t * ·) ((hP I).2.2 y x)).trans (by rw [← mul_assoc, div_mul_cancel₀ _ t0])).symm⟩) nz
  have b : growth_param_conditions (F B) := q.sd.1.trans (l.trans (eval_le_constant_bound g B))
  have : sc_reaches_class (iterated_ack_right_bound b) w 0 := ⟨le_of_add_le_left sz⟩
  have : sc_reaches_class (iterated_ack_right_bound b) r 0 := ⟨le_of_add_le_right sz⟩
  have : sc_reaches_class (iterated_ack_right_bound b) (W.derivation_as_end D) 0 := ⟨((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans (q.sd.2.1.1.trans (l.trans (eval_le_constant_bound g B)))⟩
  have n1 : w * (W.derivation_as_end D + 1) + 1 ≤ A 1 (F B) := ackermann_bound_index_leq_A1 b _
  have shift_two : w * (w * (W.derivation_as_end D + 1) + 1) + (Fintype.card (Fin (W.derivation_as_end D + 1) → Fin r) + r ^ (w * (W.derivation_as_end D + 1) + 1)) ≤ A 1 (F B) := ackermann_bound_index_leq_A1 b _
  refine ⟨_, k, θ, d.mul_right _, (((Nat.add_le_add_left matrix_right_inverse _).trans shift_two).trans (a1 _)).trans
    ((energy_function_graded_submodule_complex_bounds.mono ((constraint_function B).trans (eval_le_constant_bound energy_function_graded_submodule_complex_bounds _))).trans (top B)), ball_norm_equivalence, fun B' l' y cm => ⟨fun z => ?_, ?_⟩⟩
  · obtain ⟨I, n⟩ := nz y cm.1.1
    obtain ⟨Q, q_bracket_bound, pm_identity⟩ := ball_norm_equivalence.1.2.2.2.2 1 (fun y => eval (η y) (P I)) (by rw [mul_one]; exact homogeneous_vanishing_approximation.homogeneous_mv_poly_bound (homogeneous_vanishing_approximation.coordinate_projection_preserves_bound triple_y_one_one_y_inv.2) (hP I).1)
    refine n ((pm_identity y cm.1.1).trans ?_)
    rw [z, eval_zero]
    exact q_bracket_bound.coeff_eq_zero (by simp)
  obtain ⟨-, s, s0, hs⟩ := va B' l' y cm
  have m1 : G (F B) ≤ G (F B') := energy_function_graded_submodule_complex_bounds.mono (g.mono l')
  have z : growth_param_conditions (G (F B')) := b.trans ((eval_le_constant_bound energy_function_graded_submodule_complex_bounds _).trans m1)
  have hs' := fun i => elem_pred_monotone (hs i) (eval_le_constant_bound energy_function_graded_submodule_complex_bounds _)
  refine ⟨s ^ (w * (W.derivation_as_end D + 1) + 1) / u, div_ne_zero (pow_ne_zero _ s0) u0, fun i =>
    elem_pred_monotone (R := A 1 (G (F B'))) ?_ ((a1 _).trans ((energy_function_graded_submodule_complex_bounds.mono (energy_function_graded_submodule_complex_bounds.mono (constraint_function B'))).trans (top B')))⟩
  rw [hθ, ← mul_assoc, div_mul_cancel₀ _ u0]
  rcases e i with I | I
  · rw [Sum.elim_inl, ← homogeneous_poly_scaling_algebraic_integrality_bounds_2 (hP I).1]
    exact eval_polynomial_algebraic z ((le_of_add_le_right sz).trans ((eval_le_constant_bound energy_function_graded_submodule_complex_bounds _).trans m1))
      ⟨(hP I).1.totalDegree_le.trans (n1.trans ((a1 _).trans m1)), fun μ => elem_pred_monotone ((hP I).2.1 μ) m1⟩ hs'
  · have := product_preserves_algebraic_integrality z (n1.trans ((a1 _).trans m1)) hs' I
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin] at this
    simpa only [Sum.elim_inr, map_prod, eval_X] using this

end fast_growing_bounds_algebraic.irreducible_triple_structure.algebraic_integrality_bounds
