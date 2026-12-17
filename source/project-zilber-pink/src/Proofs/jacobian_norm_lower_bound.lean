import Proofs.approximation_data_algebra
import Proofs.bounded_complex_properties_2
import Proofs.bordered_matrix_killing_form
import Proofs.bounded_function_subalgebra

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.approximation_data_main
open Matrix MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic analytic_diophantine_approximation Filter Topology
variable {D : data_bundle_almost_complex_lattice_automorphic} {r b : ℕ}

theorem eigenvalue_bound_integer_matrix {Q : MvPolynomial (Fin r) ℂ} {x : V r} (h : analytic_path_structure b Q) (l : ‖x‖ ≤ 1) : ‖eval x Q‖ ≤ ((b + 1) ^ r * (b + 1) : ℕ) := by
  classical
  have c : Q.support.card ≤ (b + 1) ^ r := (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (b + 1)) (⇑)
    (fun m u => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range_succ_iff.2
      ((monomial_le_degreeOf i u).trans ((degreeOf_le_totalDegree _ _).trans h.1)))) DFunLike.coe_injective.injOn).trans_eq (by simp)
  rw [eval_eq, Nat.cast_mul]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ((b + 1 : ℕ) : ℝ) fun m _ => ?_).trans
    ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c) (Nat.cast_nonneg _))))
  rw [norm_mul, norm_prod, Nat.cast_succ]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
    (pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm x i).trans l)))).trans (K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality b _ (h.2 m)).1
theorem jacobian_determinant_formula_approximation_data_main (c : group_action_analytic_solution.chart_data_structure D) {θ : vec_2 D.n ℝ → V r} (m : ∀ i, D.smooth_decay_condition (θ · i)) {y} (u : y ∈ D.X) {i} (h : θ y i ≠ 0) (I : Fin c.N → Fin r) :
    transfer_structure_congruence.taylor_determinant c (fun l x => θ x ((Fin.cons i I : Fin (c.N + 1) → Fin r) l)) y =
      θ y i ^ (c.N + 1) * (fderiv ℂ (fun v => matrix_quadratic_form_bounds.F.proportional_entries_from θ i (c.pt v) ∘ I) (c.cd y)).det := by
  obtain ⟨a, e, -⟩ := c.bij.2 y u
  have d := fun l => ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.analytic_on_chart_iff c).1 (m l)).differentiableAt (c.op.1.mem_nhds a)
  have h' : θ (c.pt (c.cd y)) i ≠ 0 := e.symm ▸ h
  have n := (d i).continuousAt.eventually_ne h'
  have d' : ∀ l, DifferentiableAt ℂ (fun v => matrix_quadratic_form_bounds.F.proportional_entries_from θ i (c.pt v) l) (c.cd y) := fun l => (d l).mul ((d i).inv h')
  have k := group_action_analytic_solution.bordered_matrix_and_killing_form.det_bordered_scaling (x' := fun l => θ y ((Fin.cons i I : Fin (c.N + 1) → Fin r) l)) (M := 1) (s := θ y i)
    (x := fun l => matrix_quadratic_form_bounds.F.proportional_entries_from θ i y ((Fin.cons i I : Fin (c.N + 1) → Fin r) l))
    (l' := fun l => fderiv ℂ (fun v => θ (c.pt v) ((Fin.cons i I : Fin (c.N + 1) → Fin r) l)) (c.cd y))
    (l := fun l => fderiv ℂ (fun v => matrix_quadratic_form_bounds.F.proportional_entries_from θ i (c.pt v) ((Fin.cons i I : Fin (c.N + 1) → Fin r) l)) (c.cd y))
    (μ := fderiv ℂ (fun v => θ (c.pt v) i) (c.cd y)) (fun l => (mul_div_cancel₀ _ h).symm) fun l w => by
      rw [one_mulVec, EventuallyEq.fderiv_eq (n.mono fun v q => (mul_div_cancel₀ _ q).symm)]
      refine (congrArg (· w) ((d i).hasFDerivAt.mul (d' _).hasFDerivAt).fderiv).trans ?_
      rw [e]; rfl
  rw [det_one, mul_one] at k
  refine k.trans (congrArg _ ?_)
  have z : fderiv ℂ (fun v => matrix_quadratic_form_bounds.F.proportional_entries_from θ i (c.pt v) i) (c.cd y) = 0 :=
    (EventuallyEq.fderiv_eq (n.mono fun v q => div_self q)).trans (fderiv_const_apply 1)
  rw [det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun p _ => mul_eq_zero_of_left (mul_eq_zero_of_right _
    (by exact congrArg (· (Pi.single p 1)) z)) _, add_zero, ContinuousLinearMap.det, ← LinearMap.det_toMatrix',
    (hasFDerivAt_pi.2 fun l => (d' (I l)).hasFDerivAt : HasFDerivAt (fun v => matrix_quadratic_form_bounds.F.proportional_entries_from θ i (c.pt v) ∘ I) _ _).fderiv]
  exact (congrArg (· * _) ((one_mul _).trans (div_self h))).trans ((one_mul _).trans (congrArg det (Matrix.ext fun p q => by
    rw [LinearMap.toMatrix'_apply]; rfl)))

theorem norm_lower_bound_main_result : norm_lower_bound_statement := fun D C c R b k t Q B l r1 matrix_right_inverse one_le_y_x c1 n1 b_jacobi_identity lo h => by
  have general_block_matrix := (C.base 3 three_pos dvd_rfl).1
  replace B : growth_param_conditions b := B.trans l
  obtain ⟨i, i_two_ge_one⟩ : ∃ i, ‖C.θ 3 D.y₀ i‖ = 1 := by
    by_contra! q
    exact ((pi_norm_lt_iff one_pos).2 fun i => ((norm_le_pi_norm _ i).trans n1.le).lt_of_ne (q i)).ne n1
  have i0 := norm_ne_zero_iff.1 (i_two_ge_one.trans_ne one_ne_zero)
  have := b_jacobi_identity c c1 D.y₀ ⟨matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V, one_le_y_x⟩ 1 i ⟨⟨by simp, fun x => by simp⟩, fun y u => by rwa [one_mulVec]⟩
  simp only [one_mulVec] at this
  obtain ⟨I, q⟩ := this (fun l => by rw [matrix_quadratic_form_bounds.F.proportional_entries_from, norm_div, i_two_ge_one, div_one]; exact (norm_le_pi_norm _ l).trans n1.le) i0
  obtain ⟨p, e⟩ := h (Fin.cons i I)
  replace e := congrArg norm e
  rw [composed_polynomial_evaluation, jacobian_determinant_formula_approximation_data_main c (fun l => (general_block_matrix.jet_implies l).1) matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V i0, norm_pow, norm_mul, norm_pow, i_two_ge_one, one_pow, one_mul, norm_mul] at e
  have index_three : (0 : ℝ) < b := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) B)
  have w : ((3 ^ (b * (1 + b)) * b : ℕ) : ℝ)⁻¹ ≤ diophantine_approximation_and_covering.finset_product_norm_ratio C D.y₀ / b := by
    rw [Nat.cast_mul, mul_inv, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right (le_trans ?_ (lo _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V)) index_three.le
    rw [Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) ((Real.exp_le_exp.2 (show _ ≤ ((b * (1 + b) : ℕ) : ℝ) * 1 by
      push_cast; nlinarith [(Nat.cast_le (α := ℝ)).2 l])).trans ?_)
    rw [Real.exp_nat_mul, Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) Real.exp_one_lt_three.le _
  have v := ((pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) w b).trans q) k).trans_eq e).trans
    (mul_le_mul_of_nonneg_left (eigenvalue_bound_integer_matrix p n1.le) (norm_nonneg t))
  have o : ∀ {j}, 1 ≤ A j b := gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)
  have s : ∀ {j}, b ≤ A j b := gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl
  rw [← pow_mul, inv_pow, ← Nat.cast_pow, inv_le_iff_one_le_mul₀ (Nat.cast_pos.2 (by have := Nat.cast_pos.1 index_three; positivity)),
    mul_assoc, mul_comm, ← Nat.cast_mul] at v
  exact v.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B (gl_scaling_invariance.ad B s o) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer r1)) (gl_scaling_invariance.ad B s o))
    (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)) (gl_scaling_invariance.filter_mul_step B s (gl_scaling_invariance.ad B o s))) s) (gl_scaling_invariance.filter_mul_step B s (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer matrix_right_inverse))))) (norm_nonneg t))

end fast_growing_bounds_algebraic.approximation_data_main
