import Proofs.ring_equiv_matrix_analytic
import Proofs.analytic_matrix_frechet_derivatives

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.matrix_rationality_and_frobenius_lift
open Matrix Complex Filter Topology matrix_flow_and_coordinate_transform
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (matrix_analytic_on matrix_fderiv subfield_containment_holds matrix_inverse_and_det_derivative_formula_holds)
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (is_polynomial_function_analytic_geometry_and_lie_algebra analytic_at_iff_subalgebra_membership)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V)
section
variable {E l m n : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype m] {s : Set E} {F : E → Matrix m n ℂ} {q v : E}

omit [Fintype m] in
theorem constant_matrix_analytic (A : Matrix m n ℂ) : matrix_analytic_on ℂ (fun _ : E => A) s := fun _ _ => analyticOnNhd_const
theorem mul_inv_bound (A : Matrix l m ℂ) (h : matrix_analytic_on ℂ F s) :
    matrix_analytic_on ℂ (fun x => A * F x) s ∧ ∀ x ∈ s, ∀ v, matrix_fderiv ℂ (fun y => A * F y) x v = A * matrix_fderiv ℂ F x v :=
  ((subfield_containment_holds ℂ E s).1 l m n _ F (constant_matrix_analytic A) h).imp_right fun k x hx v => by
    rw [k x hx, show matrix_fderiv ℂ (fun _ : E => A) x v = 0 from Matrix.ext fun i j => by simp [matrix_fderiv], Matrix.zero_mul, zero_add]
theorem conjugation_rationality_and_fderiv_formula [Fintype n] [DecidableEq n] (A : Matrix n m ℂ) (G : Matrix m m ℂ) (h : matrix_analytic_on ℂ F {q}) (u : (A * G * F q).det ≠ 0) :
    matrix_analytic_on ℂ (fun p => G * F p * (A * G * F p)⁻¹) {q} ∧ ∀ v (X Y : Matrix m m ℂ) (W : Matrix n n ℂ), G * X = Y * G →
      matrix_fderiv ℂ F q v = X * F q - F q * W →
      ∀ Z : Matrix m n ℂ, Z = G * F q * (A * G * F q)⁻¹ → matrix_fderiv ℂ (fun p => G * F p * (A * G * F p)⁻¹) q v = Y * Z - Z * (A * (Y * Z)) ∧
        fderiv ℂ (fun p => (A * G * F p).det) q v = (A * G * F q).det * ((A * (Y * Z)).trace - W.trace) := by
  obtain ⟨a1, a2⟩ := mul_inv_bound G h
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := mul_inv_bound (A * G) h
  obtain ⟨c1, c2⟩ := (subfield_containment_holds ℂ E {q}).1 _ _ _ _ _ a1 (((subfield_containment_holds ℂ E {q}).2.2 n _ bound_iterated).2.2 fun x hx => hx ▸ u)
  refine ⟨c1, fun v X Y W e d Z z => ?_⟩
  obtain ⟨d1, d2⟩ := matrix_inverse_and_det_derivative_formula_holds ℂ E n _ q v bound_iterated u
  have e1 : G * matrix_fderiv ℂ F q v = Y * (G * F q) - G * F q * W := by
    rw [d, Matrix.mul_sub, ← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc]
  have e2 : (A * G * F q)⁻¹ * (A * G * matrix_fderiv ℂ F q v) = (A * G * F q)⁻¹ * (A * (Y * (G * F q))) - W := by
    rw [Matrix.mul_assoc A G (matrix_fderiv _ _ _ _), e1, Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc A _ W, ← Matrix.mul_assoc A G,
      nonsing_inv_mul_cancel_left _ _ u.isUnit]
  rw [c2 q rfl, d1, d2, a2 q rfl, k_leq_R_bound q rfl, e1, e2, trace_sub, trace_mul_comm, z]
  generalize (A * G * F q)⁻¹ = R
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc, and_true]
  abel
end
section
variable {E l m n : Type} [Fintype m] {S : Subring ((E → ℂ) × (E → ℂ))}
def symplectic_family_condition (S : Subring ((E → ℂ) × (E → ℂ))) (F F' : E → Matrix l n ℂ) : Prop := ∀ i j, ((F · i j), (F' · i j)) ∈ S
theorem symplectic_family_condition.mul {F F' : E → Matrix l m ℂ} {G G' : E → Matrix m n ℂ} (h : symplectic_family_condition S F F') (k : symplectic_family_condition S G G') :
    symplectic_family_condition S (fun q => F q * G q) fun q => F' q * G' q := fun i j => by
  convert S.sum_mem fun l (_ : l ∈ Finset.univ) => mul_mem (h i l) (k l j) using 1
  ext q <;> simp [mul_apply, Prod.fst_sum, Prod.snd_sum]
theorem symplectic_family_condition.transpose_2 {F F' : E → Matrix m m ℂ} (h : symplectic_family_condition S F F') : (fun q => (F q).trace, fun q => (F' q).trace) ∈ S := by
  convert S.sum_mem fun l (_ : l ∈ Finset.univ) => h l l using 1
  ext q <;> simp [trace, Prod.fst_sum, Prod.snd_sum]
end
variable {D : data_bundle_almost_complex_lattice_automorphic} (K : matrix_inverse_data D) (property_N : N.structural_axioms)

theorem K_is_rational (s : Set (ℂ × (Fin K.N → ℂ))) : matrix_analytic_on ℂ K.special_theta_set s := ((subfield_containment_holds ℂ _ s).1 _ _ _ _ _ (fun i j _ _ =>
  is_polynomial_function_analytic_geometry_and_lie_algebra.e2 (analytic_at_iff_subalgebra_membership.2 ((group_action_analytic_solution.analytic_matrix_valued_functions.linear_combination_of_evaluations K.B.mulVecLin _).comp analyticAt_snd)) i j) (constant_matrix_analytic _)).1
include property_N
theorem K_derivative_formula (p q : ℂ × (Fin K.N → ℂ)) : matrix_fderiv ℂ K.special_theta_set p q = D.e2 (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) * K.B.map star := by
  have c : ad D.L ℂ (K.B *ᵥ q.2) * ad D.L ℂ (K.B *ᵥ p.2) = ad D.L ℂ (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) := by
    rw [← sub_eq_zero, ← L.ad_antisymmetry_lie_algebra_adjoint_properties, ad_L_eigenvectors_orthogonal (pm_y0_B_v_eq_B_v K _) (pm_y0_B_v_eq_B_v K _), L.ad_zero_simultaneous_diagonalization_lie]
  have t := three_way_shifted_sum c (multiplicative_map_preserves_nilpotent property_N (pm_y0_B_v_eq_B_v K _)) (by rw [← L.ad_additive_adjoint_structure_constants, ← mulVec_add, multiplicative_map_preserves_nilpotent property_N (pm_y0_B_v_eq_B_v K _)])
    (by rw [← L.ad_subtractive_simultaneous_diagonalization_lie, ← mulVec_sub, multiplicative_map_preserves_nilpotent property_N (pm_y0_B_v_eq_B_v K _)])
  have e : ∀ s : ℂ, D.e2 (K.B *ᵥ (p.2 + s • q.2)) = D.e2 (K.B *ᵥ p.2) + s • (D.e2 (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) +
      s • ((2 : ℂ)⁻¹ • ad D.L ℂ (K.B *ᵥ q.2) ^ 2)) := fun s => by
    simp only [data_bundle_almost_complex_lattice_automorphic.e2, mulVec_add, mulVec_smul, L.ad_additive_adjoint_structure_constants, L.ad_smul_linear_bilinear_symplectic_bounds, sq, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      one_mul, c, mul_assoc, t]
    module
  generalize D.e2 (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) = M at e ⊢
  generalize (2 : ℂ)⁻¹ • ad D.L ℂ (K.B *ᵥ q.2) ^ 2 = M' at e
  ext i a
  refine (N.matrix_regularity_and_sqrt.finite_dimensional_join (c := K.special_theta_set p i a) (ψ := fun s => (M * K.B.map star) i a + s * (M' * K.B.map star) i a)
    (K_is_rational K {p} i a p rfl).differentiableAt (by fun_prop) fun s => ?_).trans (by simp)
  rw [matrix_inverse_data.special_theta_set, Prod.snd_add, Prod.smul_snd, e, Matrix.add_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul]
  rfl
theorem K_V_action_formula (x : ℂ × vec_2 D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) : matrix_fderiv ℂ K.special_theta_set p (K.V x p) =
    ad D.L ℂ x.2 * K.special_theta_set p - K.special_theta_set p * (K.A.map star * (ad D.L ℂ x.2 * K.special_theta_set p)) ∧
    (K.V x p).1 = p.1 * (x.1 - (K.A.map star * (ad D.L ℂ x.2 * K.special_theta_set p)).trace) := by
  obtain ⟨p1, p2⟩ := star_matrix_relations K
  have i := mul_eq_one_comm.1 (group_action_analytic_solution.polynomial_data_structure.e2_product_one D.mem (N.matrix_regularity_and_sqrt.conjugate_eigenvector_eigenvalue_neg_I (N.matrix_regularity_and_sqrt.uniform_ball zero_mem_V) (pm_y0_B_v_eq_B_v K p.2)))
  rw [K_derivative_formula K property_N, V_explicit_formula, B_mul_eq_pm_y0]
  have g := ((property_N D).1 _ (multiplicative_map_preserves_nilpotent property_N (pm_y0_B_v_eq_B_v K p.2))).2 (D.e2 (-(K.B *ᵥ p.2)) *ᵥ x.2)
  rw [mulVec_mulVec, i, one_mulVec] at g
  generalize D.e2 (-(K.B *ᵥ p.2)) *ᵥ x.2 = b at g ⊢
  have m : D.pm D.y₀ *ᵥ D.pm D.y₀ *ᵥ b = D.pm D.y₀ *ᵥ b := by rw [← B_mul_eq_pm_y0 K b, pm_y0_B_v_eq_B_v]
  have k := pm_v_anihilation_idempotent zero_mem_V (Z := b - D.pm D.y₀ *ᵥ b) (by rw [mulVec_sub, m, sub_self])
  have pb : D.filter_add_step D.y₀ * K.B.map star = K.B.map star := by rw [p1, Matrix.mul_assoc, p2, Matrix.mul_one]
  have ae : K.A.map star * D.e2 (K.B *ᵥ p.2) = K.A.map star := by
    have : K.A.map star * D.filter_add_step D.y₀ = K.A.map star := by rw [p1, ← Matrix.mul_assoc, p2, Matrix.one_mul]
    rw [← this, Matrix.mul_assoc, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.mul_e2_eq_self zero_mem_V (pm_y0_B_v_eq_B_v K _)]
  replace k := congrArg (· * K.B.map star) k
  simp only [Matrix.mul_assoc, pb] at k
  rw [← Matrix.mul_assoc, L.ad_subtractive_simultaneous_diagonalization_lie, mul_sub, annihilates_invariant m, sub_zero, Matrix.sub_mul, p1] at k
  simp only [Matrix.mul_assoc] at k
  rw [matrix_inverse_data.special_theta_set, ← Matrix.mul_assoc (ad D.L ℂ x.2), ← g, Matrix.mul_assoc _ (ad D.L ℂ b), ← Matrix.mul_assoc (K.A.map star), ae,
    Matrix.mul_assoc _ (K.B.map star), k, ← Matrix.mul_sub, sub_sub_cancel, Matrix.mul_assoc]
  refine ⟨rfl, congrArg (fun t => p.1 * (x.1 - t)) ?_⟩
  change (D.filter_add_step D.y₀ * ad D.L ℂ b).trace = _
  rw [p1, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

omit K in
theorem special_theta_set (ch : N.arc_relation_property) : frobenius_lift_theta_axioms_bundle := by
  intro D K c n
  have u := c.ok.2.2.1.1
  have f_i_nonzero : ∀ y ∈ D.X, ∀ s, K.special_theta_set (s, K.cd y) = matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E D y * K.B.map star := fun y hy s =>
    congrArg (D.e2 · * K.B.map star) (K.bij.2 y hy).2.2
  obtain ⟨Λ, l1, choice_q_H_pi_bound⟩ : ∃ Λ : Matrix (Fin K.N) (Fin K.N) ℂ, K.lam c = c.s * det Λ ∧ (K.special_theta_set (1, K.cd c.y)).map c.σ = c.h⁻¹ * K.special_theta_set (c.s, K.cd c.y') * Λ :=
    ⟨_, rfl, by rw [f_i_nonzero _ c.ok.1, f_i_nonzero _ c.ok.2.1, Matrix.mul_assoc c.h⁻¹, ← param_matrix K c property_N ch, nonsing_inv_mul_cancel_left _ _ u]⟩
  have m_divisible_by_three : n (c.s, K.cd c.y') * Λ = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc c.h⁻¹, ← choice_q_H_pi_bound, ← base_case_zero_index, f_i_nonzero _ c.ok.1, (matrix_flow_and_coordinate_transform.special_theta_set K property_N ch c.ok.1).2.2, reflexivity]
  have choice_cp_log_q_bound : (n (c.s, K.cd c.y')).det * Λ.det = 1 := by rw [← det_mul, m_divisible_by_three, det_one]
  have n0 := left_ne_zero_of_mul_eq_one choice_cp_log_q_bound
  have analytic : ∀ q, AnalyticAt ℂ (fun p => (n p).det) q := fun q =>
    ((subfield_containment_holds ℂ _ {q}).2.2 _ _ (mul_inv_bound _ (K_is_rational K _)).1).1 q rfl
  have R := fun q => conjugation_rationality_and_fderiv_formula ((K.A.map star).map c.σ) c.h⁻¹ (K_is_rational K {q})
  have g : ∀ x, c.h⁻¹ * ad D.L ℂ (c.τ x).2 = (ad D.L ℂ x.2).map c.σ * c.h⁻¹ := fun x => by
    have := c.ok.2.2.1.2 (c.σ ∘ x.2)
    rw [← mul_nonsing_inv_cancel_right _ (ad D.L ℂ (c.τ x).2) u, compatible_data.τ, ← this, mul_assoc, nonsing_inv_mul_cancel_left _ _ u]
    exact congrArg (· * _) (map_ad_map (c.σ : ℂ →+* ℂ) x.2)
  have ev := (analytic _).continuousAt.eventually_ne n0
  obtain ⟨T, hT⟩ : ∃ T : Set ((ℂ × (Fin K.N → ℂ) → ℂ) × (ℂ × (Fin K.N → ℂ) → ℂ)), ∀ P : _ → Prop, (∀ a ∈ T, P a) ↔
      (∀ a, P (fun _ => a, fun _ => c.σ a)) ∧ (∀ i a, P ((K.special_theta_set · i a), fun p => (c.h⁻¹ * K.special_theta_set p * (n p)⁻¹) i a)) ∧
        P (Prod.fst, fun p => p.1 / ((n p).det * K.lam c)) :=
    ⟨{b | (∃ a, _ = b) ∨ (∃ i a, _ = b) ∨ _ = b}, fun P => ⟨fun h => ⟨fun a => h _ (.inl ⟨a, rfl⟩),
      fun i a => h _ (.inr (.inl ⟨i, a, rfl⟩)), h _ (.inr (.inr rfl))⟩, fun h b m =>
        m.elim (fun ⟨a, e⟩ => e ▸ h.1 a) fun m => m.elim (fun ⟨i, a, e⟩ => e ▸ h.2.1 i a) fun e => e ▸ h.2.2⟩⟩
  obtain ⟨t1, t2, sum_bounded_by_next_growth⟩ := (hT (· ∈ Subring.closure T)).1 fun _ h => Subring.subset_closure h
  have m1 := fun x : vec_2 D.n ℂ => symplectic_family_condition.mul (F := fun _ => ad D.L ℂ x) (F' := fun _ => (ad D.L ℂ x).map c.σ) (fun i j => t1 _) t2
  have double_poly_map := fun x => symplectic_family_condition.mul (F := fun _ => K.A.map star) (F' := fun _ => (K.A.map star).map c.σ) (fun i j => t1 _) (m1 x)
  refine ⟨n0, ((hT fun a => K.G c a.1 a.2).1 ((frechet_analytic_derivatives.analytic_continuation_relation_proof _ _ K.V (V_analytic_at K) _ _ _ _).2.2.2.1 T ((hT _).2 ⟨fun a =>
    ⟨analyticAt_const, analyticAt_const, rfl, fun x => ⟨0, zero_mem _, .of_eq (frechet_analytic_derivatives.single_var_derivative_of_const a), .of_eq (frechet_analytic_derivatives.single_var_derivative_of_const _)⟩⟩,
    fun i a => ⟨K_is_rational K {_} i a _ rfl, (R _ n0).1 i a _ rfl, ?_, fun x => ⟨_, sub_mem (m1 x.2 i a) (symplectic_family_condition.mul t2 (double_poly_map x.2) i a),
      .of_forall fun q => congrFun₂ (K_V_action_formula K property_N x q).1 i a, ev.mono fun q h =>
        congrFun₂ ((R q h).2 _ _ _ _ (g x) (K_V_action_formula K property_N _ q).1 _ rfl).1 i a⟩⟩,
    analyticAt_fst, analyticAt_fst.div ((analytic _).mul analyticAt_const) ?_, ?_, fun x => ⟨_, mul_mem sum_bounded_by_next_growth (sub_mem (t1 x.1) (double_poly_map x.2).transpose_2),
      .of_forall fun q => (DFunLike.congr_fun fderiv_fst (K.V x q)).trans (K_V_action_formula K property_N x q).2, ev.mono fun q h => ?_⟩⟩))).2⟩
  · exact (congrFun₂ choice_q_H_pi_bound i a).trans (by rw [← inv_eq_right_inv m_divisible_by_three])
  · exact l1 ▸ mul_ne_zero n0 (mul_ne_zero c.ok.2.2.2.1 (right_ne_zero_of_mul_eq_one choice_cp_log_q_bound))
  · change c.σ 1 = c.s / _
    rw [l1, mul_left_comm, choice_cp_log_q_bound, mul_one, div_self c.ok.2.2.2.1, map_one]
  have := coeff_is_integral (k := 1) ((K.lam c)⁻¹ • ContinuousLinearMap.fst ℂ ℂ _).differentiableAt (analytic q).differentiableAt h (K.V (c.τ x) q)
  rw [ContinuousLinearMap.fderiv, ((R q h).2 _ _ _ _ (g x) (K_V_action_formula K property_N _ q).1 _ rfl).2, mul_div_cancel_left₀ _ h] at this
  refine ((congrArg (fderiv ℂ · q _) (funext fun p => show p.1 / (_ * _) = _ * p.1 / _ ^ 1 by ring)).trans this).trans ?_
  change (_ * (K.V (c.τ x) q).1 - _ * (_ * q.1)) / _ = q.1 / ((n q).det * K.lam c) * ((c.τ x).1 - trace ((K.A.map star).map c.σ *
    ((ad D.L ℂ x.2).map c.σ * (c.h⁻¹ * K.special_theta_set q * ((K.A.map star).map c.σ * c.h⁻¹ * K.special_theta_set q)⁻¹))))
  rw [(K_V_action_formula K property_N _ q).2]
  push_cast
  ring

end almost_complex_lattice_automorphic.galois_descent_framework.matrix_rationality_and_frobenius_lift
