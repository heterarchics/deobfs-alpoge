import Proofs.analytic_derivations_independence
import Proofs.jacobian_inverse_subalgebra

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.G
open Matrix Filter Topology almost_complex_lattice_automorphic.group_action_analytic_solution matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra.good_uniformization_hypotheses
open MvPolynomial (eval rename)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)

namespace projection_idempotent_evaluation
theorem idempotent_unit_inverse_commute {n : ℕ} {P A : sq_matrix n ℂ} (hP : P * P = P) (u : IsUnit A.det) (h : (1 - P) * A * P = 0) :
    (1 - P) * A⁻¹ * P = 0 := by
  have st : ∀ B ∈ LinearMap.ker (LinearMap.mulLeftRight ℂ (1 - P, P)),
      LinearMap.mulLeft ℂ A B ∈ LinearMap.ker (LinearMap.mulLeftRight ℂ (1 - P, P)) := fun B (e : (1 - P) * B * P = 0) => by
    rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at e
    show (1 - P) * (A * B) * P = 0
    rw [← mul_assoc, mul_assoc _ B, e, ← mul_assoc, h, zero_mul]
  obtain ⟨B, e⟩ := LinearMap.surjective_of_injective (f := (LinearMap.mulLeft ℂ A).restrict st) (fun B B' e =>
    Subtype.ext (((isUnit_iff_isUnit_det A).2 u).mul_left_cancel (congrArg Subtype.val e)))
    ⟨1, show (1 - P) * 1 * P = 0 by rw [mul_one, sub_mul, one_mul, hP, sub_self]⟩
  rw [inv_eq_right_inv (show A * B.1 = 1 from congrArg Subtype.val e)]
  exact B.2

theorem sigma_w_bound {D : data_bundle_almost_complex_lattice_automorphic} (ch : N.arc_relation_property) (aut : N.structural_axioms) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) {G : sq_matrix D.n ℂ} (u : IsUnit G.det)
    (h : (1 - D.filter_add_step y) * G * D.filter_add_step D.y₀ = 0) :
    D.filter_add_step D.y₀ * G⁻¹ * D.filter_add_step y = G⁻¹ * D.filter_add_step y ∧ D.filter_add_step y * G⁻¹⁻¹ * D.filter_add_step D.y₀ = G⁻¹⁻¹ * D.filter_add_step D.y₀ := by
  have a := chordal_function_identity ch aut hy
  have b := ((aut D).1 _ (((aut D).2.2 _ polynomial_data_structure.y0_in_X_adjoint_action_invariant_subspace).2.1 (-D.co D.y₀ y) (by
    rw [mulVec_neg, (((ch D).1 _ polynomial_data_structure.y0_in_X_adjoint_action_invariant_subspace).2 y hy).1]))).1
  generalize D.e2 (-D.co D.y₀ y) = E at a b
  rw [sub_mul, sub_mul, one_mul, sub_eq_zero] at h
  refine ⟨?_, by rw [nonsing_inv_nonsing_inv _ u, ← h]⟩
  have c := idempotent_unit_inverse_commute (A := E * G) (polynomial_data_structure.idempotent_padic_matrix_lie_algebra D.mem) (det_mul E G ▸ b.mul u) (by
    rw [← mul_assoc, mul_assoc _ G, h, ← mul_assoc, ← mul_assoc, a, zero_mul, zero_mul])
  rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at a
  have d := congrArg (· * (E * D.filter_add_step y)) c
  simp only [zero_mul] at d
  rw [mul_assoc, ← a, Matrix.mul_inv_rev, mul_assoc, mul_assoc, nonsing_inv_mul_cancel_left _ _ b, sub_mul, one_mul,
    sub_eq_zero, ← mul_assoc] at d
  exact d.symm

theorem phi_preserves_bracket {A κ : Type} [Fintype κ] {θ : A → κ → ℂ} {c₀ : κ} {y : A} (n : θ y c₀ ≠ 0) {Q : MvPolynomial κ ℂ} {w : ℕ}
    (q : Q.IsHomogeneous w) : eval (θ y) Q = θ y c₀ ^ w * eval (matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ y) Q := by
  rw [← theta_series_lie_algebra.good_uniformization_hypotheses.hom_preserves_smul q]
  exact congrArg (eval · Q) (funext fun k => (mul_div_cancel₀ _ n).symm)

theorem mvpoly_vanishes_on_torus {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} (m : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting X θ 𝒯) {c₀ : κ}
    {T : Finset κ} (hT : T ∈ 𝒯) {h : MvPolynomial κ ℂ} {w : ℕ} (q : h.IsHomogeneous w)
    (h0 : ∀ x, eval x h ≠ 0 → x c₀ ≠ 0 ∧ ∏ i ∈ T, x i ≠ 0) (z : Option κ → ℂ)
    (hz : ∀ f, (∀ y ∈ X, eval (θ y) h ≠ 0 → eval (optional_eval_inverse θ c₀ h y) f = 0) → eval z f = 0) :
    ∃ y ∈ X, eval (θ y) h ≠ 0 ∧ optional_eval_inverse θ c₀ h y = z := by
  have r : ∀ y P, eval (optional_eval_inverse θ c₀ h y) (rename some P) = eval (matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ y) P := fun y P => MvPolynomial.eval_rename _ _ _
  have a1 := hz (.X (some c₀) - 1) fun y _ n => by
    rw [map_sub, map_one, MvPolynomial.eval_X, sub_eq_zero]
    exact div_self (h0 _ n).1
  have a2 := hz (rename some h * .X none - 1) fun y _ n => by
    rw [map_sub, map_one, map_mul, MvPolynomial.eval_X, r, sub_eq_zero]
    exact mul_inv_cancel₀ (right_ne_zero_of_mul (phi_preserves_bracket (h0 _ n).1 q ▸ n))
  rw [map_sub, map_one, sub_eq_zero] at a1 a2
  rw [map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_X] at a2
  rw [MvPolynomial.eval_X] at a1
  have a3 := left_ne_zero_of_mul_eq_one a2
  obtain ⟨y, hy, s, -, e⟩ := m.image (z ∘ some) (fun e => (h0 _ a3).1 (congrFun e c₀)) ⟨T, hT, (h0 _ a3).2⟩
    fun k P p v => (MvPolynomial.eval_rename _ _ _).symm.trans (hz _ fun y hy n => (r y P).trans
      ((mul_eq_zero.1 ((phi_preserves_bracket (h0 _ n).1 p).symm.trans (v y hy))).resolve_left (pow_ne_zero _ (h0 _ n).1)))
  have a_le_t_minus_invR_times_J_with_Q : matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ y = z ∘ some := funext fun k => by
    rw [e, eq_inv_of_mul_eq_one_left ((congrFun e c₀).symm.trans a1)]
    exact div_eq_inv_mul _ _
  refine ⟨y, hy, right_ne_zero_of_mul (theta_series_lie_algebra.good_uniformization_hypotheses.hom_preserves_smul q s (θ y) ▸ e ▸ a3), funext ?_⟩
  rintro (_ | k)
  · exact (congrArg (fun x => (eval x h)⁻¹) a_le_t_minus_invR_times_J_with_Q).trans (eq_inv_of_mul_eq_one_right a2).symm
  · exact congrFun a_le_t_minus_invR_times_J_with_Q k
end projection_idempotent_evaluation

open projection_idempotent_evaluation in
theorem gl_int_to_matrix_R (ch : N.arc_relation_property) (aut : N.structural_axioms) (intertwining_smul : matrix_entrywise_analytic_complex_structure_analytic_matrices.equivariance_of_matrix_family) (product_height : m_property) (growth_rate_existence : jacobian_determinant_bound_group_action_analytic_solution) : parametric_solver_property := by
  intro D M κ _ θ 𝒯 hM h3 hB c y₁ hy₁
  classical
  obtain ⟨𝓗, hH, shift_deriv, -, jet_implies⟩ := product_height D c
  have pi_type_subset := fun v boolean_component_weight => (c.bij.1 v boolean_component_weight).1
  obtain ⟨a, idempotent_commutes_with_a⟩ : ∃ a : D.tag_of M → (Fin c.N → ℂ) → Fin c.N → ℂ, ∀ γ, a γ = fun v => c.cd (multiplicative_action_instance γ.1 (c.pt v)) :=
    ⟨_, fun _ => rfl⟩
  have pa : ∀ γ, ∀ v ∈ c.Ω, a γ v ∈ c.Ω ∧ c.pt (a γ v) = multiplicative_action_instance γ.1 (c.pt v) ∧ DifferentiableAt ℂ (a γ) v := fun γ v boolean_component_weight => by
    have := c.bij.2 _ (polynomial_data_structure.group_action_preserves_subset (polynomial_data_structure.membership_implies_condition γ.2) (pi_type_subset v boolean_component_weight))
    rw [idempotent_commutes_with_a]
    exact ⟨this.1, this.2.1, (c.jet_implies _ (polynomial_data_structure.membership_implies_condition γ.2) v boolean_component_weight).differentiableAt⟩
  have analytic : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F c.Ω := fun F h =>
    ((jet_implies _).1 ((hH F).1 h).1).congr c.op.1 fun v boolean_component_weight => congrArg F (c.bij.1 v boolean_component_weight).2
  have up : ∀ φ ∈ D.tempered_analytic_functions, (fun v => φ (c.pt v)) ∈ 𝓗 := fun φ h =>
    (hH _).2 (membership_preserved_on_X h fun y hy => congrArg φ (c.bij.2 y hy).2.1)
  have h_aeval : ∀ k, (fun v => θ (c.pt v) k) ∈ 𝓗 := fun k => up _ (hB.jet_implies k)
  obtain ⟨v1, hv1, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y₁ := ⟨_, (c.bij.2 _ hy₁).1, (c.bij.2 _ hy₁).2.1⟩
  obtain ⟨c₀, t0⟩ := Function.ne_iff.1 (hB.model.ne _ hy₁)
  obtain ⟨T, hT, t1⟩ := hB.model.Z_F_family _ hy₁
  obtain ⟨f, inj⟩ := p_adic_lift_bound hB (fun k => analytic _ (h_aeval k)) hv1 t0
  obtain ⟨k₀, kappa_injective, full⟩ := hB.full
  have f1 : ∀ {w φ}, D.symplectic_change_of_basis M w φ → ∀ γ, ∀ v ∈ c.Ω, φ (c.pt (a γ v)) = D.twisted_determinant (integer_cast_bound_at_level D γ.1) (c.pt v) ^ w * φ (c.pt v) :=
    fun h γ v boolean_component_weight => by rw [(pa γ v boolean_component_weight).2.1]; exact h.2 _ γ.2 _ (pi_type_subset v boolean_component_weight)
  have f2 : ∀ w, ∀ F ∈ 𝓗, (∀ γ, ∀ v ∈ c.Ω, F (a γ v) = (D.twisted_determinant (integer_cast_bound_at_level D γ.1) (c.pt v) ^ k₀) ^ w * F v) →
      ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous w ∧ ∀ v ∈ c.Ω, F v = eval (θ (c.pt v)) Q := fun w F x x' => by
    obtain ⟨Q, q_bracket_bound, pm_identity⟩ := (full w fun y => F (c.cd y)).1 ⟨(hH F).1 x, fun γ hγ y hy => by
      have := x' ⟨γ, hγ⟩ _ (c.bij.2 y hy).1
      simp only [idempotent_commutes_with_a, (c.bij.2 y hy).2.1, ← pow_mul] at this
      exact this⟩
    exact ⟨Q, q_bracket_bound, fun v boolean_component_weight => (congrArg F (c.bij.1 v boolean_component_weight).2).symm.trans (pm_identity _ (pi_type_subset v boolean_component_weight))⟩
  have h_fintype : ∀ k, D.symplectic_change_of_basis M k₀ fun y => θ y k := fun k => mul_one k₀ ▸ (full 1 _).2
    ⟨.X k, MvPolynomial.isHomogeneous_X ℂ k, fun y _ => (MvPolynomial.eval_X k).symm⟩
  have term_frggho : ∀ k γ, ∀ v ∈ c.Ω, θ (c.pt (a γ v)) k = D.twisted_determinant (integer_cast_bound_at_level D γ.1) (c.pt v) ^ k₀ * θ (c.pt v) k := fun k => f1 (h_fintype k)
  have ring_int_embedding : ∀ γ : D.tag_of M, ∀ v ∈ c.Ω, D.twisted_determinant (integer_cast_bound_at_level D γ.1) (c.pt v) ^ k₀ ≠ 0 := fun γ v boolean_component_weight z =>
    hB.model.ne _ (pi_type_subset _ (pa γ v boolean_component_weight).1) (funext fun k => (term_frggho k γ v boolean_component_weight).trans (by rw [z, zero_mul]; rfl))
  obtain ⟨j, tower_fixed_subgroup, g1, g2, eta2_over_eta3_cubed⟩ := ((tendsto_id.const_mul_atTop' kappa_injective).eventually (intertwining_smul D M hM h3 _ hy₁)).exists
  have analytic_zeta_polynomial_dependence_result : ∀ γ, ∀ v ∈ c.Ω, tower_fixed_subgroup (c.pt (a γ v)) = (D.twisted_determinant (integer_cast_bound_at_level D γ.1) (c.pt v) ^ k₀) ^ j • (integer_cast_bound_at_level D γ.1 * tower_fixed_subgroup (c.pt v)) :=
    fun γ v boolean_component_weight => by rw [(pa γ v boolean_component_weight).2.1, ← pow_mul]; exact (eta2_over_eta3_cubed _ (pi_type_subset v boolean_component_weight)).2 _ γ.2
  have mG : matrix_meromorphic_entries 𝓗 fun v => tower_fixed_subgroup (c.pt v) := fun i l => up _ (g1 i l)
  have level_c_preservation : ∀ γ : D.tag_of M, (integer_cast_bound_at_level D γ.1).det ^ 2 = 1 := fun γ => by
    rw [integer_cast_bound_at_level, ← Int.cast_det, ← Int.cast_pow, Int.isUnit_sq (Matrix.isUnits_det_units _), Int.cast_one]
  obtain ⟨x, hx⟩ : ∃ x : κ → (Fin c.N → ℂ) → ℂ, ∀ k v, x k v = θ (c.pt v) k * (θ (c.pt v) c₀)⁻¹ := ⟨_, fun _ _ => rfl⟩
  have neg_twice_imag_part : ∀ v k, matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (c.pt v) k = x k v := fun v k => (div_eq_mul_inv _ _).trans (hx k v).symm
  have evaluated_family_in_kernel : ∀ γ, ∀ v ∈ c.Ω, matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (c.pt (a γ v)) = matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (c.pt v) := fun γ v boolean_component_weight => funext fun k => by
    rw [matrix_quadratic_form_bounds.F.proportional_entries_from, term_frggho _ γ v boolean_component_weight, term_frggho _ γ v boolean_component_weight, mul_div_mul_left _ _ (ring_int_embedding γ v boolean_component_weight)]; rfl
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J : (Fin c.N → ℂ) → Matrix (Fin c.N) (Fin c.N) ℂ, ∀ v k p,
    J v k p = fderiv ℂ (x (f k)) v (Pi.single p 1) := ⟨fun v => of _, fun _ _ _ => rfl⟩
  have twist_map : ∀ (φ : (Fin c.N → ℂ) → ℂ) v w, fderiv ℂ φ v w = ∑ p, fderiv ℂ φ v (Pi.single p 1) * w p := fun φ v w => by
    conv_lhs => rw [pi_eq_sum_univ' w, map_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have option_eval_selector : ∀ v w k, fderiv ℂ (x (f k)) v w = (J v *ᵥ w) k := fun v w k =>
    (twist_map _ v w).trans (Finset.sum_congr rfl fun p _ => by rw [← left_kernel_of_one_minus_eps])
  have embed_single_coord : ∀ k, ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 → AnalyticAt ℂ (x k) v := fun k v boolean_component_weight n => by
    rw [funext (hx k)]
    exact (analytic _ (h_aeval _) v boolean_component_weight).mul ((analytic _ (h_aeval _) v boolean_component_weight).inv n)
  obtain ⟨special_element_condition_special_element_closure_congruence, mem_sup_iff_sub_mul, lift_p_exists, embed_torsion⟩ : ∃ special_element_condition_special_element_closure_congruence ∈ 𝓗, (∀ γ, ∀ v ∈ c.Ω, special_element_condition_special_element_closure_congruence (a γ v) = D.twisted_determinant (integer_cast_bound_at_level D γ.1) (c.pt v) ^ ((c.N + 1) * k₀ + 1) * special_element_condition_special_element_closure_congruence v) ∧
      ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 → special_element_condition_special_element_closure_congruence v = θ (c.pt v) c₀ ^ (c.N + 1) * (J v).det := by
    have := growth_rate_existence D c M k₀ (fun i y => θ y (Fin.cons (α := fun _ => κ) c₀ f i)) fun i => h_fintype _
    refine ⟨_, up _ this.1, f1 this, fun v boolean_component_weight n => ?_⟩
    beta_reduce
    rw [(c.bij.1 v boolean_component_weight).2]
    refine wronskian_det_formula _ (fun k => x (f k) v) _ _ rfl fun k => congrArg₂ (Fin.cons (α := fun _ => ℂ)) (by rw [hx, inv_mul_cancel_right₀ n]; rfl)
      (funext fun p => ?_)
    have a0 := analytic _ (h_aeval c₀) v boolean_component_weight
    have : (fun y => θ (c.pt y) (f k)) =ᶠ[𝓝 v] (fun y => θ (c.pt y) c₀) * x (f k) :=
      (a0.continuousAt.eventually_ne n).mono fun y hy => by rw [Pi.mul_apply, hx, mul_comm, inv_mul_cancel_right₀ hy]
    rw [left_kernel_of_one_minus_eps]
    exact (congrArg (· (Pi.single p 1)) (this.fderiv_eq.trans (fderiv_mul a0.differentiableAt
      (embed_single_coord _ v boolean_component_weight n).differentiableAt)) :)
  obtain ⟨P, p1, p2⟩ := f2 (j * D.n * 2 + ((c.N + 1) * k₀ + 1)) _ (mul_mem (pow_mem mG.det 2) (pow_mem mem_sup_iff_sub_mul k₀))
    fun γ v boolean_component_weight => by
      simp only [Pi.mul_apply, Pi.pow_apply, analytic_zeta_polynomial_dependence_result γ v boolean_component_weight, det_smul, det_mul, Fintype.card_fin, mul_pow, level_c_preservation, lift_p_exists γ v boolean_component_weight]
      ring
  obtain ⟨w, hp, hw, h0, mul_height_exp_bound_algebraic_dependence_transfer_3, paired_weight_bracket_h_e_o⟩ : ∃ (w : ℕ) (hp : MvPolynomial κ ℂ), hp.IsHomogeneous w ∧
      (∀ x, eval x hp ≠ 0 → x c₀ ≠ 0 ∧ ∏ i ∈ T, x i ≠ 0) ∧ (fun v => eval (θ (c.pt v)) hp) ∈ 𝓗 ∧ ∀ v ∈ c.Ω,
        eval (θ (c.pt v)) hp = (tower_fixed_subgroup (c.pt v)).det ^ 2 * special_element_condition_special_element_closure_congruence v ^ k₀ * (θ (c.pt v) c₀ * ∏ i ∈ T, θ (c.pt v) i) := by
    have q := p1.mul ((MvPolynomial.isHomogeneous_X ℂ c₀).mul (MvPolynomial.IsHomogeneous.prod T (fun i => .X i)
      (fun _ => 1) fun i _ => MvPolynomial.isHomogeneous_X ℂ i))
    refine ⟨_, _, q, fun x n => ?_, up _ ((full _ _).2 ⟨_, q, fun _ _ => rfl⟩).1, fun v boolean_component_weight => ?_⟩
    · simp only [map_mul, map_prod, MvPolynomial.eval_X] at n
      exact mul_ne_zero_iff.1 (right_ne_zero_of_mul n)
    · simp only [map_mul, map_prod, MvPolynomial.eval_X, ← p2 v boolean_component_weight, Pi.mul_apply, Pi.pow_apply]
  clear p1 p2 lift_p_exists h_fintype f1 full
  have log_house : ∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt (a γ v))) hp = (D.twisted_determinant (integer_cast_bound_at_level D γ.1) (c.pt v) ^ k₀) ^ w * eval (θ (c.pt v)) hp :=
    fun γ v boolean_component_weight => by
      rw [← theta_series_lie_algebra.good_uniformization_hypotheses.hom_preserves_smul hw]
      exact congrArg (eval · hp) (funext fun k => term_frggho k γ v boolean_component_weight)
  have lie_subalgebra_construction : ∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → eval (θ (c.pt (a γ v))) hp ≠ 0 := fun γ v boolean_component_weight n =>
    log_house γ v boolean_component_weight ▸ mul_ne_zero (pow_ne_zero _ (ring_int_embedding γ v boolean_component_weight)) n
  obtain ⟨𝓠, le, q_bracket_bound, pm_identity⟩ := uniform_ratio_holds c.op.1 analytic shift_deriv mul_height_exp_bound_algebraic_dependence_transfer_3
  have poly : ∀ φ ∈ 𝓠, (∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → φ (a γ v) = φ v) → ∃ A, ∀ v ∈ c.Ω,
      eval (θ (c.pt v)) hp ≠ 0 → φ v = eval (optional_eval_inverse θ c₀ hp (c.pt v)) A := fun φ m i => by
    obtain ⟨e, F, mF, lift_upper_half_plane⟩ := (q_bracket_bound _ m).2.2
    obtain ⟨Q, r1, r2⟩ := f2 (w * (e + 1)) _ (mul_mem mF mul_height_exp_bound_algebraic_dependence_transfer_3) fun γ v boolean_component_weight => by
      rw [Pi.mul_apply, Pi.mul_apply]
      by_cases n : eval (θ (c.pt v)) hp = 0
      · simp [log_house γ v boolean_component_weight, n]
      · rw [← lift_upper_half_plane v boolean_component_weight n, ← lift_upper_half_plane _ (pa γ v boolean_component_weight).1 (lie_subalgebra_construction γ v boolean_component_weight n), i γ v boolean_component_weight n, log_house γ v boolean_component_weight, pow_mul _ w]
        ring
    refine ⟨rename some Q * .X none ^ (e + 1), fun v boolean_component_weight n => ?_⟩
    have n0 := (h0 _ n).1
    have minimum_exponential_sum_implies_zero_derivative := r2 v boolean_component_weight
    rw [Pi.mul_apply, ← lift_upper_half_plane v boolean_component_weight n, phi_preserves_bracket n0 r1, mul_assoc, ← pow_succ, phi_preserves_bracket n0 hw, mul_pow, pow_mul, mul_left_comm] at minimum_exponential_sum_implies_zero_derivative
    rw [map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_rename]
    show _ = eval (matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (c.pt v)) Q * (eval (matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (c.pt v)) hp)⁻¹ ^ (e + 1)
    rw [← mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ n0)) minimum_exponential_sum_implies_zero_derivative, inv_pow,
      mul_inv_cancel_right₀ (pow_ne_zero _ (right_ne_zero_of_mul (phi_preserves_bracket n0 hw ▸ n)))]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero kappa_injective.ne'
  have n1 : ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → (tower_fixed_subgroup (c.pt v)).det ≠ 0 ∧ IsUnit (J v).det := fun v boolean_component_weight n => by
    have := mul_ne_zero_iff.1 (left_ne_zero_of_mul (paired_weight_bracket_h_e_o v boolean_component_weight ▸ n))
    exact ⟨fun e => this.1 (by rw [e, sq, zero_mul]), Ne.isUnit fun e => this.2 (by
      rw [embed_torsion v boolean_component_weight (h0 _ n).1, e, mul_zero, pow_succ, mul_zero])⟩
  have m0 := le (h_aeval c₀)
  have m1 := le mG.det
  have double_poly_map := le mem_sup_iff_sub_mul
  have image_in_domain := le (prod_mem (t := T) fun i _ => h_aeval i)
  have ad_J_is_idempotent_cubed := pm_identity (fun v => θ (c.pt v) c₀) _ (mul_mem (mul_mem (pow_mem m1 2) (pow_mem double_poly_map (k' + 1))) image_in_domain) fun v boolean_component_weight _ => by
    simp only [paired_weight_bracket_h_e_o v boolean_component_weight, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]; ring
  obtain ⟨G, hG⟩ : ∃ G : (Fin c.N → ℂ) → sq_matrix D.n ℂ, G = fun v => (θ (c.pt v) c₀ ^ j)⁻¹ • tower_fixed_subgroup (c.pt v) := ⟨_, rfl⟩
  have galois_division_valuation : matrix_meromorphic_entries 𝓠 G := by
    simp only [hG, ← inv_pow]
    exact matrix_meromorphic_entries.smul (pow_mem ad_J_is_idempotent_cubed j) fun i l => le (mG i l)
  have cone_membership_divisibility : ∀ v, eval (θ (c.pt v)) hp ≠ 0 → (G v).det * (θ (c.pt v) c₀ ^ j) ^ D.n = (tower_fixed_subgroup (c.pt v)).det := fun v n => by
    rw [hG, det_smul, Fintype.card_fin, inv_pow, mul_comm, mul_inv_cancel_left₀ (pow_ne_zero _ (pow_ne_zero _ (h0 _ n).1))]
  have degree_triple : ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → IsUnit (G v).det := fun v boolean_component_weight n =>
    (left_ne_zero_of_mul (cone_membership_divisibility v n ▸ (n1 v boolean_component_weight n).1)).isUnit
  have transfer_integral_closure := matrix_inverse_in_subalgebra galois_division_valuation (pm_identity _ _ (mul_mem (pow_mem (pow_mem m0 j) D.n) (mul_mem (mul_mem m1 (pow_mem double_poly_map (k' + 1)))
    (mul_mem m0 image_in_domain))) fun v boolean_component_weight n => by
      simp only [paired_weight_bracket_h_e_o v boolean_component_weight, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, ← mul_assoc, cone_membership_divisibility v n]; ring)
  have max_bound_bounded_arithmetic_instances_3_2 : ∀ k, x k ∈ 𝓠 := fun k => funext (hx k) ▸ mul_mem (le (h_aeval k)) ad_J_is_idempotent_cubed
  have galois_analytic_div : matrix_meromorphic_entries 𝓠 J := fun k p => by
    simp only [left_kernel_of_one_minus_eps]
    exact (q_bracket_bound _ (max_bound_bounded_arithmetic_instances_3_2 _)).2.1 _
  have stabilizer_axioms := matrix_inverse_in_subalgebra galois_analytic_div (pm_identity _ _ (mul_mem (pow_mem m0 (c.N + 1)) (mul_mem (mul_mem (pow_mem m1 2) (pow_mem double_poly_map k'))
    (mul_mem m0 image_in_domain))) fun v boolean_component_weight n => by
      simp only [paired_weight_bracket_h_e_o v boolean_component_weight, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]
      rw [← mul_assoc, mul_comm (det _), ← embed_torsion v boolean_component_weight (h0 _ n).1]; ring)
  obtain ⟨X, hX⟩ : ∃ X : Fin c.N → (Fin c.N → ℂ) → Fin c.N → ℂ, ∀ k v, X k v = (J v)⁻¹ *ᵥ Pi.single k 1 :=
    ⟨_, fun _ _ => rfl⟩
  have extended_sum_with_sigma : ∀ k p, (fun v => X k v p) ∈ 𝓠 := fun k p => by
    simp only [hX, mulVec_single_one]
    exact stabilizer_axioms p k
  have product_height : ∀ k, ∀ φ ∈ 𝓠, (fun v => fderiv ℂ φ v (X k v)) ∈ 𝓠 := fun k φ m => by
    rw [funext fun v => twist_map φ v (X k v)]
    exact finset_sum_meromorphic _ fun p => mul_mem ((q_bracket_bound _ m).2.1 _) (extended_sum_with_sigma k p)
  have for_symmetric_group : ∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → ∀ φ ∈ 𝓠, ∀ ψ, (∀ y ∈ c.Ω, φ (a γ y) = ψ y) → ∀ z,
      fderiv ℂ φ (a γ v) (fderiv ℂ (a γ) v z) = fderiv ℂ ψ v z := fun γ v boolean_component_weight n φ m ψ e z => by
    have : φ ∘ a γ =ᶠ[𝓝 v] ψ := mem_of_superset (c.op.1.mem_nhds boolean_component_weight) e
    rw [← this.fderiv_eq, fderiv_comp v ((q_bracket_bound _ m).1 _ (pa γ v boolean_component_weight).1 (lie_subalgebra_construction γ v boolean_component_weight n)).differentiableAt (pa γ v boolean_component_weight).2.2]
    rfl
  have iX : ∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → ∀ k, X k (a γ v) = fderiv ℂ (a γ) v (X k v) := fun γ v boolean_component_weight n k => by
    have e : J (a γ v) *ᵥ fderiv ℂ (a γ) v (X k v) = J v *ᵥ X k v := funext fun l => by
      rw [← option_eval_selector, ← option_eval_selector]
      exact for_symmetric_group γ v boolean_component_weight n _ (max_bound_bounded_arithmetic_instances_3_2 _) _ (fun y hy => by rw [← neg_twice_imag_part, ← neg_twice_imag_part, evaluated_family_in_kernel γ y hy]) _
    conv_rhs at e => rw [hX, mulVec_mulVec, mul_nonsing_inv _ (n1 v boolean_component_weight n).2, one_mulVec]
    rw [hX, ← e, mulVec_mulVec, nonsing_inv_mul _ (n1 _ (pa γ v boolean_component_weight).1 (lie_subalgebra_construction γ v boolean_component_weight n)).2, one_mulVec]
  have monomial_to_poly : ∀ o, (fun v => optional_eval_inverse θ c₀ hp (c.pt v) o) ∈ 𝓠 := by
    rintro (_ | k)
    · exact pm_identity (fun v => eval (matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (c.pt v)) hp) _ (pow_mem m0 w) fun v _ n =>
        (mul_comm _ _).trans (phi_preserves_bracket (h0 _ n).1 hw).symm
    · exact (funext fun v => neg_twice_imag_part v k : (fun v => optional_eval_inverse θ c₀ hp (c.pt v) (some k)) = x k) ▸ max_bound_bounded_arithmetic_instances_3_2 k
  choose A hA using fun k o => poly _ (product_height k _ (monomial_to_poly o)) fun γ v boolean_component_weight n => by
    beta_reduce
    rw [iX γ v boolean_component_weight n]
    exact for_symmetric_group γ v boolean_component_weight n _ (monomial_to_poly o) _ (fun y hy => by simp only [optional_eval_inverse, evaluated_family_in_kernel γ y hy]) _
  have power_bound_formula : ∀ k, matrix_meromorphic_entries 𝓠 fun v => matrix_fderiv ℂ (fun v => (G v)⁻¹) v (X k v) * G v := fun k =>
    matrix_meromorphic_entries.mul (f := fun v => matrix_fderiv ℂ (fun v => (G v)⁻¹) v (X k v)) (fun p q => product_height k _ (transfer_integral_closure p q)) galois_division_valuation
  choose B hB' using fun k p q => poly _ (power_bound_formula k p q) fun γ v boolean_component_weight n => by
    have e1 : ∀ y ∈ c.Ω, G (a γ y) = integer_cast_bound_at_level D γ.1 * G y := fun y hy => by
      simp only [hG, analytic_zeta_polynomial_dependence_result γ y hy, term_frggho c₀ γ y hy, mul_pow, mul_smul_comm, smul_smul, _root_.mul_inv_rev,
        inv_mul_cancel_right₀ (pow_ne_zero j (ring_int_embedding γ y hy))]
    have e2 : matrix_fderiv ℂ (fun v => (G v)⁻¹) (a γ v) (X k (a γ v)) = matrix_fderiv ℂ (fun v => (G v)⁻¹) v (X k v) * (integer_cast_bound_at_level D γ.1)⁻¹ :=
      Matrix.ext fun r s => by
        rw [iX γ v boolean_component_weight n]
        exact (for_symmetric_group γ v boolean_component_weight n _ (transfer_integral_closure r s) (fun y => ((G y)⁻¹ * (integer_cast_bound_at_level D γ.1)⁻¹) r s) (fun y hy => by
          beta_reduce
          rw [e1 y hy, Matrix.mul_inv_rev]) _).trans (matrix_quadratic_form_bounds.good_uniformization_hypotheses.fderiv_linear_map_composition (entryLinearMap ℂ ℂ r s ∘ₗ
            LinearMap.mulRight ℂ (integer_cast_bound_at_level D γ.1)⁻¹) (fun i l => ((q_bracket_bound _ (transfer_integral_closure i l)).1 v boolean_component_weight n).differentiableAt) _)
    beta_reduce
    rw [e1 v boolean_component_weight, e2, mul_assoc, nonsing_inv_mul_cancel_left _ _ (IsUnit.of_pow_eq_one (level_c_preservation γ) two_ne_zero)]
  refine ⟨c₀, w, hp, fun v => (G v)⁻¹, X, A, fun k => of (B k), hw, ?_, fun i => analytic _ (h_aeval i), mvpoly_vanishes_on_torus hB.model hT hw h0,
    fun v boolean_component_weight n => ?_⟩
  · have e : ⇑(fderiv ℂ (fun y p => matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (c.pt y) (f p)) v1) = (J v1).mulVec := funext fun z => by
      simp only [neg_twice_imag_part]
      rw [fderiv_pi fun p => (embed_single_coord _ v1 hv1 t0).differentiableAt]
      exact funext fun k => option_eval_selector v1 z k
    rw [e, mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det] at inj
    rw [paired_weight_bracket_h_e_o v1 hv1, embed_torsion v1 hv1 t0]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ g2) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ t0) inj.ne_zero)))
      (mul_ne_zero t0 t1)
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := sigma_w_bound ch aut (pi_type_subset v boolean_component_weight) (degree_triple v boolean_component_weight n) (by
    rw [hG, mul_smul_comm, smul_mul_assoc, (eta2_over_eta3_cubed _ (pi_type_subset v boolean_component_weight)).1, smul_zero])
  refine ⟨(h0 _ n).1, (isUnit_nonsing_inv_det _ (degree_triple v boolean_component_weight n)).ne_zero, fun p q => (q_bracket_bound _ (transfer_integral_closure p q)).1 v boolean_component_weight n, bound_iterated, k_leq_R_bound,
    fun z => ⟨J v *ᵥ z, ?_⟩, fun k => ⟨analyticAt_pi_iff.2 fun p => (q_bracket_bound _ (extended_sum_with_sigma k p)).1 v boolean_component_weight n, fun o => hA k o v boolean_component_weight n,
      fun p q => ?_⟩⟩
  · simp only [hX, ← mulVec_smul, ← mulVec_sum]
    rw [← pi_eq_sum_univ', mulVec_mulVec, nonsing_inv_mul _ (n1 v boolean_component_weight n).2, one_mulVec]
  · rw [show (of (B k)).map (eval (optional_eval_inverse θ c₀ hp (c.pt v))) = matrix_fderiv ℂ (fun v => (G v)⁻¹) v (X k v) * G v from
      Matrix.ext fun p q => (hB' k p q v boolean_component_weight n).symm, mul_nonsing_inv_cancel_right _ _ (degree_triple v boolean_component_weight n)]
    rfl

end almost_complex_lattice_automorphic.G
