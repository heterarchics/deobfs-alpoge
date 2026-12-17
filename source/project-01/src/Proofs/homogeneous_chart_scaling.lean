import Proofs.local_analytic_factorization
import Proofs.schwarz_pick_form_properties
import Proofs.directional_deriv_polynomial
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open MvPolynomial (eval)
open derivation_frame_existence
namespace ideal_saturation_main_theorems.spectral_sl2_analytic.homogeneous_scaling_chart_compat
variable {n N d : ℕ} {J : Type} {G ξ : J → hermitian_complex_structure N}

theorem nilpotent_ideal_membership (cl : homogeneous_fiber_properties) (h : ∀ j, (G j).IsHomogeneous d) (h' : ∀ j, (ξ j).IsHomogeneous d) {x η η' : E N} {a : ℂ} (a0 : a ≠ 0)
    (q : joint_kernel_condition G ξ x η) (q' : joint_kernel_condition G ξ (a • x) η') : ∃ b : ℂ, η' = a • η + b • x := by
  have t := directional_deriv_poly_homogeneous.theta_eq_zero_on_span h h' a0 q.2.1 q'.2.1
  obtain ⟨u, hu⟩ : ∃ u, u = a⁻¹ • η' - η := ⟨_, rfl⟩
  rw [← hu] at t
  have t' : polynomial_evaluation_pairing G x (a • u) = 0 := funext fun j => by
    refine Eq.trans ?_ ((congrArg (a * ·) (congrFun t j)).trans (mul_zero a))
    simp only [polynomial_evaluation_pairing, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm a]
  have f := q'.2.2 _ (((((cl N J G x).2.2.2.2 d h q.1).2 a a0).2 _).2 t')
  have e := zero_not_in_domain_I.inv_2 a0 q.1.1 (a⁻¹ • η') u 0 0
  rw [zero_smul, add_zero, add_zero, smul_inv_smul₀ a0, f] at e
  have z : fisher_metric_coefficient x u u = 0 := (congrArg (zero_not_in_domain_I.tangent_space_structure x x u) hu).trans ((map_sub _ _ _).trans (sub_eq_zero.2 (e.symm.trans (q.2.2 u t).symm)))
  obtain ⟨c, hc⟩ := not_forall.1 fun w => (zero_not_in_domain_I.to_nat_primrec q.1.1 w).ne' z
  rw [not_not, hu] at hc
  refine ⟨-(a * c), ?_⟩
  rw [← smul_inv_smul₀ a0 η', eq_add_of_sub_eq (eq_neg_of_add_eq_zero_right hc), smul_add, smul_neg, smul_smul, neg_smul, add_comm]

theorem computable_binary_composition_computable_function_closure_5 (o : full_hypothesis_bundle_spectral_sl2_analytic) {X : compact_riemannian_manifold_data n} {ε : X.M → sq_matrix N} {c c' : refined_local_solution_data n X.M} {p p' : E n → E N} {z : X.M} (hc : complex_differentiable_chart c) (hc' : complex_differentiable_chart c')
    (q : sieve_parameter_conditions G ε c p z) (q' : sieve_parameter_conditions G ε c' p' z) {s s' a b : ℂ} {D D' : E N} (s0 : s ≠ 0) (h_coefficient_update : s' ≠ 0)
    (e : s' • p' (c' z) = a • s • p (c z)) (e' : D' = a • D + b • s • p (c z)) :
    continuous_linear_map c' (c' z) (toP c (c z) (correction_direction p (fun _ => s⁻¹ • D) (c z))) = correction_direction p' (fun _ => s'⁻¹ • D') (c' z) := by
  obtain ⟨a1, -, a3, a_le_t_minus_invR_times_J_with_Q, -⟩ := o.D1 n X
  obtain ⟨-, t, r, r1, r2⟩ := (o.torsion_bound_explicit n N 0 J _ G ε c c' p p' z).2 ((o.torsion_bound_explicit n N 0 J _ G ε c c p p z).1 q).1 ((o.torsion_bound_explicit n N 0 J _ G ε c' c p' p z).1 q').1
  have k : (c' ∘ c.symm) (c z) = c' z := congrArg c' (c.left_inv q.1)
  have i := q.2.self_of_nhds.1
  have w := r2.self_of_nhds.2
  rw [c.left_inv q.1] at w
  rw [w, smul_smul, smul_smul] at e
  have e2 := smul_left_injective ℂ (zero_not_in_domain_I.nz i) e
  have f := ((o.zero_not_in_domain_I n N p (fun _ => s⁻¹ • D) _ i).2.2.2.2.2.2.2 p' (fun _ => s'⁻¹ • D') (c' ∘ c.symm) r (s'⁻¹ * (b * s))
    (by rw [k]; exact q'.2.self_of_nhds.1) t r1 (r2.mono fun _ a => a.2)).2 (by
      rw [e', smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_assoc]
      congr 2
      field_simp
      linear_combination -e2)
  rw [k] at f
  rw [f, (a_le_t_minus_invR_times_J_with_Q c c' (a1 c hc).1 (a1 c' hc').1 z ⟨q.1, q'.1⟩).2.2.2.1]
  exact congrArg (sqrt_eight_lambda_eta c c' (c z)) (DFunLike.congr_fun (a3 c (a1 c hc).1 _ (c.map_source q.1)).2.1 _)
end ideal_saturation_main_theorems.spectral_sl2_analytic.homogeneous_scaling_chart_compat

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
theorem type_implication_chain : full_hypothesis_bundle_spectral_sl2_analytic → push_analyticity_and_scaling → push_condition_satisfiable := by
  intro o pa σ J J' _ _ p U G G' P embed_real_vector G₁ g f₁ ga hg y m Z ε X ε₁ ψ v μ ν i₀ _ _ _ v₀ _
  have A := pa σ J J' p U G G' P embed_real_vector G₁ g f₁ ga hg y m
  suffices h : ∀ (i : Fin σ.r) (z : Z.M), ∃ w : E σ.n, ∀ x η β (c' : refined_local_solution_data σ.n X.M) p₁ (s : ℂ), ε z = proj_comp_distrib x →
      joint_kernel_condition (G' y) (tuple_l_a_P_Q_R σ.d' G' y v) x η → eval x ((P y).h β) ≠ 0 → complex_differentiable_chart c' → sieve_parameter_conditions (G₁ y) ε₁ c' p₁ (ψ i z) →
      push P g β i (x, y) = s • p₁ (c' (ψ i z)) → continuous_linear_map c' (c' (ψ i z)) w =
        correction_direction p₁ (fun _ => s⁻¹ • fderiv ℂ (push P g β i) (x, y) (η, v)) (c' (ψ i z)) by
    choose w hw using h
    exact ⟨w, fun z i => hw i z⟩
  intro i z
  by_contra n
  have n0 := not_exists.1 n 0
  simp only [not_forall] at n0
  obtain ⟨x, η, β, c, q, s, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five, iterate_ack_four_le_ack_six, -⟩ := n0
  refine n ⟨toP c (c (ψ i z)) (correction_direction q (fun _ => s⁻¹ • fderiv ℂ (push P g β i) (x, y) (η, v)) (c (ψ i z))),
    fun x' η' β' c' q' s' box_power box_scalar_multiple card_le_two_pow_threshold complex_expression_le_bound bound_le_two_pow_threshold poly_struct_invariance => ?_⟩
  obtain ⟨a, a0, rfl⟩ := (((o.trace_product_vanishing_contraction _ _ (G' y) x).2.2.2.1 a2.1.1).2.2 x' box_scalar_multiple.1.1).1 (a1.symm.trans box_power)
  obtain ⟨b, rfl⟩ := homogeneous_scaling_chart_compat.nilpotent_ideal_membership o.trace_product_vanishing_contraction i₀.form v₀.1 a0 a2 box_scalar_multiple
  obtain ⟨a', b', e, e'⟩ := ((A x a2.1 β i a3).2.2 v η a2.2.1).2 β' a b a0 card_le_two_pow_threshold
  rw [iterate_ack_four_le_ack_six] at e e'
  exact homogeneous_scaling_chart_compat.computable_binary_composition_computable_function_closure_5 o a_le_t_minus_invR_times_J_with_Q complex_expression_le_bound iterated_double_bound_ackermann_five bound_le_two_pow_threshold (left_ne_zero_of_smul (iterate_ack_four_le_ack_six.symm.trans_ne (A x a2.1 β i a3).2.1.1))
    (left_ne_zero_of_smul (poly_struct_invariance.symm.trans_ne (A _ box_scalar_multiple.1 β' i card_le_two_pow_threshold).2.1.1)) (poly_struct_invariance.symm.trans e) e'
end ideal_saturation_main_theorems.spectral_sl2_analytic
