import Proofs.star_matrix_relations
import Proofs.rational_span_characterization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.S
open Matrix Complex Filter Topology MvPolynomial
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (E symplectic_family_condition E_relates_diag_y0_diag_y p_adic_lift_bound gamma_decomposition_galois_analytic_approximation group_action_preserves_subset zero_mem_V)
variable {D : data_bundle_almost_complex_lattice_automorphic} (K : matrix_inverse_data D) {x y : vec_2 D.n ℝ} {f : function_fin_to_complex D} {k m r : ℕ} {S : Set (vec_2 D.n ℝ)} {s : ℂ}

theorem derivative_injectivity {M : ℕ} {θ : vec_2 D.n ℝ → Fin r → ℂ} {𝒯} (b : D.Base M θ 𝒯) (hy : y ∈ D.X)
    (a : ∀ i, AnalyticAt ℂ (fun v => θ (K.pt v) i) (K.cd y)) {v : Fin K.N → ℂ}
    (h : ∀ i, s * θ y i + fderiv ℂ (fun v => θ (K.pt v) i) (K.cd y) v = 0) : v = 0 := by_contra fun n => by
  obtain ⟨a1, a2, -⟩ := K.bij.2 y hy
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 ((Continuous.tendsto' (f := fun t : ℂ => K.cd y + t • v)
    (by fun_prop) 0 _ (by simp)).eventually (K.op.1.eventually_mem a1))
  have e0 : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 ε0.ne'
  have m : ∀ t ∈ Metric.ball (0 : ℂ) 1, K.cd y + t • (ε : ℂ) • v ∈ K.Ω := fun t u => smul_smul t (ε : ℂ) v ▸ hε _ (by
    simpa [abs_of_pos ε0, ε0] using u)
  have c : ∀ i, ∀ t ∈ Metric.ball (0 : ℂ) 1, D.co D.y₀ (K.pt (K.cd y + t • (ε : ℂ) • v)) i =
      (K.B *ᵥ K.cd y) i + t * (K.B *ᵥ (ε : ℂ) • v) i := fun i t u => by
    rw [← (K.bij.2 _ (K.bij.1 _ (m t u)).1).2.2, (K.bij.1 _ (m t u)).2, mulVec_add, mulVec_smul]
    rfl
  have z : K.cd y = K.cd y + (0 : ℂ) • (ε : ℂ) • v := by simp
  have := b.derivative_injectivity (fun t => K.pt (K.cd y + t • (ε : ℂ) • v)) ⟨fun i => DifferentiableOn.congr (by fun_prop) (c i),
    fun t u => (K.bij.1 _ (m t u)).1, 2⁻¹, by norm_num, fun e => by
      have := ((K.bij.1 _ (m 2⁻¹ (by norm_num))).2.symm.trans (congrArg K.cd e)).trans (K.bij.1 _ (m 0 (by norm_num))).2
      simp [ε0.ne', n] at this⟩ (-(ε * s)) fun i => by
    refine ((a i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (((hasDerivAt_id (0 : ℂ)).smul_const ((ε : ℂ) • v)).const_add _) z).deriv.trans ?_
    simp only [← z, a2, one_smul, map_smul, smul_eq_mul]
    linear_combination ε * h i
  refine smul_ne_zero e0 n (K.op.2.2.2.1 (funext fun i => ?_))
  rw [mulVec_zero]
  exact ((((hasDerivAt_id (0 : ℂ)).mul_const _).const_add _).congr_of_eventuallyEq (Eventually.mono
    (Metric.ball_mem_nhds 0 one_pos) (c i))).deriv.trans (one_mul _) |>.symm.trans (this i)

theorem eval_top_equals_cN (le_H_plus_one_times_pi : F.gram_matrix_determinant) : D.compatible_tau_lie ⊤ D.y₀ ∧ D.product_height ⊤ D.y₀ = K.N := by
  have n : D.compatible_tau_lie ⊤ D.y₀ := ⟨zero_mem_V, fun _ _ _ _ => trivial, fun _ _ => L.mem_real_span_top⟩
  have e : D.slice ⊤ D.y₀ = LinearMap.range K.B.mulVecLin := le_antisymm
    (fun _ ⟨_, v, a⟩ => ⟨K.A *ᵥ v, (mulVec_mulVec v K.B K.A).trans ((congrArg (· *ᵥ v) K.ad_orthogonality.2).trans a)⟩) fun _ ⟨v, a⟩ =>
      ⟨L.lie_algebra_galois_descent.2 fun _ => trivial, K.B *ᵥ v, (mulVec_mulVec v (D.pm D.y₀) K.B).trans ((congrArg (· *ᵥ v) K.op.2.2.2.2).trans a)⟩
  refine ⟨n, (le_H_plus_one_times_pi D ⊤ _ n).2.2.2.2.2.2.1.symm.trans ?_⟩
  rw [e, LinearMap.finrank_range_of_inj K.op.2.2.2.1, Module.finrank_fin_fun]

theorem inv_sq (le_H_plus_one_times_pi : F.gram_matrix_determinant) (it : analytic_function_axioms) (rk : good_tuple_structure_polynomial_representation_and_determinant_solvers.neighborhood_growth_bound) : rank_bound_property := by
  intro D K k r θ bs y hy
  obtain ⟨𝒯, b, -⟩ := bs.1
  have h := fun i => (it D _).1.1 (b.jet_implies i).1 y hy
  have a := fun i => (Ab.analyticity_chart_equivalence K.tochart_data_structure hy).1 (h i)
  have e : Module.finrank ℂ (ℂ × (Fin K.N → ℂ)) = K.N + 1 := by simp [add_comm]
  obtain ⟨I, hI⟩ := one_point_case_split_teichmuller_lift_aggregation e (fun i => (fderiv ℂ (K.hat 1 (θ · i)) (1, K.cd y)).toLinearMap) fun z u => by
    have u' := fun i => (fderiv_scalar_mul_analytic (a i) z).symm.trans (u i)
    simp only [(K.bij.2 y hy).2.1] at u'
    have v := derivative_injectivity K b hy a u'
    simp only [v, map_zero, add_zero] at u'
    exact Prod.ext ((smul_eq_zero.1 (funext u' : z.1 • θ y = 0)).resolve_right (b.model.ne y hy)) v
  obtain ⟨one_le_I_one, one_le_two_pow_nat⟩ := cocycle_ray_open e (fun a => hat_analytic_at_cd K hy (h (I a))) hI
  refine ⟨I, one_le_I_one, fun i => ?_⟩
  have q := rk D 3 _ θ 𝒯 three_pos dvd_rfl b ⊤ _ (eval_top_equals_cN K le_H_plus_one_times_pi).1
  rw [(eval_top_equals_cN K le_H_plus_one_times_pi).2] at q
  obtain ⟨R, pair_relation_def, hR⟩ := q fun a => X ((finSuccEquiv _ a).elim i I)
  obtain ⟨j, P, p1, p2, _, ⟨x, hx, rfl⟩, two_pow_le_ack_three⟩ := rel (S := (fun x a => θ x (a.elim i I)) '' D.X) (R := rename (finSuccEquiv _) R)
    (one_le_two_pow_nat.ge (mem_map.2 (mem_of_superset (nonzero_cd_image_in_nhds K D_DX hy one_ne_zero) (by
      rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
      exact ⟨s ^ 1, _, ⟨x, hx, rfl⟩, funext fun a => hat_eval_at_cd K (f := (θ · (I a))) hx⟩))))
    (mt (map_eq_zero_iff _ (rename_injective _ (Equiv.injective _))).1 pair_relation_def) (by
      rintro s s0 _ ⟨x, hx, rfl⟩
      have := hR (s • θ x) ⟨s, s0, x, ⟨hx, L.mem_real_span_top⟩, fun _ => by rw [pow_one]; rfl⟩
      rw [comp_aeval_apply] at this
      simp only [aeval_X] at this
      rw [eval_rename]
      exact this)
  exact ⟨j, P, p1, fun x hx => p2 _ ⟨x, hx, rfl⟩, x, hx, two_pow_le_ack_three⟩

end almost_complex_lattice_automorphic.galois_descent_framework.S
