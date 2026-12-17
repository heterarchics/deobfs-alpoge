import Proofs.homogeneous_differentiability

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.homogeneous_vanishing_approximation
open almost_complex_lattice_automorphic Matrix MvPolynomial Filter Topology smoothness_elimination_density.K
open W (derivation_as_end integrality_conditions_main prime_span_is_prime)
open galois_descent_framework (analytic_at_point_galois_descent_framework)
variable {D : data_bundle_almost_complex_lattice_automorphic} {σ κ : Type} {M w r j k d : ℕ} {β : Fin (derivation_as_end D) → vec_2 D.n ℂ} {cd : vec_2 D.n ℝ → Fin (derivation_as_end D) → ℂ} {y : vec_2 D.n ℝ}
  {u : vec_2 D.n ℝ → σ → ℂ} {η : vec_2 D.n ℝ → Fin r → ℂ} {P : MvPolynomial σ ℂ} {f g : vec_2 D.n ℝ → ℂ}
variable (c : local_chart_structure_nonvanishing_interpolation D β cd)
include c
theorem derivative_injectivity (mul_e2_eq_self : divisibility_base_property) (M0 : 0 < M) (block_matrix_type : 3 ∣ M) (W : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M η w) (m : y ∈ D.X) : ∃ I, almost_complex_lattice_automorphic.W.taylor_determinant D β (fun x => η x ∘ I) y ≠ 0 := by
  refine next_lead_determinant (fun i => row β (η · i) y) fun ξ h => ?_
  obtain ⟨r', θ, 𝒯, B⟩ := mul_e2_eq_self D M M0 block_matrix_type
  obtain ⟨k, h_full⟩ := B.full
  obtain ⟨o, n : θ y o ≠ 0⟩ := Function.ne_iff.1 (B.model.ne y m)
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero W.1.ne'
  have G := power_of_bounded_function_q_submodule_and_formal_series (coordinate_projection_preserves_bound h_full o) w
  have e : ∀ l, ξ 0 * k * (θ y o ^ w * θ y l) + (θ y o ^ w * ∑ a, ξ a.succ * prime_span_is_prime D (β a) (θ · l) y +
      θ y l * ∑ a, ξ a.succ * prime_span_is_prime D (β a) (θ · o ^ w) y) = 0 := fun l => by
    obtain ⟨Q, q_bracket_bound, pm_identity⟩ := (W.2 k _).1 (Nat.succ_mul w k ▸ bounded_fn_mul G (coordinate_projection_preserves_bound h_full l))
    have := congrArg (· ⬝ᵥ ξ) (euler_operator c (fun i => (coordinate_projection_preserves_bound W i).1.1) q_bracket_bound m)
    simp only [sum_dotProduct, smul_dotProduct, h, smul_zero, Finset.sum_const_zero, ← c.directional_deriv_congr pm_identity m, ← pm_identity y m,
      c.det_pgpg_one_minus_p_mul G.1.1 (coordinate_projection_preserves_bound h_full l).1.1 m] at this
    rw [dotProduct, Fin.sum_univ_succ] at this
    rw [this, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (by rw [Fin.cons_zero]; ring) (Finset.sum_congr rfl fun a _ => by rw [Fin.cons_succ]; ring)
  suffices t : Fin.tail ξ = 0 by
    have t' : ∀ a : Fin (derivation_as_end D), ξ a.succ = 0 := congrFun t
    exact funext (Fin.cases (by simpa [t', n, h_full.1.ne'] using e o) t')
  by_contra t
  obtain ⟨ε, e0, e1⟩ := Metric.eventually_nhds_iff_ball.1 (Tendsto.eventually (f := fun s : ℂ => cd y + s • Fin.tail ξ)
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)) (c.op.eventually_mem (c.inv y m).1))
  obtain ⟨v, boolean_component_weight⟩ : ∃ v, v = (ε : ℂ) • Fin.tail ξ := ⟨_, rfl⟩
  have v0 : v ≠ 0 := boolean_component_weight ▸ smul_ne_zero (by simpa using e0.ne') t
  have a1 : ∀ s ∈ Metric.ball (0 : ℂ) 1, cd y + s • v ∈ smoothness_elimination_density.saturation_set D β := fun s q => by
    rw [boolean_component_weight, smul_smul]
    exact e1 _ (by simpa [abs_of_pos e0] using mul_lt_of_lt_one_left e0 (mem_ball_zero_iff.1 q))
  have a2 : ∀ i, ∀ s ∈ Metric.ball (0 : ℂ) 1, D.co D.y₀ (smoothness_elimination_density.scaled_y0 D β (cd y + s • v)) i = (∑ a, cd y a • β a) i + s * (∑ a, v a • β a) i :=
    fun i s q => by
      rw [← c.co _ (c.mem _ (a1 s q)).1, (c.mem _ (a1 s q)).2]
      simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have := B.derivative_injectivity (fun s => smoothness_elimination_density.scaled_y0 D β (cd y + s • v)) ⟨fun i => DifferentiableOn.congr (by fun_prop) (a2 i), fun s q => (c.mem _ (a1 s q)).1,
    1 / 2, by simp; norm_num, fun z => v0 (by
      have := ((c.mem _ (a1 _ (by simp; norm_num))).2.symm.trans (congrArg cd z)).trans (c.mem _ (a1 0 (by simp))).2
      simpa using this)⟩ (-ε * (ξ 0 * k + (∑ a, ξ a.succ * prime_span_is_prime D (β a) (θ · o ^ w) y) / θ y o ^ w)) fun l => by
    have d1 := ((c.analytic (coordinate_projection_preserves_bound h_full l).1.1 _ (c.inv y m).1).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
      (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add (cd y)) (by simp)).deriv
    refine d1.trans ?_
    rw [one_smul, zero_smul, add_zero, (c.inv y m).2, boolean_component_weight, map_smul, pi_eq_sum_univ' (Fin.tail ξ), map_sum]
    simp only [map_smul, ← c.finite_dimensional_join (coordinate_projection_preserves_bound h_full l).1.1 m, smul_eq_mul, Fin.tail]
    have := div_mul_cancel₀ (∑ a, ξ a.succ * prime_span_is_prime D (β a) (θ · o ^ w) y) (pow_ne_zero w n)
    exact mul_left_cancel₀ (pow_ne_zero w n) (by linear_combination ε * e l + ε * θ y l * this)
  refine v0 (funext (Fintype.linearIndependent_iff.1 c.bs.1 v (funext fun i => Eq.trans ?_ (this i))))
  rw [EventuallyEq.deriv_eq (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) (a2 i))]
  simp
end fast_growing_bounds_algebraic.irreducible_triple_structure.homogeneous_vanishing_approximation
