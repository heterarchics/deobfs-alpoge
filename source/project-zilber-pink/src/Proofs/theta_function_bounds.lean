import Proofs.polynomial_growth_subring

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers.main_structure_graded_algebra_evaluation_complex
open Matrix Complex Set Filter Topology automorphic_forms_lie_algebra.B automorphic_forms_lie_algebra.gram_matrix_invariance
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level shift_le_out inner_product_of_Z_up)
variable {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)}

theorem exists_with_subfield_closure (lv : F.theta_abelian_variety_heights) (fr : realization_and_frame_condition) (ho : automorphic_function_algebra) (le : Γ ≤ D.tag_of 1) : ∃ d : period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ,
    (∀ y F, matrix_factorization_of_submodule D.L D.y₀ y F → d F ≠ 0) ∧ (∀ y ∈ D.X, ∃ F, matrix_factorization_of_submodule D.L D.y₀ y F) ∧
    (∀ f k, modular_form_structure D.L D.y₀ Γ k f → ∃ φ, (D.smooth_decay_condition φ ∧ hensel_structure D Γ k φ ∧ shift_le_out D k φ) ∧ ∀ y F, matrix_factorization_of_submodule D.L D.y₀ y F → f F * d F ^ k = φ y) ∧
    ∀ φ k, D.smooth_decay_condition φ → hensel_structure D Γ k φ → shift_le_out D k φ → ∃ f, modular_form_structure D.L D.y₀ Γ k f ∧ ∀ y F, matrix_factorization_of_submodule D.L D.y₀ y F → f F = φ y / d F ^ k := by
  obtain ⟨B, T, d, c, c0, analytic, ⟨E, e⟩, h⟩ := fr D
  have good_dim : ∀ (F : Matrix (Fin D.n) (Fin (almost_complex_lattice_automorphic.good_dim D.L D.y₀)) ℂ) (u : sq_matrix (almost_complex_lattice_automorphic.good_dim D.L D.y₀) ℂ), d (F * u :) = d F * u.det := fun F u =>
    (e _).trans (((congrArg det (Matrix.mul_assoc E F u).symm).trans (det_mul _ _)).trans (congrArg (· * _) (e F).symm))
  refine ⟨d, fun y F b => ((h y b.1).2.2.2.2.2 F b).2.elim fun _ w => w.2.2.trans_ne w.1, fun y u => ⟨_, (h y u).1⟩,
    fun f k a => ?_, ?_⟩
  · obtain ⟨C, hC⟩ := a.bdd
    refine ⟨fun y => f (special_theta_set D B y), ⟨⟨_, a.holo.differentiableOn.comp (f := fun ξ i j => (D.e2 ξ * of B) i j) (fun ξ _ =>
      ((analytic_matrix_coefficient ξ).mul (automorphic_forms_lie_algebra.complex_structure_analytic_matrices.matrix_entrywise_analytic_complex_structure_analytic_matrices.const _)).iInf_mem_x.differentiableAt.differentiableWithinAt)
      (forall_mem_image.2 fun y u => ⟨y, (h y u).1⟩), fun _ _ => rfl⟩, fun γ v y u => ?_, C / c ^ k, fun y u => ?_⟩,
      fun y F b => ?_⟩
    · have u' := group_action_preserves_subset lv (le v) u
      obtain ⟨w, w_is_grade_zero, w_of_EE_identity, w_of_WEx_identity⟩ := ((h _ u').2.2.2.2.2 _ (GL_action_preserves_form (gamma_in_level3_implies_L_property lv (le v)) (h y u).1)).2
      exact (a.wt _ _ (h _ u').1 w w_is_grade_zero).symm.trans ((mul_comm _ _).trans (congrArg₂ (· ^ k * ·)
        (w_of_WEx_identity.symm.trans ((h y u).2.2.2.2.1 _)) ((congrArg f w_of_EE_identity.symm).trans (a.inv γ v y _ (h y u).1))))
    · rw [le_div_iff₀ (by positivity), mul_assoc, ← mul_pow, mul_comm _ c, ← (h y u).2.2.2.1]
      exact hC y _ (h y u).1
    · obtain ⟨w, w_is_grade_zero, w_of_EE_identity, w_of_WEx_identity⟩ := ((h y b.1).2.2.2.2.2 F b).2
      exact (congrArg₂ (· * · ^ k) (congrArg f w_of_EE_identity) w_of_WEx_identity).trans (a.wt _ _ (h y b.1).1 w w_is_grade_zero)
  rintro f k a l ⟨C, hC⟩
  obtain ⟨φ, p1, p2⟩ := ((ho D).2.1 f a).2.1
  have v : ∀ y F, matrix_factorization_of_submodule D.L D.y₀ y F → φ (T F) = f y ∧ d F ≠ 0 := fun y F b =>
    have := (h y b.1).2.2.2.2.2 F b
    ⟨(congrArg φ this.1).trans (p2 y b.1).symm, this.2.elim fun _ w => w.2.2.trans_ne w.1⟩
  refine ⟨fun F => φ (T F) / d F ^ k, ⟨fun F ⟨y, b⟩ => (((p1 _ ⟨y, b.1, ((h y b.1).2.2.2.2.2 F b).1.symm⟩).comp
    ((analytic F).2 (v y F b).2)).div ((analytic F).1.pow k) (pow_ne_zero _ (v y F b).2)).analyticWithinAt, fun y F b u u0 => ?_,
    fun γ t y F b => ?_, C * c ^ k, fun y F b => ?_⟩, fun y F b => congrArg (· / _) (v y F b).1⟩
  · rw [(v y _ (invertible_matrix_preserves_form b u0)).1, (v y F b).1, good_dim, mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero _ u0)]
    rfl
  · obtain ⟨w, -, w_of_EE_identity, w_of_WEx_identity⟩ := ((h y b.1).2.2.2.2.2 F b).2
    obtain ⟨a1, a2⟩ := v _ _ (GL_action_preserves_form (gamma_in_level3_implies_L_property lv (le t)) b)
    have a3 : d (gl_int_to_matrix_R ℂ γ * of F :) = D.twisted_determinant (integer_cast_bound_at_level D γ) y * d F :=
      (congrArg d ((congrArg (gl_int_to_matrix_R ℂ γ * ·) w_of_EE_identity).trans (Matrix.mul_assoc _ _ w).symm)).trans
        ((good_dim _ w).trans (congrArg₂ (· * ·) ((h y b.1).2.2.2.2.1 _) w_of_WEx_identity.symm))
    rw [a3] at a2
    rw [a1, a3, (v y F b).1, l γ t y b.1, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (left_ne_zero_of_mul a2))]
  · obtain ⟨w, w_is_grade_zero, w_of_EE_identity, w_of_WEx_identity⟩ := ((h y b.1).2.2.2.2.2 F b).2
    have := norm_pos_iff.2 w_is_grade_zero
    have g : ‖((of F)ᴴ * transpose_relation D.L ℂ * of F).det‖ = ‖w.det‖ ^ 2 * (c * matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D y) :=
      (congrArg (fun G : Matrix (Fin D.n) (Fin (almost_complex_lattice_automorphic.good_dim D.L D.y₀)) ℂ => ‖(Gᴴ * transpose_relation D.L ℂ * G).det‖) w_of_EE_identity).trans
        ((automorphic_forms_lie_algebra.gram_matrix_invariance.inner_product_of_Z_up (special_theta_set D B y) w).trans (congrArg (‖w.det‖ ^ 2 * ·) (h y b.1).2.2.2.1))
    have e2 : (‖w.det‖ ^ 2) ^ k = (‖w.det‖ ^ k) ^ 2 := pow_right_comm _ _ _
    show ‖φ (T F) / d F ^ k‖ ^ 2 * ‖((of F)ᴴ * transpose_relation D.L ℂ * of F).det‖ ^ k ≤ _
    rw [(v y F b).1, g, w_of_WEx_identity, norm_div, norm_pow]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (hC y b.1) (by positivity))
    rw [mul_pow, mul_pow, div_pow, e2, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    ring

theorem smoothness_of_product {a : ℝ} (a0 : 0 < a) (e : ℕ) : ∃ C, ∀ τ : ℝ, 0 ≤ τ → (1 + τ) ^ e * Real.exp (-(a * τ)) ≤ C :=
  ⟨e.factorial * Real.exp a / a ^ e, fun τ h => by
    have := Real.pow_div_factorial_le_exp (a * (1 + τ)) (by positivity) e
    rw [div_le_iff₀ (by positivity), mul_pow, mul_add a, mul_one, Real.exp_add] at this
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith⟩
variable {M : ℕ} {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}
theorem bounded_product_theta_times_holomorphic (ch : domain_topology_conditions) (M0 : 0 < M) (b : D.Base M θ 𝒯) {T} (v : T ∈ 𝒯) {h : vec_2 D.n ℝ → ℂ} (hh : h ∈ growth_subalgebra D.X ℂ) {c : D.cone_data_approximation_admissibility} {Θ}
    (a : c.Ext M θ 𝒯 Θ) (a_le_t_minus_invR_times_J_with_Q : ∀ p ∈ Metric.closedBall 0 1 ×ˢ (D.co D.y₀ '' c.K), Θ p ≠ 0) :
    ∃ C, ∀ y ∈ c.set, ‖(∏ i ∈ T, θ y i) * h y‖ ≤ C := by
  obtain ⟨a1, a2, η, eta_pos, a3⟩ := a
  obtain ⟨B, hB⟩ := c.extract_witness_from_existential_bounded_field_degree_framework
  have p := (isCompact_closedBall (0 : Fin c.m → ℂ) 1).prod (c.annihilator_is_zero.1.image_of_continuousOn ((ch D).1.mono c.annihilator_is_zero.2))
  obtain ⟨δ, δ0, hδ⟩ := p.exists_forall_le' (f := fun q => ‖Θ q‖) (a := 0) a1.continuousOn.norm fun q w => norm_pos_iff.2 (a_le_t_minus_invR_times_J_with_Q q w)
  have analytic : AnalyticOnNhd ℂ (fun q => ∏ i ∈ T, Θ q i) _ := fun q w =>
    Finset.analyticAt_fun_prod T fun i _ => analyticAt_pi_iff.1 (a1 q w) i
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (f := fun q => ∏ i ∈ T, Θ q i) p fun q w =>
    ((analytic q w).contDiffAt (n := 1)).exists_lipschitzOnWith.imp fun _ ⟨t, u, z⟩ => ⟨t, mem_nhdsWithin_of_mem_nhds u, z⟩
  obtain ⟨S, hS⟩ := p.exists_bound_of_continuousOn analytic.continuousOn
  have nm : ∀ f ∈ growth_subalgebra D.X ℂ, (fun y => ‖f y‖) ∈ growth_subalgebra D.X ℝ := fun f ⟨C, k, u⟩ => ⟨C, k, fun y w => (norm_norm _).trans_le (u y w)⟩
  obtain ⟨C, e, hC⟩ := mul_mem (pow_mem (sum_preserves_S (s := .univ) fun i _ => nm _ (b.jet_implies i).2) T.card) (nm h hh)
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := smoothness_of_product (div_pos Real.pi_pos (Nat.cast_pos.2 M0)) e
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ j, ‖fun i => (c.N j i : ℝ)‖ := ⟨_, rfl⟩
  have mem_A_zero_iff : 0 ≤ A := hA ▸ Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨(L + |S|) * |C| * (1 + |B| + A) ^ e / δ ^ T.card * Z, ?_⟩
  rintro y ⟨t, t0, x, hx, tr⟩
  obtain ⟨s, s0, twisted_eval_hom⟩ := (a3 x hx).self_of_nhdsWithin (c.annihilator_is_zero.2 hx) _ y (fun j => by simpa using by linarith [t0 j]) tr
  have n : ∀ j, ‖matrix_quadratic_form_bounds.ex (I * t j / (2 * M))‖ = Real.exp (-(Real.pi / M * t j)) := fun j => by
    rw [matrix_quadratic_form_bounds.ex, show 2 * Real.pi * I * (I * t j / (2 * M)) = (-(Real.pi / M * t j) : ℝ) by
      push_cast; linear_combination (Real.pi * (t j / M) : ℂ) * I_mul_I, norm_exp_ofReal]
  obtain ⟨q, twisted_eval_hom, n⟩ : ∃ q : Fin c.m → ℂ, θ y = s • Θ (q, D.co D.y₀ x) ∧ ∀ j, ‖q j‖ = Real.exp (-(Real.pi / M * t j)) := ⟨_, twisted_eval_hom, n⟩
  have q_bracket_bound : ∀ j, ‖q j‖ ≤ 1 := fun j => (n j).trans_le (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by positivity) (t0 j))))
  have mem : ∀ q : Fin c.m → ℂ, (∀ j, ‖q j‖ ≤ 1) → (q, D.co D.y₀ x) ∈ Metric.closedBall 0 1 ×ˢ (D.co D.y₀ '' c.K) := fun q h =>
    ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 h), x, hx, rfl⟩
  obtain ⟨τ, h_intro_56, sc_inv_lam_pow_le_one, h_tau_pow⟩ : ∃ τ, 0 ≤ τ ∧ (∀ j, t j ≤ τ) ∧
      ‖∏ i ∈ T, Θ (q, D.co D.y₀ x) i‖ ≤ (L + |S|) * Real.exp (-(Real.pi / M * τ)) := by
    rcases isEmpty_or_nonempty (Fin c.m) with z | z
    · exact ⟨0, le_rfl, z.elim, (hS _ (mem q q_bracket_bound)).trans (by
        rw [mul_zero, neg_zero, Real.exp_zero, mul_one]; linarith [le_abs_self S, L.coe_nonneg])⟩
    obtain ⟨j, hj⟩ := Finite.exists_max t
    have m' := mem (Function.update q j 0) fun i => by by_cases k : i = j <;> simp [k, q_bracket_bound]
    have := hL.dist_le_mul _ (mem q q_bracket_bound) _ m'
    simp only [a2 _ m' T v ⟨j, Function.update_self _ _ _⟩, dist_zero_right] at this
    refine ⟨t j, t0 j, hj, this.trans (mul_le_mul (le_add_of_nonneg_right (abs_nonneg S)) ?_ dist_nonneg (by positivity))⟩
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, ← n j]
    exact (dist_pi_le_iff (norm_nonneg _)).2 fun i => by by_cases k : i = j <;> simp [k]
  have r : 1 + ‖y‖ ≤ (1 + |B| + A) * (1 + τ) := by
    have : ‖y‖ ≤ B + τ * A := (norm_le_add_norm_add y _).trans (add_le_add (hB t t0 x hx y tr) ((norm_sum_le _ _).trans (by
      rw [hA, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right (by
        rw [Real.norm_of_nonneg (by linarith [t0 j])]; linarith [t0 j, sc_inv_lam_pow_le_one j]) (norm_nonneg _)))))
    nlinarith [le_abs_self B, mul_nonneg (abs_nonneg B) h_intro_56]
  have s1 : ‖s‖ * δ ≤ ∑ i, ‖θ y i‖ := (mul_le_mul_of_nonneg_left (hδ _ (mem q q_bracket_bound)) (norm_nonneg s)).trans (by
    rw [← norm_smul, ← twisted_eval_hom]
    exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2 fun i =>
      Finset.single_le_sum (f := fun i => ‖θ y i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  have s2 : (‖s‖ * δ) ^ T.card * ‖h y‖ ≤ |C| * ((1 + |B| + A) * (1 + τ)) ^ e :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) s1 _) (norm_nonneg _)).trans ((le_abs_self _).trans
      ((hC y tr.1).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) r e) (by positivity) (abs_nonneg C))))
  have e1 : ∏ i ∈ T, θ y i = s ^ T.card * ∏ i ∈ T, Θ (q, D.co D.y₀ x) i := by
    simp only [twisted_eval_hom, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]
  rw [e1, norm_mul, norm_mul, norm_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos δ0 _)]
  refine le_of_eq_of_le ?_ ((mul_le_mul s2 h_tau_pow (norm_nonneg _) (by positivity)).trans
    (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (one_point_weighted_sum_probabilistic_independence_bounds τ h_intro_56) (by positivity)))) <;> rw [mul_pow] <;> ring
theorem construct_lattice_data (lv : F.theta_abelian_variety_heights) (ch : domain_topology_conditions) (nu : ackermann_growth_bounds_3) (M0 : 0 < M) (b : D.Base M θ 𝒯) {T} (v : T ∈ 𝒯) {f h : vec_2 D.n ℝ → ℂ}
    (hh : h ∈ growth_subalgebra D.X ℂ) {w : ℕ} (l : hensel_structure D (D.tag_of M) w f) (e : ∀ y, f y = (∏ i ∈ T, θ y i) * h y) : shift_le_out D w f := by
  obtain ⟨𝒞, proper_subgroup_existence, block_to_move_alt, H⟩ := b.low
  obtain ⟨C, hC⟩ := ((eventually_all_finite (l := atTop) (p := fun (c : D.cone_data_approximation_admissibility) (C : ℝ) => ∀ y ∈ c.set, ‖f y‖ ≤ C) proper_subgroup_existence).2 fun c u => by
    obtain ⟨Θ, a, a_le_t_minus_invR_times_J_with_Q⟩ := H c u
    obtain ⟨C, hC⟩ := bounded_product_theta_times_holomorphic ch M0 b v hh a a_le_t_minus_invR_times_J_with_Q
    exact (eventually_ge_atTop C).mono fun _ k y z => e y ▸ (hC y z).trans k).exists
  have K := (nu D).2 (D.tag_of M) fun _ u => congruent_implies_filtration_one lv (gamma_in_level3_implies_L_property lv u)
  obtain ⟨G, n, n0, hG⟩ := K.dec
  refine ⟨(C * max 1 G ^ w) ^ 2, fun y u => ?_⟩
  obtain ⟨γ, g, c, hc, m⟩ := block_to_move_alt y u
  have u' := group_action_preserves_subset lv g u
  have k : √(inner_product_of_Z_up D (multiplicative_action_instance γ y)) ≤ max 1 G := (le_total _ 1).elim le_max_of_le_left fun z => le_max_of_le_right
    (((le_self_pow₀ z n0.ne').trans (le_mul_of_one_le_right (by positivity) (K.pos _ u').2)).trans (hG _ u'))
  have j : ‖D.twisted_determinant (integer_cast_bound_at_level D γ) y‖ * √(inner_product_of_Z_up D (multiplicative_action_instance γ y)) = √(inner_product_of_Z_up D y) := K.teichm_ller_lift ⟨γ, g⟩ y u
  have g_at_base : 0 ≤ inner_product_of_Z_up D y := norm_nonneg _
  rw [← Real.sq_sqrt g_at_base, pow_right_comm, ← mul_pow, ← j, mul_pow ‖D.twisted_determinant _ _‖, ← mul_assoc,
    mul_comm ‖f y‖, ← norm_pow, ← norm_mul, ← l γ g y u]
  have p := pow_nonneg (Real.sqrt_nonneg (inner_product_of_Z_up D (multiplicative_action_instance γ y))) w
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) p) (mul_le_mul (hC c hc _ m) (pow_le_pow_left₀ (Real.sqrt_nonneg _) k w) p
    ((norm_nonneg _).trans (hC c hc _ m))) 2
end almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers.main_structure_graded_algebra_evaluation_complex
