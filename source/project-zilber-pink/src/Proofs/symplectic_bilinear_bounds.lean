import Proofs.analytic_matrix_valued_functions
import Proofs.holomorphic_weight_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_solution.bilinear_symplectic_bounds
open Matrix Complex Filter Topology Metric automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.group_action_analytic_solution.polynomial_data_structure almost_complex_lattice_automorphic.group_action_analytic_solution.boundary_growth_and_weight_bounds almost_complex_lattice_automorphic.group_action_analytic_solution.analytic_matrix_valued_functions matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra.good_uniformization_hypotheses

lemma bilinear_deriv_lift {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : vec_2 n ℝ →ₗ[ℝ] vec_2 n ℝ →ₗ[ℝ] W) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, ‖f x y‖ ≤ C * ‖x‖ * ‖y‖ :=
  let g := LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ f)
  ⟨‖g‖ + 1, by positivity, fun x y => (g.le_opNorm₂ x y).trans (by gcongr; exact (lt_add_one _).le)⟩

lemma pos_def_lower_bound_bilinear_symplectic_bounds {n : ℕ} {Q : sq_matrix n ℝ} (h : Q.PosDef) : ∃ s : ℝ, 0 < s ∧ ∀ x, s * ‖x‖ ^ 2 ≤ x ⬝ᵥ Q *ᵥ x := by
  obtain ⟨s, s0, hs⟩ := (automorphic_forms_lie_algebra.commutator_triple_identities.span_membership_set (X := ℝ) (V := vec_2 n ℝ) (E := {q | q.2 ⬝ᵥ Q *ᵥ q.2 ≤ q.1 * ‖q.2‖ ^ 2})
    (isClosed_le (continuous_snd.dotProduct (continuous_const.matrix_mulVec continuous_snd)) (by fun_prop))
    (fun x v s h => by
      change (s • v) ⬝ᵥ _ *ᵥ (s • v) ≤ x * ‖s • v‖ ^ 2
      rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs, mul_left_comm, pow_two s]
      exact mul_le_mul_of_nonneg_left h (mul_self_nonneg _)) (x₀ := 0)
    fun u k => by_contra fun u0 => (h.dotProduct_mulVec_pos u0).not_ge (le_of_le_of_eq k (zero_mul _))).exists_gt
  refine ⟨s, s0, fun x => (le_total _ _).elim id fun k => ?_⟩
  rw [hs x k]; simp

section
variable {n : ℕ} {L : structure_alt_jac n} {J : vec_2 n ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L)
lemma ad_bounded_bilinear_symplectic_bounds (L : structure_alt_jac n) : ∃ C : ℝ, 0 < C ∧ ∀ x y, ‖ad L ℝ x *ᵥ y‖ ≤ C * ‖x‖ * ‖y‖ :=
  bilinear_deriv_lift (toLin'.toLinearMap ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L ℝ)
variable (L J) in
def fin_sum_inclusion : vec_2 n ℝ →ₗ[ℝ] vec_2 n ℝ →ₗ[ℝ] ℝ := toBilin' (Lie.neg_j_times_tau L J)
lemma invariant_2 (x y : vec_2 n ℝ) : fin_sum_inclusion L J x y = x ⬝ᵥ Lie.neg_j_times_tau L J *ᵥ y := toBilin'_apply' _ _ _
lemma jac_times_prod {b : vec_2 n ℝ} (h : b ∈ Lie.ramsey_countable_set_all L J) :
    Lie.epsilon_lift L J b - ad L ℝ b *ᵥ Lie.epsilon_lift L J b = J + ad L ℝ b *ᵥ J := by
  have : (1 - ad L ℝ b) *ᵥ Lie.epsilon_lift L J b = (1 + ad L ℝ b) *ᵥ J := by
    rw [Lie.epsilon_lift, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (lift_mul_invariance h).isUnit]
  rwa [sub_mulVec, add_mulVec, one_mulVec, one_mulVec] at this
lemma ad_smul_linear_bilinear_symplectic_bounds (s : ℝ) (x y : vec_2 n ℝ) : ad L ℝ (s • x) *ᵥ y = s • ad L ℝ x *ᵥ y := by
  rw [ad_eq_linear_map, map_smul, smul_mulVec, ← ad_eq_linear_map]
include left_kernel_of_one_minus_eps
lemma bilin_symmetric (x y : vec_2 n ℝ) : fin_sum_inclusion L J x y = fin_sum_inclusion L J y x := by
  rw [invariant_2, invariant_2, dotProduct_mulVec, ← mulVec_transpose, show (Lie.neg_j_times_tau L J)ᵀ = Lie.neg_j_times_tau L J from left_kernel_of_one_minus_eps.2.1, dotProduct_comm]
lemma bilin_ad_invariance {b : vec_2 n ℝ} (h : b ∈ Lie.pp L J) (x y : vec_2 n ℝ) : fin_sum_inclusion L J (ad L ℝ b *ᵥ x) y = fin_sum_inclusion L J x (ad L ℝ b *ᵥ y) := by
  rw [invariant_2, invariant_2, mulVec_mulVec, ← sym left_kernel_of_one_minus_eps h, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
lemma bilin_ad_decreasing {b : vec_2 n ℝ} (h : b ∈ Lie.ramsey_countable_set_all L J) (x : vec_2 n ℝ) : fin_sum_inclusion L J (ad L ℝ b *ᵥ x) (ad L ℝ b *ᵥ x) ≤ fin_sum_inclusion L J x x := by
  have : 0 ≤ x ⬝ᵥ _ *ᵥ x := h.2.posSemidef.dotProduct_mulVec_nonneg x
  rwa [← mulVec_mulVec, ← invariant_2, sub_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, map_sub, ← bilin_ad_invariance left_kernel_of_one_minus_eps h.1, sub_nonneg] at this

theorem up (extract_witness_from_existential_bounded_field_degree_framework : Bornology.IsBounded (Lie.ramsey_countable_set_all L J)) : ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Lie.ramsey_countable_set_all L J, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    (1 + ε) • b ∈ Lie.ramsey_countable_set_all L J → ε * ‖Lie.epsilon_lift L J b‖ ≤ C := by
  obtain ⟨R, pair_relation_def, hR⟩ := extract_witness_from_existential_bounded_field_degree_framework.exists_pos_norm_le
  obtain ⟨s, s0, hs⟩ := pos_def_lower_bound_bilinear_symplectic_bounds left_kernel_of_one_minus_eps.2
  obtain ⟨A, mem_A_zero_iff, hA⟩ := ad_bounded_bilinear_symplectic_bounds L
  obtain ⟨B, e_base_sequence, hB⟩ := bilinear_deriv_lift (fin_sum_inclusion L J)
  refine ⟨2 * (B * (‖J‖ + A * R * ‖J‖ + 1)) / s, by positivity, fun b hb ε e0 e1 h => ?_⟩
  have e := jac_times_prod hb
  generalize Lie.epsilon_lift L J b = y at *
  have j : ‖J + ad L ℝ b *ᵥ J‖ ≤ ‖J‖ + A * R * ‖J‖ + 1 := (norm_add_le _ _).trans
    ((add_le_add le_rfl ((hA _ _).trans (by gcongr; exact hR b hb))).trans (lt_add_one _).le)
  have i_two_ge_one := bilin_ad_decreasing left_kernel_of_one_minus_eps h y
  have inv_gamma_mul_eq_one : 0 ≤ fin_sum_inclusion L J (y - (1 + ε) • ad L ℝ b *ᵥ y) (y - (1 + ε) • ad L ℝ b *ᵥ y) :=
    (invariant_2 _ _).symm ▸ left_kernel_of_one_minus_eps.2.posSemidef.dotProduct_mulVec_nonneg _
  have iterate_three_eq_compose := ((le_abs_self _).trans (hB y _)).trans (mul_le_mul_of_nonneg_left j (by positivity))
  have iterate_four_eq_compose : s * ‖y‖ ^ 2 ≤ fin_sum_inclusion L J y y := (invariant_2 y y).symm ▸ hs y
  rw [← e] at iterate_three_eq_compose
  simp only [ad_smul_linear_bilinear_symplectic_bounds, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    bilin_symmetric left_kernel_of_one_minus_eps (ad L ℝ b *ᵥ y) y] at i_two_ge_one inv_gamma_mul_eq_one iterate_three_eq_compose
  rw [le_div_iff₀ s0]
  rcases (norm_nonneg y).eq_or_lt with z | z
  · rw [← z, mul_zero, zero_mul]; positivity
  refine le_of_mul_le_mul_left ?_ z
  have p : 0 ≤ B * ‖y‖ * (‖J‖ + A * R * ‖J‖ + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left iterate_three_eq_compose (by linarith : 0 ≤ 1 + ε), mul_le_mul_of_nonneg_left iterate_four_eq_compose e0.le,
    mul_le_mul_of_nonneg_left e1 p]

theorem bounded_of_succ (fr : Lie.analytic_torsor_property) : ∃ c : ℝ, 0 < c ∧ ∀ b ∈ Lie.ramsey_countable_set_all L J, ∀ ε : ℝ, 0 < ε → ε * ‖Lie.epsilon_lift L J b‖ < c →
    (1 + ε) • b ∈ Lie.ramsey_countable_set_all L J := by
  obtain ⟨s, s0, hs⟩ := pos_def_lower_bound_bilinear_symplectic_bounds left_kernel_of_one_minus_eps.2
  obtain ⟨A, mem_A_zero_iff, hA⟩ := bilinear_deriv_lift ((toLin'.toLinearMap ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L ℝ) ∘ₗ
    ((2 : ℝ)⁻¹ • (ad L ℝ J * (1 - (1 + (2 : ℝ) • ad L ℝ J ^ 2)))).mulVecLin)
  obtain ⟨B, e_base_sequence, hB⟩ := bilinear_deriv_lift (fin_sum_inclusion L J)
  refine ⟨s / (2 * A * B), by positivity, fun b hb ε e0 h => ?_⟩
  obtain ⟨m, t, c, f, k, -⟩ := fr n L J left_kernel_of_one_minus_eps _ (Submodule.smul_mem _ (1 + ε) hb.1)
  refine k.2 fun a => not_le.1 fun t1 => ?_
  obtain ⟨-, c0, cp, abs_le_one_cases⟩ := f.pos a
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at abs_le_one_cases
  have submatrix_2 : ∀ x, (∀ a', a' ≠ a → ad L ℝ (c a') *ᵥ x = 0) → (1 + ε) • ad L ℝ b *ᵥ x = t a • ad L ℝ (c a) *ᵥ x :=
    fun x hx => by
      rw [← ad_smul_linear_bilinear_symplectic_bounds, f.sum, ad_eq_linear_map, map_sum, sum_mulVec, Finset.sum_eq_single a (fun a' _ e => by
        rw [← ad_eq_linear_map, ad_smul_linear_bilinear_symplectic_bounds, hx a' e, smul_zero]) (fun e => (e (Finset.mem_univ a)).elim), ← ad_eq_linear_map, ad_smul_linear_bilinear_symplectic_bounds]
  obtain ⟨e, he⟩ : ∃ e, e = ad L ℝ (c a) *ᵥ J + ad L ℝ (c a) *ᵥ ad L ℝ (c a) *ᵥ J := ⟨_, rfl⟩
  have e1 : ad L ℝ (c a) *ᵥ e = e := by rw [he, mulVec_add, abs_le_one_cases, add_comm]
  have e2 := submatrix_2 e fun a' d => by
    have u : ad L ℝ (c a') *ᵥ ad L ℝ (c a) *ᵥ J = 0 := (f.weight_equiv_negation a' a d).2
    have := ad_antisymmetry_lie_algebra_adjoint_properties (L := L) (c a') (c a)
    rw [show ad L ℝ (c a') *ᵥ c a = 0 from (f.weight_equiv_negation a' a d).1, ad_eq_linear_map, map_zero, eq_comm, sub_eq_zero] at this
    rw [he, mulVec_add, u, mulVec_mulVec, this, ← mulVec_mulVec, u, mulVec_zero, add_zero]
  have g_inverse_lipschitz : fin_sum_inclusion L J e e = 2 * fin_sum_inclusion L J J e := by
    conv_lhs => congr; rw [he]
    rw [map_add, LinearMap.add_apply, bilin_ad_invariance left_kernel_of_one_minus_eps cp, bilin_ad_invariance left_kernel_of_one_minus_eps cp, bilin_ad_invariance left_kernel_of_one_minus_eps cp, e1, e1, two_mul]
  have eventually_property_c_at_top : ((2 : ℝ)⁻¹ • (ad L ℝ J * (1 - (1 + (2 : ℝ) • ad L ℝ J ^ 2)))) *ᵥ e = c a := by
    have coefficient_true_branch : ∀ x, (1 + (2 : ℝ) • ad L ℝ J ^ 2) *ᵥ ad L ℝ (c a) *ᵥ x =
        -(ad L ℝ (c a) *ᵥ (1 + (2 : ℝ) • ad L ℝ J ^ 2) *ᵥ x) := fun x => by
      rw [mulVec_mulVec, anticommutation_relation_anticommutation_and_eigenvalue_decomposition left_kernel_of_one_minus_eps cp, neg_mulVec, mulVec_mulVec]
    have z : ad L ℝ J *ᵥ J = 0 := by linear_combination (norm := module) (2 : ℝ)⁻¹ • ad_antisymmetric_simultaneous_diagonalization_lie (L := L) J J
    have transpose_J_fromRows_identity : (1 + (2 : ℝ) • ad L ℝ J ^ 2) *ᵥ J = J := by
      rw [add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, z, mulVec_zero, smul_zero, add_zero]
    rw [smul_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, he, mulVec_add, coefficient_true_branch, coefficient_true_branch, coefficient_true_branch, transpose_J_fromRows_identity, mulVec_neg, neg_neg,
      add_sub_add_right_eq_sub, sub_neg_eq_add, mulVec_add, ad_antisymmetric_simultaneous_diagonalization_lie (c a), mulVec_neg, pp_characterization.1 cp]
    module
  have n0 : 0 < ‖e‖ := norm_pos_iff.2 fun z => c0 (by rw [← eventually_property_c_at_top, z, mulVec_zero])
  have n1 : 1 ≤ A * ‖e‖ := le_of_mul_le_mul_right (by
    have := hA e e
    change ‖ad L ℝ (_ *ᵥ e) *ᵥ e‖ ≤ _ at this
    rw [eventually_property_c_at_top, e1] at this
    rwa [one_mul]) n0
  rw [e1] at e2
  have i_two_ge_one := bilin_ad_decreasing left_kernel_of_one_minus_eps hb ((1 + ε) • e)
  have inv_gamma_mul_eq_one := congrArg (fun x => fin_sum_inclusion L J x ((1 + ε) • e)) (jac_times_prod hb)
  have iterate_three_eq_compose := hB (Lie.epsilon_lift L J b) e
  have iterate_four_eq_compose : s * ‖e‖ ^ 2 ≤ fin_sum_inclusion L J e e := (invariant_2 e e).symm ▸ hs e
  rw [mulVec_smul, e2] at i_two_ge_one
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, bilin_ad_invariance left_kernel_of_one_minus_eps hb.1, mulVec_smul, e2] at inv_gamma_mul_eq_one
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at i_two_ge_one inv_gamma_mul_eq_one
  generalize Lie.epsilon_lift L J b = y at *
  have p : 0 < fin_sum_inclusion L J e e := lt_of_lt_of_le (by positivity) iterate_four_eq_compose
  have sum_bounded_by_next_growth : t a * t a ≤ (1 + ε) * (1 + ε) := le_of_mul_le_mul_right (by linarith) p
  have t2 : t a ≤ 1 + ε := by nlinarith
  have choice_cubic_bound : (1 + ε - t a) * fin_sum_inclusion L J y e ≤ ε * (B * ‖y‖ * ‖e‖) :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans (mul_le_mul (by linarith) iterate_three_eq_compose (abs_nonneg _) e0.le)
  have iterate_six_unfold : s * ‖e‖ ≤ 2 * (ε * (B * ‖y‖)) := le_of_mul_le_mul_right (by nlinarith) n0
  rw [lt_div_iff₀ (by positivity)] at h
  nlinarith [mul_le_mul_of_nonneg_left iterate_six_unfold mem_A_zero_iff.le, mul_le_mul_of_nonneg_left n1 s0.le]
end

variable {D : data_bundle_almost_complex_lattice_automorphic} (c : chart_data_structure D)
lemma left : ∃ F : vec_2 D.n ℂ →ₗ[ℂ] Fin c.N → ℂ, (∀ v, F (c.B *ᵥ v) = v) ∧ ∀ y ∈ D.X, F (D.co D.y₀ y) = c.cd y := by
  obtain ⟨F, hF⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  exact ⟨F, LinearMap.congr_fun hF, fun y h => by rw [← (c.bij.2 y h).2.2]; exact LinearMap.congr_fun hF _⟩
lemma co_composition_eq_B_mul {v : Fin c.N → ℂ} (h : v ∈ c.Ω) : D.co D.y₀ (c.pt v) = c.B *ᵥ v := by
  rw [← (c.bij.2 _ (c.bij.1 v h).1).2.2, (c.bij.1 v h).2]

theorem jet_implies (differentiable_implies_analytic_opaque : differentiable_implies_analytic_good_uniformization_hypotheses) (f : vec_2 D.n ℝ → ℂ) : D.smooth_decay_condition f ↔ AnalyticOnNhd ℂ (fun v => f (c.pt v)) c.Ω := by
  obtain ⟨F, -, hF⟩ := left c
  refine ⟨fun ⟨φ, a, b⟩ => differentiable_implies_analytic_opaque _ _ _ c.op.1 ((a.comp (fun v _ => (linear_combination_of_evaluations c.B.mulVecLin v).differentiableAt.differentiableWithinAt)
    fun v h => ⟨_, (c.bij.1 v h).1, co_composition_eq_B_mul c h⟩).congr fun v h => (b _ (c.bij.1 v h).1).trans (congrArg φ (co_composition_eq_B_mul c h))),
    fun h => ⟨fun ξ => f (c.pt (F ξ)), ?_, fun y hy => by beta_reduce; rw [hF y hy, (c.bij.2 y hy).2.1]⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ((h _ (c.bij.2 y hy).1).comp_of_eq (linear_combination_of_evaluations F _) (hF y hy)).differentiableAt.differentiableWithinAt

variable (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula)
include hc ce
lemma alternating_bilinear_form_siegel_parabolic_covering {v : Fin c.N → ℂ} (h : v ∈ c.Ω) : re_part_linear_map _ (c.B *ᵥ v) ∈ Lie.ramsey_countable_set_all D.L D.y₀ ∧
    c.pt v = Lie.epsilon_lift D.L D.y₀ (re_part_linear_map _ (c.B *ᵥ v)) := by
  obtain ⟨b, hb, e1, e2⟩ := theta_proportionality hc ce y0_in_X_adjoint_action_invariant_subspace (c.bij.1 v h).1
  rw [← co_composition_eq_B_mul c h, e2, Lie.evaluated_family_in_kernel, re_part_of_embedded]
  exact ⟨hb, e1⟩
lemma subspace_membership_implies_domain {v : Fin c.N → ℂ} (h : re_part_linear_map _ (c.B *ᵥ v) ∈ Lie.ramsey_countable_set_all D.L D.y₀) : v ∈ c.Ω := by
  have m := c.bij.2 _ ((hc _ D.L D.y₀ D.mem).1.mapsTo h)
  exact c.op.2.2.2.1 (m.2.2.trans (((ce D _ y0_in_X_adjoint_action_invariant_subspace).2.2 _ h).1.trans (pp_from_eigenvalue (by
    rw [← c.op.2.2.2.2, ← mulVec_mulVec]; exact J_pm_eigenvalue D.mem _)).2)) ▸ m.1

theorem norm_pt_proper : monic_weighted_homogeneous_structure c.Ω fun v => ‖c.pt v‖ := by
  obtain ⟨C, C0, h⟩ := up D.mem (hc _ D.L D.y₀ D.mem).2.2.1
  obtain ⟨R, pair_relation_def, hR⟩ := c.op.2.2.1.exists_pos_norm_le
  refine ⟨C * (R + 1), 1, by positivity, fun v r p q s => ?_⟩
  have m := s (mem_ball_self p)
  have := h _ (alternating_bilinear_form_siegel_parabolic_covering c hc ce m).1 (r / (R + 1)) (by positivity) ((div_le_self p.le (by linarith)).trans q) (by
    rw [← map_smul, ← mulVec_smul]
    refine (alternating_bilinear_form_siegel_parabolic_covering c hc ce (s ?_)).1
    rw [add_smul, one_smul, mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left ((hR v m).trans_lt (lt_add_one R)) p)
  beta_reduce
  rwa [(alternating_bilinear_form_siegel_parabolic_covering c hc ce m).2, pow_one, ← div_eq_mul_inv, le_div_iff₀' p, ← div_le_iff₀ (by positivity), ← div_mul_eq_mul_div]

theorem max_distance (fr : Lie.analytic_torsor_property) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ v ∈ c.Ω, ball v (δ / (1 + ‖c.pt v‖)) ⊆ c.Ω := by
  obtain ⟨a, a0, h⟩ := bounded_of_succ D.mem fr
  obtain ⟨r, height_zero_real, s⟩ := Metric.isOpen_iff.1 c.op.1 0 (subspace_membership_implies_domain c hc ce (by
    rw [mulVec_zero, map_zero]
    exact zero_in_lie_orbit D.mem))
  refine ⟨min (r * a / (1 + a)) 1, by positivity, min_le_right _ _, fun v m x hx => ?_⟩
  have n := norm_nonneg (c.pt v)
  obtain ⟨ε, he⟩ : ∃ ε, ε = a / (1 + ‖c.pt v‖) := ⟨_, rfl⟩
  have e0 : 0 < ε := by rw [he]; positivity
  have e1 : ε ≤ a := he ▸ div_le_self a0.le (by linarith)
  have m1 : (1 + ε) • v ∈ c.Ω := subspace_membership_implies_domain c hc ce (by
    rw [mulVec_smul, map_smul]
    refine h _ (alternating_bilinear_form_siegel_parabolic_covering c hc ce m).1 ε e0 ?_
    rw [← (alternating_bilinear_form_siegel_parabolic_covering c hc ce m).2, he, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by linarith) a0)
  have double_poly_map : ((1 + ε) / ε) • (x - v) ∈ c.Ω := s (by
    have := (mem_ball_iff_norm.1 hx).trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
    rw [div_right_comm, mul_div_assoc, ← he, lt_div_iff₀' (by positivity)] at this
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ e0]
    exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt this)
  have := c.op.2.1 m1 double_poly_map (show 0 ≤ (1 + ε)⁻¹ by positivity) (show 0 ≤ ε / (1 + ε) by positivity) (by field_simp)
  rwa [smul_smul, smul_smul, inv_mul_cancel₀ (by positivity), div_mul_div_cancel₀ (by positivity), div_self e0.ne',
    one_smul, one_smul, add_sub_cancel] at this

omit c in
theorem scalar_form_under_central_commutation (differentiable_implies_analytic_opaque : differentiable_implies_analytic_good_uniformization_hypotheses) (unit_shift_lemma : analytic_image_bound) : matrix_entrywise_analytic_complex_structure_analytic_matrices.analytic_growth_bound_height_growth_analytic := fun D β m a => by
  obtain ⟨c⟩ := ex hc ce differentiable_implies_analytic_opaque D
  obtain ⟨F, -, hF⟩ := left c
  obtain ⟨C, k, h⟩ := (norm_pt_proper c hc ce).edge_point unit_shift_lemma c.op.2.1 c.op.1 (β := fun u => F (D.co D.y₀ (β u)))
    (fun u hu => ((linear_combination_of_evaluations F _).comp (a u hu)).differentiableAt.differentiableWithinAt)
    fun u hu => by beta_reduce; rw [hF _ (m hu)]; exact (c.bij.2 _ (m hu)).1
  exact ⟨C, k, fun u hu => by have := h u hu; rwa [hF _ (m hu), (c.bij.2 _ (m hu)).2.1] at this⟩

omit c in
theorem ring_hom_agreement_mod_J (fr : Lie.analytic_torsor_property) (differentiable_implies_analytic_opaque : differentiable_implies_analytic_good_uniformization_hypotheses) : m_property := fun D c => by
  obtain ⟨δ, d0, d1, hδ⟩ := max_distance c hc ce fr
  obtain ⟨R, -, hR⟩ := c.op.2.2.1.exists_pos_norm_le
  refine ⟨{ carrier := {F | AnalyticOnNhd ℂ F c.Ω ∧ monic_weighted_homogeneous_structure c.Ω fun v => ‖F v‖}
            mul_mem' := fun a b => ⟨a.1.mul b.1, (a.2.mul b.2 fun _ => norm_nonneg _).mono fun _ _ => norm_mul_le _ _⟩
            add_mem' := fun a b => ⟨a.1.add b.1, (a.2.add b.2).mono fun _ _ => norm_add_le _ _⟩
            algebraMap_mem' := fun s => ⟨analyticOnNhd_const, monic_weighted_homogeneous_structure.const ‖s‖⟩ }, fun F => ?_, fun F h z =>
    ⟨fun v m => ((ContinuousLinearMap.apply ℂ ℂ z).analyticAt _).comp (h.1.fderiv v m),
      h.2.boundary_growth_fderiv c.op.1 h.1.differentiableOn z⟩, fun p => ⟨fun v _ => linear_combination_of_evaluations (LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) p) v,
      (monic_weighted_homogeneous_structure.const R).mono fun v m => (norm_le_pi_norm v p).trans (hR v m)⟩, jet_implies c differentiable_implies_analytic_opaque⟩
  have e : Set.EqOn F (fun v => F (c.cd (c.pt v))) c.Ω := fun v m => congrArg F (c.bij.1 v m).2.symm
  refine and_congr ((analyticOnNhd_congr c.op.1 e).trans (jet_implies c differentiable_implies_analytic_opaque fun y => F (c.cd y)).symm)
    ⟨fun ⟨C, k, _, h⟩ => ⟨C * δ⁻¹ ^ k, k, fun y hy => ?_⟩, fun ⟨C, k, h⟩ =>
      ((monic_weighted_homogeneous_structure.const C).mul (((monic_weighted_homogeneous_structure.const 1).add (norm_pt_proper c hc ce)).pow (fun _ => by positivity) k) fun _ => by positivity).mono
        fun v m => (congrArg _ (e m)).trans_le (h _ (c.bij.1 v m).1)⟩
  have n := norm_nonneg (c.pt (c.cd y))
  have := h _ _ (by positivity) ((div_le_self d0.le (by linarith)).trans d1) (hδ _ (c.bij.2 y hy).1)
  rwa [inv_div, div_eq_mul_inv, mul_comm _ δ⁻¹, mul_pow, ← mul_assoc, (c.bij.2 y hy).2.1] at this

end almost_complex_lattice_automorphic.group_action_analytic_solution.bilinear_symplectic_bounds
