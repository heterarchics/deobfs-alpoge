import Proofs.norm_equivalence_nullstellensatz
import Proofs.bounded_function_subalgebra
import Proofs.scalar_mul_congruence
import Proofs.arc_relation_property
set_option autoImplicit false
noncomputable section

namespace almost_complex_lattice_automorphic.Z.covering_condition_weight_decomposition_proximity
open Matrix Complex Filter Topology Metric almost_complex_lattice_automorphic.H
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (image_density_property inner_product_of_Z_up integer_cast_bound_at_level)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (action_composition_group_action_height_bounds_2 gl_rep_one group_action_preserves_subset vector_x)
open matrix_quadratic_form_bounds (ex valid_params_probabilistic_independence_bounds)
variable {D : data_bundle_almost_complex_lattice_automorphic} {κ : Type} [Fintype κ] {𝒯 : Finset (Finset κ)} {u u' : κ → ℂ} {θ : vec_2 D.n ℝ → κ → ℂ}

def finset_product_norm_ratio (𝒯 : Finset (Finset κ)) (u : κ → ℂ) : ℝ := ∑ T ∈ 𝒯, ∏ i ∈ T, ‖u i‖ / ‖u‖
theorem finset_product_norm_ratio_invariant (h : valid_params_probabilistic_independence_bounds u u') : finset_product_norm_ratio 𝒯 u' = finset_product_norm_ratio 𝒯 u := by
  obtain ⟨s, s0, rfl⟩ := h
  simp only [finset_product_norm_ratio, Pi.smul_apply, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 s0)]
theorem finset_product_norm_ratio_alt_form : finset_product_norm_ratio 𝒯 u = ∑ T ∈ 𝒯, ‖∏ i ∈ T, u i‖ / ‖u‖ ^ T.card := by
  simp only [finset_product_norm_ratio, Finset.prod_div_distrib, Finset.prod_const, norm_prod]
theorem finset_product_norm_ratio_nonneg : 0 ≤ finset_product_norm_ratio 𝒯 u := by unfold finset_product_norm_ratio; positivity
theorem finset_product_norm_ratio_le_card : finset_product_norm_ratio 𝒯 u ≤ 𝒯.card := (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => (Finset.prod_le_prod₀
  (fun _ _ => by positivity) fun i _ => div_le_one_of_le₀ (norm_le_pi_norm u i) (norm_nonneg _)).trans_eq
    Finset.prod_const_one).trans_eq (nsmul_one _)
theorem block_matrix_theta_preservation (h : ∀ i, (fun y => θ y i) ∈ D.tempered_analytic_functions) :
    ∃ (B : ℝ) (e : ℕ), 1 ≤ B ∧ ∀ y ∈ D.X, ‖θ y‖ ≤ B * (1 + ‖y‖) ^ e := by
  choose C c h using fun i => (h i).2
  exact ⟨1 + ∑ i, |C i|, ∑ i, c i, le_add_of_nonneg_right (by positivity), fun y hy =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (h i y hy).trans (mul_le_mul (((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))).trans
        (le_add_of_nonneg_left zero_le_one)) (pow_le_pow_right₀ (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.lam_ge_1 y) (Finset.single_le_sum
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) (by positivity) (by positivity))⟩
theorem extract_solution_from_related_config {s C B y : ℝ} {e : ℕ} (h : Real.exp (-(C * (1 + y))) ≤ B * (1 + y) ^ e * s) (s0 : 0 ≤ s) (e_base_sequence : 0 ≤ B)
    (y0_in_domain_X : 0 ≤ y) : Real.exp (-((C + e + B) * (1 + y))) ≤ s := by
  refine fin (u := C * (1 + y) + e * y) ?_ s0 e_base_sequence y0_in_domain_X (by nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)])
  rw [neg_add, Real.exp_add, Real.exp_neg (e * y), mul_inv_le_iff₀ (Real.exp_pos _), Real.exp_nat_mul, mul_right_comm]
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    ((add_comm _ _).trans_le (Real.add_one_le_exp y)) e) e_base_sequence) s0)
theorem perm_cond_apply {C : ℝ} (C0 : 0 < C) (n : ℕ) : ∃ P : ℝ, ∀ x : ℝ, 0 ≤ x → Real.exp (-(x / C)) * (1 + x) ^ n ≤ P := by
  refine ⟨Real.exp (1 / C) * n.factorial * C ^ n, fun x x0 => ?_⟩
  have := Real.pow_div_factorial_le_exp ((1 + x) / C) (by positivity) n
  rw [div_pow, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity), add_div, Real.exp_add] at this
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact this.trans_eq (by ring)
theorem set_membership_in_X {a : D.cone_data_approximation_admissibility} {y : vec_2 D.n ℝ} (h : y ∈ a.set) : y ∈ D.X := let ⟨_, _, _, _, t⟩ := h; t.1
theorem gamma_in_level3_implies_L_property {M : ℕ} {γ : gl_int D.n} (h : γ ∈ D.tag_of M) : preserves_structure D.L D.y₀ γ := (((L.field_property_instance D M).1 γ).1 h).1

theorem exponential_decay_bound_on_set (a : D.cone_data_approximation_admissibility) {Θ : (Fin a.m → ℂ) × vec_2 D.n ℂ → κ → ℂ} (h : a.Ext 3 θ 𝒯 Θ)
    (ne : ∀ p ∈ closedBall 0 1 ×ˢ (D.co D.y₀ '' a.K), Θ p ≠ 0) :
    ∃ C : ℝ, ∀ y ∈ a.set, ∃ s : ℝ, 0 ≤ s ∧ finset_product_norm_ratio 𝒯 (θ y) ≤ C * Real.exp (-s) ∧ ‖y‖ ≤ C * (1 + s) := by
  obtain ⟨analytic, z, η, eta_pos, par⟩ := h
  have cS := (isCompact_closedBall (0 : Fin a.m → ℂ) 1).prod (a.annihilator_is_zero.1.image_of_continuousOn
    (((L.arc_relation_property_instance D).1 _ (mem_connectedComponentIn D.mem)).1.mono a.annihilator_is_zero.2))
  obtain ⟨ε, ε0, hε⟩ := cS.exists_forall_le' analytic.continuousOn.norm fun p hp => norm_pos_iff.2 (ne p hp)
  choose K hK using fun T : Finset κ => LocallyLipschitzOn.exists_lipschitzOnWith_of_compact cS
    (f := fun p => ∏ i ∈ T, Θ p i) fun p hp =>
      let ⟨K, t, ht, l⟩ := (Finset.analyticAt_fun_prod T fun i _ =>
        analyticAt_pi_iff.1 (analytic p hp) i).contDiffAt.exists_lipschitzOnWith
      ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, l⟩
  obtain ⟨A, mem_A_zero_iff, hA⟩ := swap_limit a
  have K0 : 0 ≤ ∑ T ∈ 𝒯, (K T : ℝ) / ε ^ T.card := by positivity
  have c0 : (0 : ℝ) ≤ 𝒯.card := Nat.cast_nonneg _
  refine ⟨A + 𝒯.card + ∑ T ∈ 𝒯, (K T : ℝ) / ε ^ T.card, ?_⟩
  rintro y ⟨t, t0, x, hx, tr⟩
  refine ⟨‖t‖, norm_nonneg _, ?_, (hA t t0 x hx y tr).2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩
  rcases isEmpty_or_nonempty (Fin a.m) with _ | _
  · rw [Subsingleton.elim t 0, norm_zero, neg_zero, Real.exp_zero, mul_one]
    exact finset_product_norm_ratio_le_card.trans (by linarith)
  obtain ⟨j, hj⟩ := Finite.exists_max t
  rw [finset_product_norm_ratio_invariant ((par x hx).self_of_nhdsWithin (a.annihilator_is_zero.2 hx) _ y (fun j => (neg_lt_zero.2 eta_pos).trans_le
    (by simpa using t0 j)) tr), finset_product_norm_ratio_alt_form]
  have q_bracket_bound : ∀ j, ‖ex (I * t j / (2 * (3 : ℕ)))‖ ≤ Real.exp (-t j) := fun j => (complex_exponential_norm_formula 3 _).trans_le (Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (t0 j)
    push_cast
    linarith))
  have pm_identity := (q_bracket_bound j).trans (Real.exp_le_exp.2 (neg_le_neg ((pi_norm_le_iff_of_nonneg (t0 j)).2 fun i =>
    (Real.norm_of_nonneg (t0 i)).trans_le (hj i))))
  replace q_bracket_bound := fun j => (q_bracket_bound j).trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (t0 j)))
  generalize hq : (fun j => ex (I * t j / (2 * (3 : ℕ)))) = q
  simp only [congrFun hq] at q_bracket_bound pm_identity
  have m : (q, D.co D.y₀ x) ∈ closedBall (0 : Fin a.m → ℂ) 1 ×ˢ (D.co D.y₀ '' a.K) :=
    ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 q_bracket_bound), x, hx, rfl⟩
  have m' : (Function.update q j 0, D.co D.y₀ x) ∈ closedBall (0 : Fin a.m → ℂ) 1 ×ˢ (D.co D.y₀ '' a.K) :=
    ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      rcases eq_or_ne i j with rfl | n
      exacts [by simp, by simpa only [Function.update_of_ne n] using q_bracket_bound i]), x, hx, rfl⟩
  have d : dist q (Function.update q j 0) ≤ ‖q j‖ := (dist_pi_le_iff (norm_nonneg _)).2 fun i => by
    rcases eq_or_ne i j with rfl | n
    exacts [by simp, by simp [Function.update_of_ne n]]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by linarith)) (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun T hT => ?_
  have := (hK T).dist_le_mul _ m _ m'
  rw [z _ m' T hT ⟨j, Function.update_self ..⟩, dist_zero_right, dist_prod_same_right] at this
  rw [div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) (this.trans (mul_le_mul_of_nonneg_left (d.trans pm_identity) (K T).2)) (pow_pos ε0 _)
    (pow_le_pow_left₀ ε0.le (hε _ m) _)

open MvPolynomial in
theorem growth_from_lower_bound_implication : implies_growth_from_lower_bound := by
  intro lo sys D κ _ θ 𝒯 b c
  obtain ⟨k, -, full⟩ := b.full
  obtain ⟨C₁, h₁⟩ := lo D 3 𝒯 (fun T => k * T.1.card) (fun T y => ∏ i ∈ T.1, θ y i) c three_pos
    (fun T => (full _ _).2 ⟨∏ i ∈ T.1, X i, by
      simpa using IsHomogeneous.prod T.1 X (fun _ => 1) fun i _ => isHomogeneous_X ℂ i, fun y _ => by simp⟩)
    fun y hy => let ⟨T, a, n⟩ := b.model.Z_F_family y hy; ⟨⟨T, a⟩, n⟩
  obtain ⟨B, e, germ_valuation_axioms, hB⟩ := block_matrix_theta_preservation b.jet_implies
  obtain ⟨𝒞, proper_subgroup_existence, block_to_move_alt, ext⟩ := b.low
  choose! C hC using fun a ha => (ext a ha).elim fun _ h => exponential_decay_bound_on_set a h.1 h.2
  obtain ⟨C₂, h₂⟩ := (proper_subgroup_existence.image C).bddAbove
  obtain ⟨C₃, h₃⟩ := sys D c
  obtain ⟨E, mu_prime_at_base, e1, e2, g_inverse_lipschitz⟩ : ∃ E : ℝ, 0 < E ∧ C₁ + (e * Fintype.card κ : ℕ) + B ^ Fintype.card κ ≤ E ∧
      |C₃| * (1 + |C₂|) ≤ E ∧ |C₂| * Real.exp 1 ≤ E := ⟨max 1 (max _ (max _ _)), lt_max_of_lt_left one_pos,
    le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_of_le_right (le_max_left _ _)),
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))⟩
  refine ⟨E, mu_prime_at_base, fun y hy => ⟨(Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right e1 (by positivity)))).trans
    (extract_solution_from_related_config (s := finset_product_norm_ratio 𝒯 (θ y)) ((h₁ y hy).trans ?_) finset_product_norm_ratio_nonneg (by positivity) (norm_nonneg y)), ?_⟩⟩
  · rw [Finset.sum_coe_sort 𝒯 fun T => ‖∏ i ∈ T, θ y i‖, finset_product_norm_ratio_alt_form, Finset.mul_sum, pow_mul, ← mul_pow]
    refine Finset.sum_le_sum fun T _ => ?_
    rw [← mul_div_assoc, le_div_iff₀' (pow_pos (norm_pos_iff.2 (b.model.ne y (set_membership_in_X hy))) _)]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) (hB y (set_membership_in_X hy)) _).trans (pow_le_pow_right₀
      (one_le_mul_of_one_le_of_one_le germ_valuation_axioms (one_le_pow₀ (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.lam_ge_1 y))) T.card_le_univ)) (norm_nonneg _)
  obtain ⟨γ, g, a, ha, m⟩ := block_to_move_alt y (set_membership_in_X hy)
  obtain ⟨s, s0, s1, s2⟩ := hC a ha _ m
  have l := (h₂ ⟨a, ha, rfl⟩).trans (le_abs_self C₂)
  have := h₃ _ (set_membership_in_X m) γ⁻¹ (gamma_in_level3_implies_L_property (inv_mem g))
  rw [← action_composition_group_action_height_bounds_2, inv_mul_cancel, gl_rep_one] at this
  have choice_q_H_pi_bound : ‖y‖ / E ≤ 1 + s := (div_le_iff₀' mu_prime_at_base).2 ((this hy).trans ((mul_le_mul (le_abs_self C₃)
    (show _ ≤ (1 + |C₂|) * (1 + s) by nlinarith [mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ 1 + s)])
      (by positivity) (abs_nonneg _)).trans ((mul_assoc _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_right e2 (by positivity)))))
  rw [finset_product_norm_ratio_invariant ((b.sep y (set_membership_in_X hy) _ (set_membership_in_X m)).2 ⟨γ, g, rfl⟩)] at s1
  refine s1.trans ((mul_le_mul l (Real.exp_le_exp.2 (show -s ≤ 1 + -(‖y‖ / E) by linarith)) (Real.exp_pos _).le
    (abs_nonneg _)).trans ?_)
  rw [Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right g_inverse_lipschitz (Real.exp_pos _).le

theorem theta_eq_smul {M k : ℕ} (theta_specialization : ∀ i, D.symplectic_change_of_basis M k fun y => θ y i) {γ : gl_int D.n} (g : γ ∈ D.tag_of M) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) :
    θ (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k • θ y := funext fun i => (theta_specialization i).2 γ g y hy

theorem opaque_theorem_norm_estimates_and_exponential_decay (auxiliary_approximation_existence_transcendence_valuation_bounds : exponential_decay_bound_transcendence_main_hypotheses) (cn : image_density_property) : polynomial_growth_in_theta := by
  intro D κ _ θ 𝒯 k b theta_specialization c
  obtain ⟨B, e, germ_valuation_axioms, hB⟩ := block_matrix_theta_preservation b.jet_implies
  obtain ⟨𝒞, proper_subgroup_existence, block_to_move_alt, -⟩ := b.low
  obtain ⟨_, _, to_onnf_abbrev, -⟩ := (cn D).2.2.2.2
  choose C C0 hC using auxiliary_approximation_existence_transcendence_valuation_bounds D κ θ 𝒯 b
  choose P hP using fun a => perm_cond_apply (C0 a) ((1 + e * 2) * c)
  obtain ⟨E, hE⟩ := (proper_subgroup_existence.image fun a => C a * (2 * B ^ 2) ^ c * P a).bddAbove
  refine ⟨E, fun y hy => ?_⟩
  obtain ⟨γ, g, a, ha, m⟩ := block_to_move_alt y hy
  refine ⟨γ, g, le_trans ?_ (hE ⟨a, ha, rfl⟩)⟩
  have x := set_membership_in_X m
  have i_two_ge_one : ‖θ y‖ ^ 2 * inner_product_of_Z_up D y ^ k = ‖θ (multiplicative_action_instance γ y)‖ ^ 2 * inner_product_of_Z_up D (multiplicative_action_instance γ y) ^ k := by
    rw [theta_eq_smul theta_specialization g hy, norm_smul, norm_pow, ← (vector_x cn (gamma_in_level3_implies_L_property g) hy).2.2]
    ring
  have inv_gamma_mul_eq_one : product_norm_ratio_sum D θ 𝒯 y = product_norm_ratio_sum D θ 𝒯 (multiplicative_action_instance γ y) := (finset_product_norm_ratio_invariant ((b.sep y hy _ x).2 ⟨γ, g, rfl⟩)).symm
  rw [i_two_ge_one, inv_gamma_mul_eq_one]
  generalize multiplicative_action_instance γ y = y at m x
  have g_at_base := (to_onnf_abbrev y x).1
  have c0 := C0 a
  have iterate_three_eq_compose : 1 + ‖θ y‖ ^ 2 * inner_product_of_Z_up D y ^ k ≤ 2 * (B * (1 + ‖y‖) ^ e) ^ 2 := by
    rw [two_mul]
    exact add_le_add (one_le_pow₀ (one_le_mul_of_one_le_of_one_le germ_valuation_axioms (one_le_pow₀ (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.lam_ge_1 y))))
      ((mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ g_at_base.le (to_onnf_abbrev y x).2.1)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hB y x) 2))
  calc _ ≤ C a * Real.exp (-(‖y‖ / C a)) * ((1 + ‖y‖) * (2 * (B * (1 + ‖y‖) ^ e) ^ 2)) ^ c :=
        mul_le_mul (hC a y m).2 (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left iterate_three_eq_compose (by positivity)) c)
          (by positivity) (by positivity)
    _ = C a * (2 * B ^ 2) ^ c * (Real.exp (-(‖y‖ / C a)) * (1 + ‖y‖) ^ ((1 + e * 2) * c)) := by
        generalize 1 + ‖y‖ = w
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hP a _ (norm_nonneg y)) (by positivity)

end almost_complex_lattice_automorphic.Z.covering_condition_weight_decomposition_proximity
