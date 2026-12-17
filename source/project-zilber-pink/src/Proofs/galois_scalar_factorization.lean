import Proofs.twist_map_properties
import Proofs.separation_data_structure
import Proofs.cocycle_lie_ideal
import Proofs.diophantine_lie_approximation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups
open Matrix Complex automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers Filter Topology Metric
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct separating_model_data multiplicative_submultiplicative anti_commutes_with_J symm_implies cast_to_complex den rational_theta_series coefficient_true_branch lift_matrix_invariance valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.poly_q (gamma_existence_2 equiv_mod_iff_map_eq rel_dvd_of_dvd unit_mul_inv)
variable {g : ℕ} {κ : Type}

theorem max_bound_bounded_arithmetic_instances_3_2 [Fintype κ] {x : κ → ℂ} (h : x ≠ 0) : ∃ c, x c ≠ 0 ∧ ‖x‖ ≤ ‖x c‖ := by
  have : Nonempty κ := (Function.ne_iff.1 h).nonempty
  obtain ⟨c, a⟩ := Finite.exists_max fun i => ‖x i‖
  have b := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 a
  exact ⟨c, norm_pos_iff.1 ((norm_pos_iff.2 h).trans_le b), b⟩
theorem scaling_factor_existence {ε a b : ℝ} {e : ℕ} (e0 : e ≠ 0) (ε0 : 0 < ε) (a0 : 0 ≤ a) (index_three : 0 ≤ b) (h : ε * a ^ e ≤ b ^ e) :
    min ε 1 * a ≤ b := le_of_pow_le_pow_left₀ e0 index_three (by
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right ((pow_le_of_le_one (lt_min ε0 one_pos).le (min_le_right _ _) e0).trans
    (min_le_left _ _)) (by positivity)).trans h)
theorem theta_proportionality {x y : κ → ℂ} {a a' : ℂ} (a0 : a ≠ 0) (a1 : a' ≠ 0) (h : ∀ i, y i * a' = x i * a) : valid_params_probabilistic_independence_bounds x y :=
  ⟨a / a', div_ne_zero a0 a1, funext fun i => show y i = a / a' * x i by rw [div_mul_eq_mul_div, eq_div_iff a1, h, mul_comm]⟩
theorem coeff_is_integral {f : ℂ → κ → ℂ} (G : ℂ → ℂ) (hf : ∀ i, DifferentiableAt ℂ (fun t => f t i) 0) (hg : DifferentiableAt ℂ G 0)
    (g_at_base : G 0 ≠ 0) {s : ℂ} (h : ∀ i, deriv (fun t => f t i * G t) 0 = s * (f 0 i * G 0)) (i : κ) :
    deriv (fun t => f t i) 0 = (s - deriv G 0 / G 0) * f 0 i := by
  have : deriv (fun t => f t i) 0 * G 0 + f 0 i * deriv G 0 = s * (f 0 i * G 0) :=
    ((hf i).hasDerivAt.mul hg.hasDerivAt).deriv.symm.trans (h i)
  refine mul_right_cancel₀ g_at_base ?_
  linear_combination this + f 0 i * div_mul_cancel₀ (deriv G 0) g_at_base
theorem composition_differentiable_at_zero_antisymmetric_forms_and_lie_algebra_coordinates {D : data_bundle_almost_complex_lattice_automorphic} {y f} (a : D.is_good_embedding_p_adic_galois_framework y) (h : D.smooth_decay_condition f) : DifferentiableAt ℂ (fun t => f (y t)) 0 :=
  let ⟨_, p, q⟩ := h
  ((p.comp (differentiableOn_pi.2 a.1) fun t u => ⟨_, a.2.1 t u, rfl⟩).congr fun t u =>
    q _ (a.2.1 t u)).differentiableAt (ball_mem_nhds 0 one_pos)
theorem matrix_map_subtype {e : ℕ} (a : ℂ) (x : κ → ℂ) (i c : κ) :
    a * ∏ l, x ((Fin.cons i fun _ => c : Fin (e + 1) → κ) l) = x i * (a * x c ^ e) := by
  simp [Fin.prod_univ_succ, mul_left_comm]

theorem monomial_two_var (t0 : matrix_quadratic_form_bounds.cocycle_and_monotonicity) (u : ℕ → matrix_over g ℤ) {M : ℕ} (hM : 0 < M) : ∃ (ρ : separating_model_data g M → separating_model_data g M) (ζ : separating_model_data g M → ℂ), ∀ σ x x',
    matrix_quadratic_form_bounds.transfer_relation_at_N σ u (2 * M ^ 2) x x' → ∃ k : ℂ, k ≠ 0 ∧ ∀ c, σ (rational_theta_series M x c) = k * (ζ c * rational_theta_series M x' (ρ c)) := by
  have red : ∀ w : fin_g_coproduct g → ℤ, ∃ (c : separating_model_data g M) (ζ : ℂ), ∀ τ : triplet_structure g, (coefficient_true_branch τ fun i => (w i : ℚ) / M) = ζ * rational_theta_series M τ c := by
    intro w
    have a : ∀ i, 0 ≤ w i % M := fun i => Int.emod_nonneg _ (by omega)
    have b : ∀ i, w i % M < M := fun i => Int.emod_lt_of_pos _ (by omega)
    refine ⟨fun i => ⟨(w i % M).toNat, by have := a i; have := b i; omega⟩, _, fun τ =>
      Eq.trans ?_ ((t0 g).1 τ _ fun i => w i / M)⟩
    congr 1; funext i
    have m0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    have e := congrArg (Int.cast : ℤ → ℚ) (Int.emod_add_mul_ediv (w i) M)
    rw [← Int.cast_natCast (w i % M).toNat, Int.toNat_of_nonneg (a i), ← e]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp
  choose ρ ζ hρ using fun c : separating_model_data g M => red (u (2 * M ^ 2) *ᵥ fun i => ((c i : ℕ) : ℤ))
  refine ⟨ρ, ζ, fun σ x x' ⟨v, mv, matrix_map_subtype⟩ => mv.val.imp fun k a => ⟨a.1, fun c => ?_⟩⟩
  have := a.2 M _ (by positivity) dvd_rfl fun i => ((c i : ℕ) : ℤ)
  simp only [Int.cast_natCast] at this
  rw [← hρ, ← matrix_quadratic_form_bounds.poly_q.theta_integer_shift t0 x' hM (w' := v (2 * M ^ 2) *ᵥ fun i => ((c i : ℕ) : ℤ)) fun i => ?_]
  · exact this
  · rw [← Pi.sub_apply, ← Matrix.sub_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (matrix_map_subtype i j).mul_right _
theorem has_deriv_at_zero_under_base_conditions {M c 𝒯} (B : matrix_quadratic_form_bounds.Base g M c 𝒯) {x : ℂ → Fin g → Fin g → ℂ} (d : DifferentiableAt ℂ x 0)
    (m : ∀ᶠ r in 𝓝 (0 : ℂ), of (x r) ∈ symm_implies g) {s : ℂ}
    (h : ∀ i, deriv (fun r => rational_theta_series M (of (x r)) i) 0 = s * rational_theta_series M (of (x 0)) i) : HasDerivAt x 0 0 := by
  have d1 := d.hasDerivAt
  generalize deriv x 0 = Δ at d1
  have m0 := m.self_of_nhds
  have en := fun i j => hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i) j
  have witt_trunc_lift : ∀ i j, Δ j i = Δ i j := fun i j =>
    ((en j i).congr_of_eventuallyEq (m.mono fun r u => u.1.apply j i)).unique (en i j)
  have l : HasDerivAt (fun r : ℂ => x 0 + r • Δ) Δ 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const Δ).const_add (x 0)
  have p_adic_prime_nonzero : x 0 = x 0 + (0 : ℂ) • Δ := by rw [zero_smul, add_zero]
  have e : ∀ r : ℂ, automorphic_forms.integer_matrix_properties.witt_trunc_lift (x 0 + r • Δ) = of (x 0 + r • Δ) := fun r => Matrix.ext fun i j => by
    have : x 0 j i = x 0 i j := m0.1.apply i j
    simp only [automorphic_forms.integer_matrix_properties.witt_trunc_lift, of_apply, Pi.add_apply, Pi.smul_apply, this, witt_trunc_lift i j]
    ring
  have ev : ∀ᶠ r : ℂ in 𝓝 0, of (x 0 + r • Δ) ∈ symm_implies g :=
    (l.continuousAt.eventually (automorphic_forms.integer_matrix_properties.symmetrize_nearby_membership (by rw [e, ← p_adic_prime_nonzero]; exact m0))).mono fun r u => e r ▸ u
  obtain rfl : Δ = 0 := B.derivative_injectivity _ m0 (of Δ) s (Matrix.ext witt_trunc_lift) fun i =>
    have f := (B.jet_implies i _ m0).hasFDerivWithinAt
    (f.comp_hasDerivAt_of_eq 0 l ev p_adic_prime_nonzero).deriv.trans ((f.comp_hasDerivAt 0 d1 m).deriv.symm.trans (h i))
  exact d1

theorem opaque_main_result_with_many_hypotheses_antisymmetric_forms_and_lie_algebra_coordinates (compatible_structure_canonical_family : matrix_quadratic_form_bounds.self_referential_minimal_divisor_alt) (a2 : matrix_quadratic_form_bounds.differential_order) (st : matrix_quadratic_form_bounds.power_existence_for_subgroups) (lc : matrix_quadratic_form_bounds.jet_extension_local) (t0 : matrix_quadratic_form_bounds.cocycle_and_monotonicity) (c0 : matrix_quadratic_form_bounds.eigenvalue_bound_set) (integer_null_vector_existence_result : matrix_quadratic_form_bounds.global_approximation_property) (delta_eq_difference : matrix_quadratic_form_bounds.good_uniformization_hypotheses.s_unit_equation_bound)
    (map_ofReal_formula : matrix_quadratic_form_bounds.good_uniformization_hypotheses.rational_point_modular_growth) (theta_specialization : automorphic_forms_lie_algebra.analytic_torsor_property) (fr : realization_and_frame_condition) (lv : F.theta_abelian_variety_heights) : separation_implies_matrix_representation := fun g D _ π s T is M m0 ad_J_is_idempotent_cubed => by
  classical
  obtain ⟨b, rfl, h⟩ := good_config_implies_basis s
  have l1 := matrix_quadratic_form_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds
  have choice_q_H_pi_bound := matrix_quadratic_form_bounds.helper_lemma
  replace is := heegner_condition_equiv_pointwise.1 is
  obtain ⟨N, 𝒯, nilpotent_part_in_domain, lam_eq⟩ : ∃ N 𝒯, M ∣ N ∧ matrix_quadratic_form_bounds.filtration_pair g N 𝒯 :=
    let ⟨M₀, a, q⟩ := compatible_structure_canonical_family g; let ⟨𝒯, r⟩ := q (M₀ * M) (mul_pos a m0) (Dvd.intro _ rfl); ⟨_, 𝒯, Dvd.intro_left _ rfl, r⟩
  obtain ⟨s1, -, s2, n0, -⟩ := a2 g N 𝒯 lam_eq
  obtain ⟨e, e0, -, cancellation_mod_three⟩ := st g N 𝒯 lam_eq
  replace lc := lc g N 𝒯 lam_eq
  obtain ⟨triangular_action_conditions, -, _, c', _, -, -, -, -, -, B⟩ := lam_eq
  obtain ⟨t, ht⟩ : ∃ t : vec_2 D.n ℝ → triplet_structure g, ∀ τ ∈ symm_implies g, t (π τ) = τ := ⟨_, h.bij.2.1.leftInvOn_invFunOn⟩
  have ind : ∀ {P : vec_2 D.n ℝ → Prop}, (∀ τ ∈ symm_implies g, P (π τ)) → ∀ y ∈ D.X, P y := fun a y m =>
    let ⟨τ, u, q⟩ := h.bij.2.2 m; q ▸ a τ u
  obtain ⟨im, H, h1, p, q, p0, q0, h2⟩ := h.wt ht fr theta_specialization
  obtain ⟨r, hr⟩ : ∃ r, r + 1 = 2 * e * q := ⟨_, Nat.succ_pred_eq_of_pos (by positivity)⟩
  obtain ⟨Φ, f1, f2⟩ : ∃ Φ : multiplicative_submultiplicative g →* gl_int D.n, (∀ β, preserves_structure D.L D.y₀ (Φ β)) ∧ ∀ β, structure_equiv_lift b β.1 (Φ β).1 := by
    choose Φ f1 f2 using h.exists_dual_element_for_beta choice_q_H_pi_bound
    exact ⟨.mk' Φ fun β δ => Units.ext ((f2 _).is_lift_unique h.inj (unit_mul_inv _) ((f2 β).mul (f2 δ))), f1, f2⟩
  have le : (lift_matrix_invariance g N).map Φ ≤ D.tag_of M := by
    rintro _ ⟨β, u, rfl⟩
    refine ((lv D M).1 _).2 ⟨f1 β, matrix_congruent_mod_n_iff_antisymmetric_forms_and_lie_algebra_coordinates.2 (((f2 β).truncated_composition_in_kernel M).is_lift_unique (w' := gamma_existence_2 M β⁻¹.1) (h.coord_injective_zmod m0)
      (by rw [← map_mul, unit_mul_inv, map_one]) fun x => ?_)⟩
    rcases B.gamma_component_divisibility β u with a | a <;> rw [equiv_mod_iff_map_eq.1 (rel_dvd_of_dvd (nilpotent_part_in_domain.mul_left 2) a)] <;> simp
  have nm : ∀ i, (fun y => rational_theta_series N (t y) i) ∈ good_tuple_structure_polynomial_representation_and_determinant_solvers.product_height D := fun i => h.product_height ht fr theta_specialization (f := fun τ => rational_theta_series N τ i) (B.jet_implies i)
    (automorphic_forms.matrix_trace_polynomial_growth.norm_eval_has_polynomial_growth delta_eq_difference map_ofReal_formula _)
  have H0 : ∀ y ∈ D.X, H y ^ (p * e) ≠ 0 ∧ t y ∈ symm_implies g := ind fun τ m => ⟨pow_ne_zero _ (h2 τ m).1, (ht τ m).symm ▸ m⟩
  refine ⟨(lift_matrix_invariance g N).map Φ, p * e, Fin (r + 1) → separating_model_data g N, inferInstance, fun y I => H y ^ (p * e) * ∏ l, rational_theta_series N (t y) (I l),
    ⟨⟨mul_pos p0 e0, m0, ad_J_is_idempotent_cubed, ⟨le, ⟨fun z => ?_⟩⟩, fun I => ⟨mul_mem (pow_mem h1 _) (prod_preserves_S fun l _ => nm (I l)), ?_⟩⟩,
      ind fun τ m => ind fun τ' m' ⟨z, z0, a⟩ => ?_, fun y a z w => ?_, ind fun τ m => ?_⟩, fun σ y y' u mk => ?_⟩
  · refine (Subgroup.finiteIndex_of_le (Subgroup.le_comap_map Φ (lift_matrix_invariance g N))).index_ne_zero ?_
    rw [Subgroup.index_comap]
    refine Subgroup.relIndex_eq_zero_of_le_right (fun γ u => ?_) z
    obtain ⟨β, a⟩ := h.surjectivity_onto_X choice_q_H_pi_bound l1 (gamma_in_level3_implies_L_property lv u)
    exact ⟨β, Units.ext ((f2 β).is_lift_unique h.inj (unit_mul_inv _) a)⟩
  · rintro _ ⟨β, u, rfl⟩
    refine ind fun τ m => ?_
    obtain ⟨z, -, a⟩ := (s1 β).1 u τ m
    obtain ⟨c, c1, -⟩ := max_bound_bounded_arithmetic_instances_3_2 (n0 τ m)
    have w := (cancellation_mod_three 1 _ (MvPolynomial.isHomogeneous_X ℂ c)).inv β u τ m
    simp only [MvPolynomial.eval_X, a, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at w
    beta_reduce
    rw [← h.multiplicative_action_instance choice_q_H_pi_bound (f2 β) m, ht τ m, ht _ (matrix_quadratic_form_bounds.poly_q.group_action_preserves_subset choice_q_H_pi_bound β m), a]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const]
    rw [show z ^ (r + 1) = ((den β.1 τ).det ^ q) ^ e by
      rw [hr, pow_mul, mul_right_cancel₀ (pow_ne_zero _ c1) w, pow_right_comm], pow_mul, ← mul_assoc, ← mul_pow, (h2 τ m).2 β _ (f2 β)]
    ring
  · obtain ⟨c, c1, -⟩ := max_bound_bounded_arithmetic_instances_3_2 (n0 τ m)
    have a' : ∀ i, rational_theta_series N τ' i * (H (π τ') ^ (p * e) * rational_theta_series N τ' c ^ r) = rational_theta_series N τ i * (z * (H (π τ) ^ (p * e) * rational_theta_series N τ c ^ r)) :=
      fun i => by
        have := congrFun a (Fin.cons i fun _ => c)
        simp only [Pi.smul_apply, smul_eq_mul, matrix_map_subtype, ht τ m, ht τ' m'] at this
        rw [this, mul_left_comm]
    have g_at_base := mul_ne_zero z0 (mul_ne_zero (pow_ne_zero (p * e) (h2 τ m).1) (pow_ne_zero r c1))
    obtain ⟨β, u, rfl⟩ := B.sep τ m τ' m' (theta_proportionality g_at_base (right_ne_zero_of_mul ((a' c).trans_ne (mul_ne_zero c1 g_at_base))) a')
    exact ⟨_, le ⟨β, u, rfl⟩, _, rfl, h.multiplicative_action_instance choice_q_H_pi_bound (f2 β) m⟩
  · have o := H0 _ (a.2.1 0 (mem_ball_self one_pos))
    obtain ⟨c, c1, -⟩ := max_bound_bounded_arithmetic_instances_3_2 (n0 _ o.2)
    exact im y a (has_deriv_at_zero_under_base_conditions B (x := fun r => t (y r)) (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      composition_differentiable_at_zero_antisymmetric_forms_and_lie_algebra_coordinates a (h.matrix_eq_entrywise ht fr theta_specialization i j).1) (mem_of_superset (ball_mem_nhds 0 one_pos) fun r u => (H0 _ (a.2.1 r u)).2)
      (coeff_is_integral (f := fun r => rational_theta_series N (t (y r))) (fun x => H (y x) ^ (p * e) * rational_theta_series N (t (y x)) c ^ r) (fun i => composition_differentiable_at_zero_antisymmetric_forms_and_lie_algebra_coordinates a (nm i).1)
        (((composition_differentiable_at_zero_antisymmetric_forms_and_lie_algebra_coordinates a h1.1).pow _).mul ((composition_differentiable_at_zero_antisymmetric_forms_and_lie_algebra_coordinates a (nm c).1).pow r)) (mul_ne_zero o.1 (pow_ne_zero r c1))
        fun i => by simpa only [matrix_map_subtype] using w (Fin.cons i fun _ => c)))
  · obtain ⟨S, u, a⟩ := B.Z_F_family τ m
    have ev : ∀ y, MvPolynomial.eval (fun I : Fin (r + 1) → separating_model_data g N => H y ^ (p * e) * ∏ l, rational_theta_series N (t y) (I l))
        (∏ i ∈ S, MvPolynomial.X fun _ => i) = (H y ^ (p * e)) ^ 4 ^ g * matrix_quadratic_form_bounds.Z_F_family N S (t y) ^ (r + 1) := fun y => by
      simp only [map_prod, MvPolynomial.eval_X, Fin.prod_const]
      rw [Finset.prod_mul_distrib, Finset.prod_const, B.card S u, Finset.prod_pow, matrix_quadratic_form_bounds.Z_F_family]
    obtain ⟨l, hl⟩ := (threshold_count ℝ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.coord_injective)
    have pc : ContinuousOn π (symm_implies g) := ((l.continuous_of_finiteDimensional.comp_continuousOn (l1 g).2.2.1).const_smul
      (2 : ℝ)⁻¹).congr fun x v => by
        change _ = (2 : ℝ)⁻¹ • l (cast_to_complex x)
        rw [h.cast_to_complex x v, map_smul, inv_smul_smul₀ two_ne_zero]
        exact (LinearMap.congr_fun hl _).symm
    refine ⟨4 ^ g, ∏ i ∈ S, MvPolynomial.X fun _ => i, by positivity, ?_, (ev _).trans_ne (mul_ne_zero
      (pow_ne_zero _ (pow_ne_zero _ (h2 τ m).1)) (pow_ne_zero _ (by rw [ht τ m]; exact a))), fun ε ε0 => ?_⟩
    · rw [← B.card S u, Finset.card_eq_sum_ones]
      exact .prod _ _ _ fun i _ => MvPolynomial.isHomogeneous_X _ _
    obtain ⟨K, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := lc _ (lt_min ε0 one_pos)
    refine ⟨π '' K, Set.forall_mem_image.2 fun x v => h.bij.1 (matrix_right_inverse v), matrix_left_inverse.image_of_continuousOn (pc.mono matrix_right_inverse), ind fun x v w _ => ?_⟩
    obtain ⟨β, o, x', v', rfl⟩ := unit_shift_lemma S u x v (scaling_factor_existence r.succ_ne_zero ε0 (by positivity) (norm_nonneg _) (by
      obtain ⟨c, -, c1⟩ := max_bound_bounded_arithmetic_instances_3_2 (n0 x v)
      have := norm_le_pi_norm (fun I : Fin (r + 1) → separating_model_data g N => H (π x) ^ (p * e) * ∏ l, rational_theta_series N x (I l)) fun _ => c
      rw [Fin.prod_const, norm_mul, norm_pow (rational_theta_series N x c)] at this
      rw [ev, ht x v, norm_mul, norm_pow (_ ^ _), norm_pow (matrix_quadratic_form_bounds.Z_F_family N S x)] at w
      refine le_of_mul_le_mul_left (le_trans ?_ w) (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (h2 x v).1)) _)
      rw [mul_left_comm, pow_right_comm ‖rational_theta_series N x‖, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) c1 _) (norm_nonneg _)).trans this) _) ε0.le))
    exact ⟨_, ⟨β, o, rfl⟩, _, ⟨x', v', rfl⟩, h.multiplicative_action_instance choice_q_H_pi_bound (f2 β) (matrix_right_inverse v')⟩
  · obtain ⟨abs_le_one_cases, τ, _, w, ⟨τ₁, v, β, m, -, embed_torsion⟩, -, -, a⟩ := (is σ y y' u).1 mk
    obtain ⟨ρ, ζ, a1⟩ := monomial_two_var t0 v triangular_action_conditions
    obtain ⟨ρ', ζ', -, -, a2⟩ := B.mono β⁻¹
    obtain ⟨v', m', inv_apply_2⟩ := (c0 g _ _ _ _ m).1
    have o : 0 < 2 * N ^ 2 := by positivity
    refine ⟨of fun I I' => if (fun l => ρ'.symm (ρ (I l))) = I' then ∏ l, ζ (I l) * ζ' (ρ'.symm (ρ (I l))) else 0, ind fun x' z' => ?_⟩
    obtain ⟨x, over_morphism_component_properties⟩ := integer_null_vector_existence_result g _ _ _ _ m' _ o _ (matrix_quadratic_form_bounds.poly_q.group_action_preserves_subset choice_q_H_pi_bound β⁻¹ z')
    replace over_morphism_component_properties := ((inv_apply_2 _ o).2.2 _ _).2 over_morphism_component_properties
    obtain ⟨k, kappa_injective, a1⟩ := a1 σ _ _ over_morphism_component_properties
    obtain ⟨z, z0, a2⟩ := a2 x' z'
    replace z0 : z ≠ 0 := fun y => pow_ne_zero _ (((choice_q_H_pi_bound g).2.1 β⁻¹).2 x' z').1 (by rw [← z0, y, zero_pow (by positivity)])
    obtain ⟨v₁, m₁, c₁⟩ := over_morphism_component_properties
    have e₁ : intertwining_data_cone_pullback_descent σ x x' fun K => β.1 * v₁ K := ⟨_, v₁, β, m₁, (matrix_quadratic_form_bounds.poly_q.action_inv_right choice_q_H_pi_bound β z').symm, fun _ _ => rfl⟩
    obtain ⟨u₁, a₁⟩ := e₁.is_isogeny_relation_lifting choice_q_H_pi_bound c0 integer_null_vector_existence_result h.tolie_algebra_basis_structure
    have matrix_right_inverse : ∀ K, K ∣ M → int_to_real_matrix_map K (u₁ K) = int_to_real_matrix_map K (u K) := fun K d => by
      have K0 := Nat.pos_of_dvd_of_pos d m0
      have d' : K ∣ 2 * N ^ 2 := (((d.trans nilpotent_part_in_domain).trans (dvd_pow_self N two_ne_zero))).mul_left 2
      obtain ⟨_, i⟩ := e₁.lift_mul_invariance choice_q_H_pi_bound c0 integer_null_vector_existence_result K0
      refine (a₁ K K0).is_lift_unique (h.coord_injective_zmod K0) i ?_
      rw [map_mul, equiv_mod_iff_map_eq.1 (m₁.galois_equivariant_pair_implies_approx_sequence K _ o d'), equiv_mod_iff_map_eq.1 (rel_dvd_of_dvd d' c₁), ← equiv_mod_iff_map_eq.1 (m.galois_equivariant_pair_implies_approx_sequence K _ o d'), ← map_mul, ← embed_torsion K K0]
      exact a K K0
    refine ⟨π x, ⟨u₁, (is _ _ _ _).2 ⟨matrix_congruent_mod_n_iff_antisymmetric_forms_and_lie_algebra_coordinates.2 ((matrix_right_inverse 3 ad_J_is_idempotent_cubed).trans (matrix_congruent_mod_n_iff_antisymmetric_forms_and_lie_algebra_coordinates.1 abs_le_one_cases)), _, _, _, e₁, rfl, rfl, a₁⟩, matrix_congruent_mod_n_iff_antisymmetric_forms_and_lie_algebra_coordinates.2 (matrix_right_inverse M dvd_rfl)⟩,
      theta_proportionality (pow_ne_zero (p * e) (h2 x' z').1) (mul_ne_zero ((map_ne_zero σ).2 (pow_ne_zero (p * e) (h2 x m₁.src).1))
        (pow_ne_zero (r + 1) (mul_ne_zero kappa_injective z0))) fun I => ?_⟩
    have a3 : ∀ c, σ (rational_theta_series N x c) = k * z * (ζ c * ζ' (ρ'.symm (ρ c)) * rational_theta_series N x' (ρ'.symm (ρ c))) := fun c => by
      rw [a1, ← ρ'.apply_symm_apply (ρ c), a2, ρ'.apply_symm_apply]
      ring
    simp only [mulVec, dotProduct, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, map_mul, map_prod,
      ht x' z', ht x m₁.src, a3]
    simp only [Finset.prod_mul_distrib, Fin.prod_const]
    ring

end almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups
