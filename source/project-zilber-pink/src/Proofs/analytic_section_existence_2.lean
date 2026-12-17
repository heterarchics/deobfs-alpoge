import Proofs.eigenvalue_rigidity_transfer

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.main_hypotheses_bundle_automorphic_transfer_framework_2
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.galois_descent_framework almost_complex_lattice_automorphic.galois_descent_framework.matrix_flow_and_coordinate_transform Matrix Complex Filter Topology
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level uniformly_expressible_family)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V)
open group_action_analytic_solution.polynomial_data_structure (membership_implies_condition)

section
variable {D : data_bundle_almost_complex_lattice_automorphic} {K : matrix_inverse_data D} (H : good_element_structure_graded_factorization_step) {k w r M : ℕ} {θ θ' θ₂ : vec_2 D.n ℝ → Fin r → ℂ} {ψ ψ₂ : vec_2 D.n ℝ → vec_2 D.n ℝ} {J J₂ f f' : function_fin_to_complex D}
  {x y : vec_2 D.n ℝ} {z z' : ℂ × vec_2 D.n ℂ} {ξ : vec_2 D.n ℂ} {d d₂ : compatible_data D} {g e : sq_matrix D.n ℝ} {σ : ℂ ≃+* ℂ} {γ : gl_int D.n}
include H
variable (B : cartan_matrix_condition 3 k θ)
include B
theorem hermitian_det_algebraic_integer (i_e_anticommutation : idempotent_projection D e) (S : sigma_conjugation_pairing d.σ θ) (hx : x ∈ D.X) (h : ∀ v, matroid_structure_entropy_decomposition_determinant_4 K k θ x (D.pm x *ᵥ v) d.σ) (j : K.flat_up_to_order d k θ θ') (l : good_point_structure_analytic_rigidity_jet_transfer K k θ θ' ψ J d.y') :
    ∃ a, shift_le_x K k θ θ d.σ (ψ d.y') a ∧ ∀ w f f', analytic_at_point_galois_descent_framework D f' (ψ d.y') → K.J d w f (p_is_unit w ψ J f') → K.J a w f f' := by
  obtain ⟨c, c1, c2, abs_le_one_cases, main_result_step_three⟩ := construct_c_from_theta_data H d i_e_anticommutation B l ((unit_scale H three_pos dvd_rfl B d.ok.1).matrix_conjugate H j) (all H B S i_e_anticommutation hx hx h j l)
  obtain ⟨a, a1, -, a3, -, -, -, a_le_t_minus_invR_times_J_with_Q⟩ := (H.over_matrix_identity D K d).2.2.2.2.2.2.2.1 c c2
  have := fun w f f' o j => a_le_t_minus_invR_times_J_with_Q w f _ f' j (main_result_step_three w f' o)
  exact ⟨a, ⟨by rw [a1, c1]; rfl, a3.trans abs_le_one_cases, fun i => this _ _ _ (theta_indexed_property_holds H B l.lift_zero_mem i) (((alg_hom_rename H (j i)).2.2 _).2 (l.coefficient_true_branch i))⟩, this⟩
theorem linearized_section_existence {α β} {a : ℕ} {t : ℂ} (a0 : 0 < a) (q : uniformly_expressible_family D (map_to_real_x α)) (p : uniformly_expressible_family D g) (b : uniformly_expressible_family D β) (bound_iterated : β *ᵥ D.y₀ = D.y₀) (s : map_to_real_x α * g = g * β)
    (l1 : ∀ u a, analytic_at_point_galois_descent_framework D u D.y₀ → u D.y₀ ≠ 0 → (∀ᶠ y in 𝓝[D.X] D.y₀, u (β *ᵥ y) = a * u y) → ∀ᶠ y in 𝓝[D.X] D.y₀, u y = u D.y₀)
    (choice_q_H_pi_bound : ∀ φ : _ → vec_2 D.n ℝ, (∀ i, analytic_at_point_galois_descent_framework D (fun y => K.cd (φ y) i) D.y₀) → (∀ᶠ y in 𝓝[D.X] D.y₀, φ y ∈ D.X ∧ φ (β *ᵥ y) = β *ᵥ φ y) →
      ∃ L : vec_2 K.N ℂ →L[ℂ] vec_2 K.N ℂ, ∀ᶠ y in 𝓝[D.X] D.y₀, K.cd (φ y) = L (K.cd y)) (d : compatible_data D) (l : good_point_structure_analytic_rigidity_jet_transfer K k θ θ' ψ J D.y₀) (i : injective_derivative_criterion K k θ' D.y₀ 1)
    (e : ψ D.y₀ = g *ᵥ D.y₀) (h : ∀ᶠ y in 𝓝[D.X] D.y₀, ∀ I : Fin a → Fin r, ∏ m, fiber_set_bounded_dependence_structure D β k (θ' · (I m)) y =
      t * ∏ m, p_is_unit k ψ J (fiber_set_bounded_dependence_structure D (map_to_real_x α) k (θ · (I m))) y) (v) : ∃ z, strong_transcendental_witness K k θ θ' ψ J D.y₀ z (D.pm (g *ᵥ D.y₀) *ᵥ v) := by
  obtain ⟨_, o, -⟩ := B.1
  obtain ⟨O, one_le_I_one, one_le_two_pow_nat⟩ := (H.embed_to_r_vector D K 3 k r θ three_pos dvd_rfl B _ l.lift_zero_mem).2.1
  obtain ⟨J', l', e'⟩ := l.map_submodule_by_linear H d p
  have T := bound_iterated ▸ group_action_continuous_analytic_rigidity_jet_transfer b zero_mem_V
  have j := fun {g} (a : uniformly_expressible_family D g) {y} (m : y ∈ D.X) => pow_ne_zero k (galois_descent_framework.K.cocycle_property H.cn a m).1
  have f : map_to_real_x α *ᵥ ψ D.y₀ = ψ D.y₀ := by rw [e, mulVec_mulVec, s, ← mulVec_mulVec, bound_iterated]
  have c : ∀ᶠ y in 𝓝[D.X] D.y₀, g⁻¹ *ᵥ ψ (β *ᵥ y) = β *ᵥ g⁻¹ *ᵥ ψ y := by
    filter_upwards [h, l.Z_satisfies_relation H, T.eventually (l.Z_satisfies_relation H), T (l.ultralimit H one_le_I_one), l.ultralimit H (group_action_continuous_analytic_rigidity_jet_transfer q l.lift_zero_mem (f.symm ▸ one_le_I_one :))] with y one_le_y_x y2 h_zero_set_cover def_delta_weighted_term h_self_of_nhds_2
    have u : valid_params_probabilistic_independence_bounds (θ (ψ (β *ᵥ y))) fun i => fiber_set_bounded_dependence_structure D β k (θ' · i) y := relation_transitivity_theta_evaluation_matrix_construction h_zero_set_cover.theta_proportionality ⟨_, inv_ne_zero (j b y2.m), funext fun i => div_eq_inv_mul _ _⟩
    rw [one_le_two_pow_nat _ def_delta_weighted_term _ h_self_of_nhds_2 (relation_transitivity_theta_evaluation_matrix_construction u (relation_symmetry_theta_evaluation_matrix_construction (relation_transitivity_theta_evaluation_matrix_construction ⟨_, div_ne_zero (pow_ne_zero k y2.n) (j q y2.lift_zero_mem), funext fun i => by
      simp only [p_is_unit, fiber_set_bounded_dependence_structure, Pi.smul_apply, smul_eq_mul]; ring⟩ (divisibility_product_criterion (a := fun i => p_is_unit k ψ J (fiber_set_bounded_dependence_structure D (map_to_real_x α) k (θ · i)) y) a0
        (u.elim fun s w => w.2 ▸ smul_ne_zero w.1 (o.model.ne _ h_zero_set_cover.lift_zero_mem)) one_le_y_x)))), mulVec_mulVec, mulVec_mulVec,
      ← mul_nonsing_inv_cancel_right g (map_to_real_x α) p.1.1, s, mul_assoc g, nonsing_inv_mul_cancel_left _ _ p.1.1]
  obtain ⟨L, hL⟩ := choice_q_H_pi_bound _ l'.p ((l'.e.and c).mono fun _ m => ⟨m.1.1, m.2⟩)
  have vec_to_int := ((H.it D _).2.1 _ zero_mem_V l'.j).1
  have c' : ∀ᶠ y in 𝓝[D.X] D.y₀, J' y = J' D.y₀ := factorization_exponent_stability_result (mul_pos B.2.1 a0) vec_to_int (l1 (J' ^ (k * a)) t ((analyticity_equiv K zero_mem_V).2
    (((analyticity_equiv K zero_mem_V).1 l'.j).pow _)) (pow_ne_zero _ l'.n) (by
      filter_upwards [h, e', l'.Z_satisfies_relation H, T.eventually l'.e, c] with y one_le_y_x y2 h_zero_set_cover def_delta_weighted_term h_self_of_nhds_2
      obtain ⟨i, n⟩ := Function.ne_iff.1 (o.model.ne _ (p.2 _ (b.2 _ h_zero_set_cover.lift_zero_mem)))
      have g1 := fun y => derivations_valuations_frobenius.cayley_transform_lie_construction.det_formula_via_eigenvector (y := y) H.ch (invertibility_preserved_under_ofReal b.1).2 ((almost_complex_lattice_automorphic.L.mat_vec_mul_commutes_real_embedding β _).symm.trans (congrArg unit_conjugate bound_iterated))
      have := one_le_y_x fun _ => i
      rw [Fin.prod_const, Fin.prod_const, y2, p_is_unit, galois_descent_framework.K.composition_law_group_action_invariance_and_polynomial_algebra H.cn _ p h_zero_set_cover.lift_zero_mem, s, ← galois_descent_framework.K.composition_law_group_action_invariance_and_polynomial_algebra H.cn _ b h_zero_set_cover.lift_zero_mem, fiber_set_bounded_dependence_structure, def_delta_weighted_term.2, h_self_of_nhds_2, fiber_set_bounded_dependence_structure,
        (g1 _ h_zero_set_cover.lift_zero_mem).trans (g1 _ h_zero_set_cover.m).symm, Pi.smul_apply, smul_eq_mul, mul_div_assoc, mul_pow, mul_pow, ← mul_assoc, ← pow_mul, ← pow_mul] at this
      exact mul_right_cancel₀ (pow_ne_zero _ (div_ne_zero (div_ne_zero n (j p (b.2 _ h_zero_set_cover.lift_zero_mem))) (j b h_zero_set_cover.m))) this))
  have E : ∀ w i, ∀ᶠ y in 𝓝[D.X] D.y₀, hat_map_def K k (θ' · i) (0, K.B *ᵥ w) y = J' y ^ k * hat_map_def K k (fiber_set_bounded_dependence_structure D g k (θ · i)) (0, K.B *ᵥ L w) (g⁻¹ *ᵥ ψ y) :=
    fun w i => by
      filter_upwards [eventually_eventually_nhdsWithin.2 (hL.and (c'.and l'.e)), l'.Z_satisfies_relation H, c', hL] with y one_le_y_x y2 h_zero_set_cover def_delta_weighted_term
      have a := hat_analytic_at_cd K (k := k) y2.lift_zero_mem (transform_preserves_class (k := k) H d K p y2.lift_zero_mem (theta_indexed_property_holds H B (p.2 _ y2.lift_zero_mem) i)) 1
      have : K.hat k (θ' · i) =ᶠ[𝓝 (1, K.cd y)] J' D.y₀ ^ k • K.hat k (fiber_set_bounded_dependence_structure D g k (θ · i)) ∘ (ContinuousLinearMap.id ℂ ℂ).prodMap L := by
        filter_upwards [(pt_continuous_at_cd y2.m 1).eventually one_le_y_x, (continuous_snd.tendsto (1, K.cd y)).eventually (K.op.1.mem_nhds (K.bij.2 y y2.m).1)]
          with u m m'
        have := hat_eval_formula (K := K) (k := k) (s := u.1) (f := fiber_set_bounded_dependence_structure D g k (θ · i)) m.2.2.1
        rw [m.1, (K.bij.1 _ m').2] at this
        exact .trans (by rw [matrix_inverse_data.hat, m.2.2.2, m.2.1]; exact mul_left_comm _ _ _) (congrArg (_ * ·) this).symm
      rw [def_delta_weighted_term] at a
      simp only [hat_map_def, dvd_map, V_B_v_formula, mul_zero, h_zero_set_cover, def_delta_weighted_term, this.fderiv_eq]
      rw [((a.differentiableAt.hasFDerivAt.comp (1, K.cd y) ((ContinuousLinearMap.id ℂ ℂ).prodMap L).hasFDerivAt).const_smul _).fderiv]
      rfl
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero L.toLinearMap).2 fun w (z : L w = 0) =>
    congrArg Prod.snd (i (0, w) fun m => by
      simpa only [hat_map_def, dvd_map, V_B_v_formula, mul_zero, z, Prod.mk_zero_zero, map_zero] using (E w m).self_of_nhdsWithin zero_mem_V)) (property_z_monotone_in_R K (g⁻¹.map ofReal *ᵥ v))
  refine ⟨_, fun m => ((E w m).and (e'.and l'.e)).mono fun y u => u.1.trans ?_⟩
  rw [u.2.1, exchange_2 H p u.2.2.1 (theta_indexed_property_holds H B (p.2 _ u.2.2.1) m), show L w = _ from hw, B_mul_eq_pm_y0, mulVec_mulVec _ (g.map ofReal),
    (derivations_valuations_frobenius.cayley_transform_lie_construction.commutation_relations (invertibility_preserved_under_ofReal p.1).2 (almost_complex_lattice_automorphic.L.mat_vec_mul_commutes_real_embedding g _).symm).1, mulVec_mulVec v, mul_assoc, int_to_complex_vec p, mul_one, p_is_unit]
omit B in
theorem main_valuation_existence : unipotent_element_case := fun D K k r θ B σ e α N a r' η c hc n i_e_anticommutation triangular_action_conditions projective_three_points B' h_proj_onto_lie sc p S p1 p2 => by
  have a0 := Nat.pos_of_mul_pos_left B'.2.1
  obtain ⟨_, o, -⟩ := B.1
  obtain ⟨_, o', -⟩ := B'.1
  have q := galois_descent_framework.K.rational_matrix_to_real_group n.1.1
  have f : map_to_real_x α *ᵥ c = c := n.2.2.1
  obtain ⟨g, β, t_is_divisible_by_p, b, rfl, bound_iterated, s, l1, choice_q_H_pi_bound⟩ := lex_surjective H K hc n
  have h_fourier_cond := ((H.cn D).2.1 g t_is_divisible_by_p).1
  have i : g⁻¹ *ᵥ g *ᵥ D.y₀ = D.y₀ := by rw [mulVec_mulVec, nonsing_inv_mul g t_is_divisible_by_p.1.1, one_mulVec]
  let d : compatible_data D := ⟨σ, _, _, _, 1, hc, zero_mem_V, invertibility_preserved_under_ofReal h_fourier_cond.1, one_ne_zero, by
    have : ∀ i j, σ (D.embed_right_real (g *ᵥ D.y₀) i j) = D.embed_right_real (g *ᵥ D.y₀) i j := fun i j => by simp [data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad, Matrix.sum_apply, unit_conjugate, sc]
    rw [show (D.filter_add_step _).map σ = D.filter_add_step (g *ᵥ D.y₀) from Matrix.ext fun i j => by simp [data_bundle_almost_complex_lattice_automorphic.filter_add_step, sq, mul_apply, this, h_proj_onto_lie, map_ofNat],
      ← (derivations_valuations_frobenius.cayley_transform_lie_construction.commutation_relations (invertibility_preserved_under_ofReal h_fourier_cond.1).2 ((almost_complex_lattice_automorphic.L.mat_vec_mul_commutes_real_embedding _ _).symm.trans (congrArg unit_conjugate i))).2, mul_assoc, group_action_analytic_solution.polynomial_data_structure.idempotent_padic_matrix_lie_algebra (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.scaled_y0 hc)]⟩
  have pp := fun x m y m' => relation_transfer_under_sigma (x := x) (y := y) a0 p1 m m' (o.model.ne x m)
  have S' : sigma_conjugation_pairing d.σ θ := fun y m => (S y m).imp (.imp fun x u => ⟨u.1, pp x u.1 y m u.2⟩) (.imp fun x u => ⟨u.1, pp y m x u.1 u.2⟩)
  obtain ⟨θ', ψ, J, j, l, e1⟩ := energy_minus_max_def (K := K) H B (mul_one k).symm three_pos dvd_rfl B S' hc (pp _ hc _ hc p)
  obtain ⟨η', ψ', J', j', l', e2⟩ := energy_minus_max_def (K := K) (d := d) H B rfl triangular_action_conditions projective_three_points B' S hc p
  obtain ⟨t, t0, u⟩ := existence_of_nonzero_scalar_j H j' l'.e p1
  rw [mul_one] at u
  obtain ⟨O, one_le_I_one, one_le_two_pow_nat⟩ := (H.embed_to_r_vector D K 3 k r θ three_pos dvd_rfl B _ hc).2.1
  have c1 : ∀ᶠ y in 𝓝[D.X] d.y', ψ y ∈ D.X ∧ η' y = (J y ^ (k * a) * t⁻¹) • η (ψ y) := by
    filter_upwards [l.Z_satisfies_relation H, l'.e, eventually_all.2 fun I => ((alg_hom_rename H (scaling_preserves_relation_analytic_rigidity_jet_transfer j I)).2.2 _).1 (u I), l.ultralimit H (e1.symm ▸ one_le_I_one :),
      l'.ultralimit H (e2.symm ▸ one_le_I_one :)] with y one_le_y_x y2 h_zero_set_cover def_delta_weighted_term h_self_of_nhds_2
    have n := o.model.ne _ one_le_y_x.lift_zero_mem
    have h := (one_le_y_x.e.self_of_nhdsWithin one_le_y_x.m).2
    have r := one_le_two_pow_nat _ h_self_of_nhds_2 _ def_delta_weighted_term (relation_transitivity_theta_evaluation_matrix_construction (divisibility_product_criterion a0 (h ▸ smul_ne_zero (pow_ne_zero k one_le_y_x.n) n) h_zero_set_cover) (relation_symmetry_theta_evaluation_matrix_construction one_le_y_x.theta_proportionality))
    obtain ⟨i, n⟩ := Function.ne_iff.1 n
    have := h_zero_set_cover fun _ => i
    simp only [deriv_coefficient_vanishing, Fin.prod_const, h, r, Pi.smul_apply, smul_eq_mul, mul_pow, ← pow_mul, mul_one] at this
    exact ⟨one_le_y_x.lift_zero_mem, by rw [mul_right_cancel₀ (pow_ne_zero a n) this, mul_comm t, mul_inv_cancel_right₀ t0, y2.2, r]⟩
  obtain ⟨t', -, u'⟩ := existence_of_nonzero_scalar_j H j' c1 p2
  rw [mul_one] at u'
  obtain ⟨m, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation, transfer_integral_closure⟩ := existence_of_jet_data (K := K) H d q hc
  obtain ⟨n, n1, shift_two, degree_triple, square_cubic_bound, triple_product_cubic_bound⟩ := existence_of_jet_data (K := K) H d b zero_mem_V
  obtain ⟨x, x1, c0_prime_bound, n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T, -, n_is_positive_choice_cardinality_bounds⟩ := (H.over_matrix_identity D K n).2.2.2.2.2.2.1
  obtain ⟨v, v1, v2, v3, bound_g_by_beta_J, -, -, height_one_spectrum_at_five⟩ := (H.over_matrix_identity D K m).2.2.2.2.2.2.2.1 d (ad_J_is_idempotent_cubed.trans f).symm
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen, -, -, h_val_eq_max⟩ := (H.over_matrix_identity D K v).2.2.2.2.2.2.2.1 x (c0_prime_bound.trans ((degree_triple.trans bound_iterated).trans v3.symm))
  have delta_eq_difference : K.flat_up_to_order d k (rational_hat_eval D α k θ) fun y i => (w.s / d.s) ^ k * fiber_set_bounded_dependence_structure D β k (θ' · i) y := fun i => joint_condition_transfer H (by rw [w_of_EE_identity, v1, x1, m1, n1]; rfl)
    (w_of_WEx_identity.trans (v2.trans double_poly_map)) (W_cubed_zero.trans (n0_times_c0_cubed_bound.trans shift_two)) (by
      rw [W_Ex_zero_if_EE_eigen, delta_le_v0_times_two_pow_T, bound_g_by_beta_J, x1, n1, square_cubic_bound, galois_division_valuation, show ((map_to_real_x α).map ofReal).map d.σ = (map_to_real_x α).map ofReal from Matrix.ext fun i j => by simp [map_to_real_x]]
      refine (congrArg ((β.map ofReal)⁻¹ * ·) ?_).trans (nonsing_inv_mul_cancel_left _ _ (invertibility_preserved_under_ofReal b.1).1)
      change g⁻¹.map ofReal * (map_to_real_x α).map ofReal = _ * g⁻¹.map ofReal
      rw [← monotone_sub, ← monotone_sub, ← mul_nonsing_inv_cancel_right g (map_to_real_x α) t_is_divisible_by_p.1.1, s, mul_assoc g, nonsing_inv_mul_cancel_left _ _ t_is_divisible_by_p.1.1])
    (h_val_eq_max _ _ _ _ (height_one_spectrum_at_five _ _ _ _ (transfer_integral_closure k _ (theta_indexed_property_holds H B (q.2 _ hc) i)) (j i)) ((n_is_positive_choice_cardinality_bounds _ _ _).1 (triple_product_cubic_bound k _ ((congrArg _ bound_iterated).mpr (alg_hom_rename H (j i)).2.1))))
  have s0 := div_ne_zero w.ok.2.2.2.1 d.ok.2.2.2.1
  have P : ∀ v, matroid_structure_entropy_decomposition_determinant_4 K k θ _ (D.pm _ *ᵥ v) σ := fun v => (linearized_section_existence H B (t := t' * t⁻¹ / ((w.s / d.s) ^ k) ^ a) a0 q t_is_divisible_by_p b bound_iterated s l1 choice_q_H_pi_bound d l
    ((unit_scale H three_pos dvd_rfl B hc).matrix_conjugate H j) e1 ((eventually_all.2 fun I => ((alg_hom_rename H (scaling_preserves_relation_analytic_rigidity_jet_transfer delta_eq_difference I)).2.2 _).1 (u' I)).mono fun y h I => by
      have := h I
      simp only [deriv_coefficient_vanishing, rational_hat_eval, p_is_unit, Finset.prod_mul_distrib, Fin.prod_const] at this ⊢
      rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (pow_ne_zero _ s0)), mul_comm, this]
      ring) v).elim fun z h => ⟨d, _, _, _, z, rfl, j, l, e1, h⟩
  obtain ⟨x₀, ⟨one_le_y_x, y2, h_zero_set_cover⟩, def_delta_weighted_term⟩ := hermitian_det_algebraic_integer H B i_e_anticommutation S' hc P j l
  have hη := fun x m i => smul_preserves_domain_condition (jet_implies H (x := x) (B'.2.2.1 i).1 m) t⁻¹
  obtain ⟨f', f1, f2⟩ := H.p_lifts_to_ring D K _ _ _ B x₀ θ _ _ (fun _ => a) (fun i => (η · i)) galois_congruence_uniqueness.D_DX (H.mul_e2_eq_self D _ zero_mem_V).2.1 (fun x m => by
    obtain ⟨c, _, _, _, s, j, l, rfl⟩ := exists_weight_one (K := K) H B S' m
    exact one_le_y_x.trans s.symm ▸ (hermitian_det_algebraic_integer H B i_e_anticommutation (s ▸ S') hc (s ▸ P) j l).imp fun _ => And.left) x₀.ok.2.1 h_zero_set_cover
    fun i => (galois_congruence_uniqueness.rank_in_subset H.cn H.property_B_monotone_in_R H.fintype_index triangular_action_conditions (B'.2.2.1 i) (one_mem _)).2
  have R : ∀ x ∈ D.X, ∃ c : compatible_data D, c.σ = σ ∧ c.y' = x ∧ K.flat_up_to_order c k θ θ ∧ K.flat_up_to_order c (k * a) η (t⁻¹ • η) := fun x m => (f2 x m).imp fun c z =>
    ⟨z.1.1.trans one_le_y_x, z.1.2.1, z.1.2.2, fun i => galois_congruence_uniqueness.J_relation_respects_eq H.over_matrix_identity (z.2 i) (fun _ _ => rfl) ((H.it D _).2.2 _ _ galois_congruence_uniqueness.D_DX
      isPreconnected_connectedComponentIn (fun y m => ⟨(f2 y m).elim fun d z => z.1.2.1 ▸ (alg_hom_rename H (z.2 i)).2.1, hη y m i⟩) _ x₀.ok.2.1
        (((alg_hom_rename H (f1 i)).2.2 _).1 (def_delta_weighted_term _ _ _ (hη _ l.lift_zero_mem i) (((alg_hom_rename H (j' i)).2.2 _).2 (c1.mono fun y m => (congrFun m.2 i).trans (mul_assoc _ _ _))))))⟩
  have t1 := inv_ne_zero t0
  refine fun y hy => ⟨?_, (R y hy).imp fun c z => ⟨z.1, z.2.1, z.2.2.1, _, t1, z.2.2.2⟩⟩
  obtain ⟨x, hx, z⟩ := (S y hy).1
  obtain ⟨c, rfl, rfl, c2, abs_le_one_cases⟩ := R x hx
  obtain ⟨δ, m, z⟩ := (o'.sep _ hy _ c.ok.1).1 (divisibility_ring_equiv _ (relation_transitivity_theta_evaluation_matrix_construction z (relation_transitivity_theta_evaluation_matrix_construction ⟨_, t1, rfl⟩ (galois_congruence_uniqueness.relation_implies_conjugation H.over_matrix_identity abs_le_one_cases))))
  obtain ⟨n, n1, shift_two, degree_triple, square_cubic_bound⟩ := galois_congruence_uniqueness.co_exp_ad_eq_xi (K := K) H.cast_to_complex H.over_matrix_identity c (galois_congruence_uniqueness.set_antitone_in_M projective_three_points m) hy
  obtain ⟨v, v1, v2, -, -, -, -, height_one_spectrum_at_five⟩ := (H.over_matrix_identity D K n).2.2.2.2.2.2.2.1 c (z.trans degree_triple.symm)
  have := fun M k f f' (u : D.symplectic_change_of_basis M k f) (o : δ ∈ D.tag_of M) => height_one_spectrum_at_five k f f f' (galois_congruence_uniqueness.J_relation_respects_eq H.over_matrix_identity (square_cubic_bound k f (jet_implies H u.1 (z ▸ c.ok.1)))
    (fun _ => galois_congruence_uniqueness.agrees_with_f_on_D_M H.cn u o) fun _ _ => rfl)
  exact ⟨v, by rw [v1, n1]; rfl, v2.trans shift_two, fun i => this _ _ _ _ (B.2.2.1 i) (galois_congruence_uniqueness.set_antitone_in_M projective_three_points m) (c2 i), _, t1,
    fun i => this _ _ _ _ (B'.2.2.1 i) m (abs_le_one_cases i)⟩
end

end fast_growing_bounds_algebraic.irreducible_triple_structure.main_hypotheses_bundle_automorphic_transfer_framework_2
