import Proofs.analytic_chart_polynomial_data
import Proofs.operator_eigen_decomposition
import Proofs.alg_indep_product_inv
import Proofs.exponential_growth_bounds
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_solution
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra.good_uniformization_hypotheses
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds is_algebraically_dependent)
open theta_series_lie_algebra.good_uniformization_hypotheses.P (analytic_family_reindex_equiv_no_phi analytic_family_reindex_equiv polynomial_divisibility_vanishing)

theorem etale_nonvanishing_coefficient (finite_algebraic_independence_extraction_symmetric_matrix_founda : finite_algebraic_independence_extraction_symmetric_matrix_foundation_2) (common_multiple_exists : common_multiple_existence_symmetric_matrix_foundation_3) (f1 : solve_linear_system) (f2 : zmod_two) (l_fixes_vector_c : uniform_scaling_bound) : property_dimension_bound := by
  intro G m _ U P f one_point_weighted_sum_probabilistic_independence_bounds j
  rcases U.Ω.eq_empty_or_nonempty with h0 | h0
  · exact ⟨1, one_ne_zero, by simp [h0]⟩
  obtain ⟨s, s1, s2⟩ := (finite_algebraic_independence_extraction_symmetric_matrix_founda _ m (MvPolynomial.zeroLocus ℂ P) id).1 (one_point_weighted_sum_probabilistic_independence_bounds.2 ▸ h0.image _)
  let i : Fin s.card → m := fun a => (s.equivFin.symm a).1
  have t1 : algebraically_independent_symmetric_matrix_foundation (MvPolynomial.zeroLocus ℂ P) fun z => z ∘ i := analytic_family_reindex_equiv_no_phi s1 s.equivFin.symm
  have t2 : ∀ j, algebraic_dependence_symmetric_matrix_foundation (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j := fun j =>
    analytic_family_reindex_equiv (s2 j) s.equivFin.symm
  choose R pair_relation_def hR using t2
  obtain ⟨Q, hQ⟩ := common_multiple_exists _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [pair_relation_def j, j.elim])
  have q_bracket_bound : ∀ z ∈ MvPolynomial.zeroLocus ℂ P, ∀ j, eval_mod_p (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j =>
    let ⟨_, _, k⟩ := hQ (.inl j)
    polynomial_divisibility_vanishing k (hR j z hz)
  obtain ⟨w_is_grade_zero, σ, bound_iterated, k_leq_R_bound⟩ := l_fixes_vector_c G m _ U Q _ i (by
    simp only [MvPolynomial.zeroLocus, Set.setOf_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_eq (MvPolynomial.continuous_eval p) continuous_const) one_point_weighted_sum_probabilistic_independence_bounds.2.subset q_bracket_bound fun w hw => by
    obtain ⟨z, integer_matrix_one, total_scale⟩ := f1 m _ _ i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩
      t1 q_bracket_bound w hw
    exact ⟨z, MvPolynomial.zeroLocus_anti_mono (MvPolynomial.le_vanishingIdeal_zeroLocus P) integer_matrix_one, total_scale⟩
  have le : s.card ≤ Fintype.card (finset_inr_univ G) := by
    have d1 : HasFDerivAt (Prod.fst ∘ σ) (fderiv ℂ (Prod.fst ∘ σ) w_is_grade_zero) w_is_grade_zero :=
      (analyticAt_fst.comp bound_iterated).differentiableAt.hasFDerivAt
    have d2 := (AnalyticAt.pi fun a => analyticAt_pi_iff.1 (U.analytic _ k_leq_R_bound.self_of_nhds.1.2.1) (i a)
      ).differentiableAt.hasFDerivAt
    have d3 := (HasFDerivAt.comp (g := fun y a => U.x y (i a)) (f := Prod.fst ∘ σ) w_is_grade_zero d2 d1).unique
      ((hasFDerivAt_id w_is_grade_zero).congr_of_eventuallyEq (k_leq_R_bound.mono fun w hw => hw.2.2))
    have i_two_ge_one : Function.Injective (fderiv ℂ (Prod.fst ∘ σ) w_is_grade_zero) := fun a b k => by
      have e1 := congrArg (fun L => L a) d3
      have e2 := congrArg (fun L => L b) d3
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e1 e2
      rw [← e1, ← e2]
      exact congrArg _ k
    simpa using LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℂ (Prod.fst ∘ σ) w_is_grade_zero).toLinearMap) i_two_ge_one
  obtain ⟨k⟩ : Nonempty (Fin (s.card + 1) ↪ Option (finset_inr_univ G)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_option]; omega)
  obtain ⟨T, spec_condition_a, hT⟩ := (f2 m _ P i one_point_weighted_sum_probabilistic_independence_bounds.1 t1 fun j => ⟨R j, pair_relation_def j, hR j⟩).2
    fun a => MvPolynomial.X ((k a).elim j f)
  refine ⟨MvPolynomial.optionEquivLeft ℂ _ (MvPolynomial.rename k T), fun e => spec_condition_a
    (MvPolynomial.rename_injective _ k.injective (((map_eq_zero_iff _ (AlgEquiv.injective _)).1 e).trans
      (map_zero _).symm)), fun v boolean_component_weight => ?_⟩
  have integer_matrix_one := (MvPolynomial.mem_zeroLocus_iff.1 (one_point_weighted_sum_probabilistic_independence_bounds.2.superset ⟨v, boolean_component_weight, rfl⟩)) _ hT
  rw [eval_mod_p, ← MvPolynomial.optionEquivLeft_elim_eval, MvPolynomial.eval_rename, ← integer_matrix_one,
    MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
  congr 2
  funext a
  rcases h : k a with _ | p <;> simp [h]

variable {D : data_bundle_almost_complex_lattice_automorphic} {c : chart_data_structure D} {M : ℕ}
theorem membership_preserved_on_X {f f' : vec_2 D.n ℝ → ℂ} (h : f ∈ D.tempered_analytic_functions) (e : ∀ y ∈ D.X, f' y = f y) : f' ∈ D.tempered_analytic_functions :=
  ⟨h.1.imp fun _ x => ⟨x.1, fun y hy => (e y hy).trans (x.2 y hy)⟩, h.2.imp fun _ x => x.imp fun _ z y hy => e y hy ▸ z y hy⟩
theorem compatible_polynomial_data.scaled_y0 {a ρ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation} (h : compatible_polynomial_data c M a ρ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation) (γ : D.tag_of M) {v} (boolean_component_weight : v ∈ c.Ω) : c.pt (a γ v) = multiplicative_action_instance γ.1 (c.pt v) := by
  rw [(h.1 γ v).1, (c.bij.2 _ (polynomial_data_structure.group_action_preserves_subset (polynomial_data_structure.membership_implies_condition γ.2) (c.bij.1 v boolean_component_weight).1)).2.1]
theorem chart_data_structure.co (c : chart_data_structure D) {v} (boolean_component_weight : v ∈ c.Ω) : D.co D.y₀ (c.pt v) = c.B *ᵥ v := by
  rw [← (c.bij.2 _ (c.bij.1 v boolean_component_weight).1).2.2, (c.bij.1 v boolean_component_weight).2]
theorem compactness_of_norm_comparison_set {A κ : Type} [TopologicalSpace A] [T2Space A] [Fintype κ] {K : Set A} (hK : IsCompact K) {f : A → κ → ℂ}
    (hf : ContinuousOn f K) (𝒰 : Finset κ) (C : ℝ) : IsCompact {p ∈ K | ∀ k ∈ 𝒰, ‖f p‖ ≤ C * ‖f p k‖} :=
  hK.of_isClosed_subset (hf.preimage_isClosed_of_isClosed (t := {x : κ → ℂ | ∀ k ∈ 𝒰, ‖x‖ ≤ C * ‖x k‖}) hK.isClosed (by
    simp only [Set.setOf_forall]
    exact isClosed_biInter fun k _ => isClosed_le (by fun_prop) (by fun_prop))) fun _ h => h.1
theorem nonzero_component_from_norm_bound {κ : Type} [Fintype κ] {x : κ → ℂ} {C : ℝ} {k : κ} (h : ‖x‖ ≤ C * ‖x k‖) (n : x ≠ 0) : x k ≠ 0 := fun e =>
  n (norm_le_zero_iff.1 (by rwa [e, norm_zero, mul_zero] at h))
theorem norm_bound_invariance_under_proportionality {κ : Type} [Fintype κ] {x y : κ → ℂ} (p : valid_params_probabilistic_independence_bounds x y) {C : ℝ} {k : κ} : ‖y‖ ≤ C * ‖y k‖ ↔ ‖x‖ ≤ C * ‖x k‖ := by
  obtain ⟨s, hs, rfl⟩ := p
  rw [norm_smul, Pi.smul_apply, norm_smul, mul_left_comm, mul_le_mul_iff_right₀ (norm_pos_iff.2 hs)]
theorem uniform_norm_bound_on_set (c : chart_data_structure D) (hM : 0 < M) {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯} {T 𝒰 : Finset κ} (hT : T ∈ 𝒯)
    (s : T ⊆ 𝒰) (C : ℝ) {a : D.cone_data_approximation_admissibility} {Θ} (e : a.Ext M θ 𝒯 Θ) (n : ∀ p ∈ closedBall 0 1 ×ˢ (D.co D.y₀ '' a.K), Θ p ≠ 0) :
    ∃ R : ℝ, ∀ y ∈ a.set, (∀ k ∈ 𝒰, ‖θ y‖ ≤ C * ‖θ y k‖) → ‖y‖ ≤ R := by
  obtain ⟨e1, e2, η, eta_pos, g_inverse_lipschitz⟩ := e
  obtain ⟨B, hB⟩ := a.extract_witness_from_existential_bounded_field_degree_framework
  obtain ⟨b, hb⟩ := (compactness_of_norm_comparison_set ((isCompact_closedBall _ _).prod (a.annihilator_is_zero.1.image_of_continuousOn
    ((((continuous_const.matrix_mulVec continuous_id).comp_continuousOn c.analytic.2).congr
      fun y hy => (c.bij.2 y hy).2.2.symm).mono a.annihilator_is_zero.2))) e1.continuousOn 𝒰 C).exists_bound_of_continuousOn
    (f := fun p j => (p.1 j)⁻¹) (continuousOn_pi.2 fun j => ContinuousOn.inv₀ (by fun_prop) fun p hp z =>
      Finset.prod_ne_zero_iff.2 (fun k hk => nonzero_component_from_norm_bound (hp.2 k (s hk)) (n p hp.1)) (e2 p hp.1 T hT ⟨j, z⟩))
  refine ⟨B + ∑ j, M * b / 2 * ‖fun i => (a.N j i : ℝ)‖, fun y ⟨t, t0, x, hx, tr⟩ h => ?_⟩
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have evaluation_norm_bound : ∀ j, ‖matrix_quadratic_form_bounds.ex (I * t j / (2 * M))‖ = Real.exp (-(Real.pi * (t j / M))) := fun j => by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    rw [← Complex.norm_exp_ofReal, matrix_quadratic_form_bounds.ex]
    congr 2
    push_cast
    field_simp
    simp
  have p := (g_inverse_lipschitz x hx).self_of_nhdsWithin (a.annihilator_is_zero.2 hx) _ y (fun j => by simpa using (neg_neg_of_pos eta_pos).trans_le (t0 j)) tr
  have k := hb _ ⟨⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (evaluation_norm_bound j).trans_le
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg Real.pi_pos.le (div_nonneg (t0 j) M0.le))))), x, hx, rfl⟩,
    fun k hk => (norm_bound_invariance_under_proportionality p).1 (h k hk)⟩
  refine (norm_le_add_norm_add y _).trans (add_le_add (hB t t0 x hx y tr) (norm_sum_le_of_le _ fun j _ => ?_))
  have matrix_right_inverse := (norm_le_pi_norm _ j).trans k
  rw [norm_inv, evaluation_norm_bound, ← Real.exp_neg, neg_neg] at matrix_right_inverse
  have matrix_left_inverse := Real.add_one_le_exp (Real.pi * (t j / M))
  have unit_shift_lemma := le_mul_of_one_le_left (div_nonneg (t0 j) M0.le) (one_le_two.trans Real.two_le_pi)
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (t0 j) zero_le_two)]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ((div_le_iff₀' M0).1 (by linarith)) zero_le_two) (norm_nonneg _)

theorem p_adic_lift_bound {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯} (hB : D.Base M θ 𝒯)
    (hA : ∀ k, AnalyticOnNhd ℂ (fun v => θ (c.pt v) k) c.Ω) {c₀ : κ} {v} (boolean_component_weight : v ∈ c.Ω) (h0 : θ (c.pt v) c₀ ≠ 0) :
    ∃ f : Fin c.N → κ, Function.Injective (fderiv ℂ (fun y p => matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (c.pt y) (f p)) v) := by
  classical
  obtain ⟨base_result_concludes_main_package, -, -, inj, -⟩ := c.op
  have hR : ∀ k, DifferentiableAt ℂ (fun y => matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (c.pt y) k) v := fun k =>
    ((hA k v boolean_component_weight).div (hA c₀ v boolean_component_weight) h0).differentiableAt
  obtain ⟨f, hf⟩ := finite_subset_dual_separating
    (fun k => (fderiv ℂ (fun y => matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (c.pt y) k) v : (Fin c.N → ℂ) →ₗ[ℂ] ℂ)) fun z hz => by
      obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 ((show ContinuousAt (fun t : ℂ => v + t • z) 0 by
        fun_prop).eventually (base_result_concludes_main_package.mem_nhds (by simpa using boolean_component_weight)))
      have m : ∀ t ∈ ball (0 : ℂ) 1, v + t • (ε : ℂ) • z ∈ c.Ω := fun t ht => by
        rw [smul_smul]
        refine hε _ (mem_ball_zero_iff.2 ?_)
        rw [norm_mul, Complex.norm_of_nonneg ε0.le]
        exact mul_lt_of_lt_one_left ε0 (mem_ball_zero_iff.1 ht)
      replace hz : ∀ k, fderiv ℂ (fun y => matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (c.pt y) k) v ((ε : ℂ) • z) = 0 := fun k => by
        rw [map_smul]; exact smul_eq_zero_of_right _ (hz k)
      refine (smul_eq_zero.1 (?_ : (ε : ℂ) • z = 0)).resolve_left (ofReal_ne_zero.2 ε0.ne')
      generalize (ε : ℂ) • z = w at m hz
      by_contra w_is_grade_zero
      have d : ∀ s, HasDerivAt (fun t : ℂ => v + t • w) w s := fun s => by
        simpa using ((hasDerivAt_id s).smul_const w).const_add v
      have d_a_param : ∀ i s, HasDerivAt (fun t : ℂ => (c.B *ᵥ (v + t • w)) i) ((c.B *ᵥ w) i) s := fun i s => by
        simpa [mulVec_add, mulVec_smul] using ((hasDerivAt_id s).mul_const ((c.B *ᵥ w) i)).const_add ((c.B *ᵥ v) i)
      refine w_is_grade_zero (inj (funext fun i => ((d_a_param i 0).congr_of_eventuallyEq (mem_of_superset (ball_mem_nhds 0 one_pos)
        fun t ht => congrFun (c.co (m t ht)) i)).deriv.symm.trans ((hB.derivative_injectivity (fun t => c.pt (v + t • w)) ⟨fun i t ht =>
          (d_a_param i t).differentiableAt.differentiableWithinAt.congr (fun s hs => congrFun (c.co (m s hs)) i)
            (congrFun (c.co (m t ht)) i), fun t ht => (c.bij.1 _ (m t ht)).1, 1 / 2, by norm_num, fun e => w_is_grade_zero ?_⟩
          (fderiv ℂ (fun y => θ (c.pt y) c₀) v w / θ (c.pt v) c₀) (fun k => ?_) i).trans (by simp))))
      · have := congrArg c.cd e
        rw [(c.bij.1 _ (m _ (by norm_num))).2, (c.bij.1 _ (m _ (by norm_num))).2] at this
        simpa using this
      · have h3 : (fun y => θ (c.pt y) k) =ᶠ[𝓝 v] (fun y => matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (c.pt y) k) * fun y => θ (c.pt y) c₀ :=
          ((hA c₀ v boolean_component_weight).continuousAt.eventually_ne h0).mono fun y hy => (div_mul_cancel₀ _ hy).symm
        refine ((hA k v boolean_component_weight).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (d 0) (by simp)).deriv.trans ?_
        rw [h3.fderiv_eq, fderiv_mul (hR k) (hA c₀ v boolean_component_weight).differentiableAt]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hz, zero_smul, add_zero]
        unfold matrix_quadratic_form_bounds.F.proportional_entries_from
        ring
  refine ⟨f, ?_⟩
  rw [fderiv_pi fun p => hR (f p)]
  exact (injective_iff_map_eq_zero _).2 fun z hz => hf z fun p => congrFun hz p

theorem bottom_le_lie_ideal (hc : Lie.main_structural_properties) : local_embedding_from_algebra := by
  intro analytic_composition_basic_property G_property_6 product_height D c M a ρ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation h₁ h₂ pair_relation_preserves_integrality κ _ θ 𝒯 hM hB T hT 𝒰 subspace_family_trivial c₀ hc₀
  classical
  obtain ⟨-, -, -, -, jet_implies⟩ := product_height D c
  obtain ⟨base_result_concludes_main_package, h_s_c_ne_zero, -⟩ := c.op
  have hA : ∀ k, AnalyticOnNhd ℂ (fun v => θ (c.pt v) k) c.Ω := fun k => (jet_implies _).1 (hB.jet_implies k).1
  have p_adic_lift_bound := fun v => p_adic_lift_bound (v := v) (c₀ := c₀) hB hA
  have hπ : AnalyticOnNhd ℂ (fun v => ∏ k ∈ 𝒰, θ (c.pt v) k) c.Ω := fun v boolean_component_weight =>
    Finset.analyticAt_fun_prod _ fun k _ => hA k v boolean_component_weight
  have eΩ : c.Ω ∩ c.pt ⁻¹' nonvanishing_product_set D.X θ 𝒰 = {v ∈ c.Ω | ∏ k ∈ 𝒰, θ (c.pt v) k ≠ 0} :=
    Set.ext fun v => and_congr_right fun boolean_component_weight => and_iff_right (c.bij.1 v boolean_component_weight).1
  have kernel_nonzero : ∀ v ∈ c.Ω ∩ c.pt ⁻¹' nonvanishing_product_set D.X θ 𝒰, θ (c.pt v) c₀ ≠ 0 := fun v boolean_component_weight => Finset.prod_ne_zero_iff.1 boolean_component_weight.2.2 _ hc₀
  have pr : ∀ γ, ∀ v ∈ c.Ω, valid_params_probabilistic_independence_bounds (θ (c.pt v)) (θ (c.pt (a γ v))) := fun γ v boolean_component_weight =>
    (hB.sep _ (c.bij.1 v boolean_component_weight).1 _ (c.bij.1 _ ((h₁ v boolean_component_weight).2 γ).1).1).2 ⟨γ.1, γ.2, pair_relation_preserves_integrality.scaled_y0 γ boolean_component_weight⟩
  refine ⟨⟨⊤, c.Ω ∩ c.pt ⁻¹' nonvanishing_product_set D.X θ 𝒰, fun v => dx_ratio_eq_co_ratio θ c₀ 𝒰 (c.pt v), eΩ ▸ isOpen_iff_mem_nhds.2 fun v boolean_component_weight =>
      Filter.Eventually.and (base_result_concludes_main_package.mem_nhds boolean_component_weight.1) ((hπ v boolean_component_weight.1).continuousAt.eventually_ne boolean_component_weight.2), fun _ _ _ boolean_component_weight => boolean_component_weight.1,
    fun γ _ v boolean_component_weight => ?_, fun v boolean_component_weight => analyticAt_pi_iff.2 ?_,
    fun v boolean_component_weight => (p_adic_lift_bound v boolean_component_weight.1 (kernel_nonzero v boolean_component_weight)).elim fun f hf => ⟨fun p => some (f p), hf⟩, fun K hK => ?_⟩, rfl, rfl, rfl,
    fun v boolean_component_weight v' hv' h => ?_, eΩ ▸ analytic_composition_basic_property _ _ _ base_result_concludes_main_package h_s_c_ne_zero hπ, fun h0 => ?_, fun v boolean_component_weight => p_adic_lift_bound v boolean_component_weight.1 (kernel_nonzero v boolean_component_weight)⟩
  · rw [extend_action_on_domain γ boolean_component_weight.1]
    obtain ⟨h3, h4⟩ := algebraic_independence_product_invariance c₀ 𝒰 (pr γ v boolean_component_weight.1)
    exact ⟨⟨((h₁ v boolean_component_weight.1).2 γ).1, (c.bij.1 _ ((h₁ v boolean_component_weight.1).2 γ).1).1, h3 boolean_component_weight.2.2⟩, h4⟩
  · rintro (_ | k)
    exacts [((hA c₀ v boolean_component_weight.1).pow _).div (hπ v boolean_component_weight.1) boolean_component_weight.2.2, (hA k v boolean_component_weight.1).div (hA c₀ v boolean_component_weight.1) (kernel_nonzero v boolean_component_weight)]
  · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨𝒞, fin, block_to_move_alt, low⟩ := hB.low
    choose! b hb using fun a ha => (low a ha).elim fun Θ x => uniform_norm_bound_on_set c hM hT subspace_family_trivial ((2 + R) ^ (𝒰.card + 1)) x.1 x.2
    obtain ⟨b₀, bound_iterated⟩ := (fin.image b).bddAbove
    have sub : c.cd '' (closedBall 0 b₀ ∩ D.X) ⊆ c.Ω := by rintro _ ⟨y, hy, rfl⟩; exact (c.bij.2 y hy.2).1
    refine ⟨_, fun v boolean_component_weight => ⟨sub boolean_component_weight.1, (c.bij.1 v (sub boolean_component_weight.1)).1, Finset.prod_ne_zero_iff.2 fun k hk =>
      nonzero_component_from_norm_bound (boolean_component_weight.2 k hk) (hB.model.ne _ (c.bij.1 v (sub boolean_component_weight.1)).1)⟩, compactness_of_norm_comparison_set (f := fun v => θ (c.pt v))
      (((isCompact_closedBall 0 b₀).inter_right (hc _ _ _ D.mem).2.2.2.1).image_of_continuousOn
        (c.analytic.2.mono Set.inter_subset_right)) (continuousOn_pi.2 fun k => (hA k).continuousOn.mono sub) 𝒰
      ((2 + R) ^ (𝒰.card + 1)), fun v boolean_component_weight hx => ?_⟩
    obtain ⟨γ, hγ, q, hq, m⟩ := block_to_move_alt _ boolean_component_weight.2.1
    have le : ∀ k ∈ 𝒰, ‖θ (c.pt (a ⟨γ, hγ⟩ v))‖ ≤ (2 + R) ^ (𝒰.card + 1) * ‖θ (c.pt (a ⟨γ, hγ⟩ v)) k‖ := fun k hk =>
      (norm_bound_invariance_under_proportionality (pr _ v boolean_component_weight.1)).2 (((height_bound_for_finite_family hc₀ boolean_component_weight.2).2 k hk).trans (by gcongr; exact hR _ hx))
    refine ⟨⟨γ, hγ⟩, trivial, ?_⟩
    rw [extend_action_on_domain _ boolean_component_weight.1]
    exact ⟨⟨_, ⟨mem_closedBall_zero_iff.2 ((hb q hq _ m (pair_relation_preserves_integrality.scaled_y0 ⟨γ, hγ⟩ boolean_component_weight.1 ▸ le)).trans (bound_iterated ⟨q, hq, rfl⟩)),
      polynomial_data_structure.group_action_preserves_subset (polynomial_data_structure.membership_implies_condition hγ) boolean_component_weight.2.1⟩, (pair_relation_preserves_integrality.1 ⟨γ, hγ⟩ v).1.symm⟩, le⟩
  · obtain ⟨γ, hγ, h1⟩ := (hB.sep _ boolean_component_weight.2.1 _ hv'.2.1).1 ⟨θ (c.pt v') c₀ / θ (c.pt v) c₀,
      div_ne_zero (kernel_nonzero _ hv') (kernel_nonzero _ boolean_component_weight), funext fun k => by
        have h3 : θ (c.pt v) k / _ = θ (c.pt v') k / _ := congrFun h (some k)
        rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, h3, div_mul_cancel₀ _ (kernel_nonzero _ hv')]⟩
    refine ⟨⟨γ, hγ⟩, trivial, ?_⟩
    rw [extend_action_on_domain _ boolean_component_weight.1]
    exact ((pair_relation_preserves_integrality.1 ⟨γ, hγ⟩ v).1.trans ((congrArg c.cd h1).symm.trans (c.bij.1 v' hv'.1).2)).symm
  · obtain ⟨v0, cons_le_sum_pairs : v0 ∈ c.Ω ∩ c.pt ⁻¹' nonvanishing_product_set D.X θ 𝒰⟩ := h0
    obtain ⟨P, hP, one_point_weighted_sum_probabilistic_independence_bounds, hiff⟩ := (G_property_6 _ _ D.X θ 𝒰 _ hc₀).2 (fun x hx0 => hB.model.image x
      (Function.ne_iff.2 ⟨c₀, Finset.prod_ne_zero_iff.1 hx0 _ hc₀⟩) ⟨T, hT, Finset.prod_ne_zero_iff.2 fun k hk =>
        Finset.prod_ne_zero_iff.1 hx0 _ (subspace_family_trivial hk)⟩) D.X ⟨⟨∅, Set.empty_subset _, by simp⟩, ⟨_, cons_le_sum_pairs.2.1⟩, by
        rintro _ _ ⟨𝒴, h_covariance, rfl⟩ ⟨𝒵, h_closed_interior, rfl⟩ hU
        refine or_iff_not_imp_left.2 fun hn y' hy' => ⟨hy', fun Φ' diagonalize_cover_result => ?_⟩
        obtain ⟨y, hy, hn⟩ := Set.not_subset.1 hn
        obtain ⟨Φ, hΦ, h0⟩ : ∃ Φ ∈ 𝒴, Φ y ≠ 0 := by
          by_contra h
          exact hn ⟨hy, fun Φ hΦ => by_contra fun h1 => h ⟨Φ, hΦ, h1⟩⟩
        have han : ∀ Ψ ∈ matrix_quadratic_form_bounds.F.theta_specialization θ, AnalyticOnNhd ℂ (fun v => Ψ (c.pt v)) c.Ω := by
          rintro _ ⟨k, Q, -, -, rfl⟩ v boolean_component_weight
          exact AnalyticAt.aeval_mvPolynomial (fun k => hA k v boolean_component_weight) Q
        have := (han Φ' (h_closed_interior diagonalize_cover_result)).eqOn_zero_of_preconnected_of_eventuallyEq_zero h_s_c_ne_zero.isPreconnected (c.bij.2 y hy).1 (by
          filter_upwards [base_result_concludes_main_package.mem_nhds (c.bij.2 y hy).1, (han Φ (h_covariance hΦ) _ (c.bij.2 y hy).1).continuousAt.eventually_ne
            (by rwa [(c.bij.2 y hy).2.1])] with v h1 h2
          exact ((hU (c.bij.1 v h1).1).resolve_left fun h3 => h2 (h3.2 Φ hΦ)).2 Φ' diagonalize_cover_result) (c.bij.2 y' hy').1
        rw [← (c.bij.2 y' hy').2.1]
        exact this⟩ ⟨_, cons_le_sum_pairs.2.1, cons_le_sum_pairs.2⟩
    refine ⟨P, hP, Set.Subset.antisymm (fun z hz => ?_) ?_⟩
    · obtain ⟨y, hy, rfl⟩ := one_point_weighted_sum_probabilistic_independence_bounds hz
      exact ⟨c.cd y, ⟨(c.bij.2 y hy.1).1, by rwa [Set.mem_preimage, (c.bij.2 y hy.1).2.1]⟩,
        congrArg (dx_ratio_eq_co_ratio θ c₀ 𝒰) (c.bij.2 y hy.1).2.1⟩
    · rintro _ ⟨v, boolean_component_weight, rfl⟩
      exact (hiff _ boolean_component_weight.2).2 boolean_component_weight.2.1
end almost_complex_lattice_automorphic.group_action_analytic_solution
