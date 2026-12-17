import Proofs.analytic_derivations_independence
import Proofs.local_lie_structure
import Proofs.homogeneous_ideal_dimension
import Proofs.bounded_lattice_approximation_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_solution
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra.good_uniformization_hypotheses MvPolynomial
open theta_series_lie_algebra.good_uniformization_hypotheses.P (polynomial_divisibility_vanishing)

theorem zero_locus_membership_via_ideal {κ : Type} {n : ℕ} {P : Ideal (MvPolynomial κ ℂ)} {j : Fin n → κ} {q : MvPolynomial κ ℂ}
    (h : ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧
      aeval (Fin.cons q fun a => X (j a) : Fin (n + 1) → MvPolynomial κ ℂ) R ∈ P) :
    algebraic_dependence_symmetric_matrix_foundation (zeroLocus ℂ P) (fun z => z ∘ j) fun z => eval z q := by
  obtain ⟨R, pair_relation_def, h⟩ := h
  refine ⟨finSuccEquiv ℂ n R, (map_ne_zero_iff _ (AlgEquiv.injective _)).2 pair_relation_def, fun z hz => ?_⟩
  have integer_matrix_one := mem_zeroLocus_iff.1 hz _ h
  rw [eval_mod_p, ← eval_eq_eval_mv_eval', ← integer_matrix_one, comp_aeval_apply, aeval_eq_eval]
  congr 2
  funext a
  refine Fin.cases ?_ (fun a => ?_) a <;> simp
theorem analytic_section_existence_group_action_analytic_solution (common_multiple_exists : common_multiple_existence_symmetric_matrix_foundation_3) (f1 : solve_linear_system) (l_fixes_vector_c : uniform_scaling_bound) {G : main_structure_unitary_approximation_setup} {m d : Type} [Fintype m] [Fintype d] (U : proper_analytic_action_data G m)
    {P : Ideal (MvPolynomial m ℂ)} (one_point_weighted_sum_probabilistic_independence_bounds : zeroLocus ℂ P ⊆ U.x '' U.Ω) (i : d → m) (t1 : algebraically_independent_symmetric_matrix_foundation (zeroLocus ℂ P) fun z => z ∘ i)
    (t2 : ∀ j, algebraic_dependence_symmetric_matrix_foundation (zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) : ∃ (w_is_grade_zero : d → ℂ) (σ : (d → ℂ) → upper_triangle_function G),
    ∀ᶠ w in 𝓝 w_is_grade_zero, AnalyticAt ℂ σ w ∧ σ w ∈ U.Ω ∧ U.x (σ w) ∈ zeroLocus ℂ P ∧ U.x (σ w) ∘ i = w := by
  choose R pair_relation_def hR using t2
  obtain ⟨Q, hQ⟩ := common_multiple_exists _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [pair_relation_def j, j.elim])
  have q_bracket_bound : ∀ z ∈ zeroLocus ℂ P, ∀ j, eval_mod_p (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j =>
    let ⟨_, _, k⟩ := hQ (.inl j)
    polynomial_divisibility_vanishing k (hR j z hz)
  obtain ⟨w_is_grade_zero, σ, bound_iterated, k_leq_R_bound⟩ := l_fixes_vector_c G m _ U Q _ i (by
    simp only [zeroLocus, Set.setOf_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_eq (MvPolynomial.continuous_eval p) continuous_const) one_point_weighted_sum_probabilistic_independence_bounds q_bracket_bound fun w hw => by
    obtain ⟨z, integer_matrix_one, total_scale⟩ := f1 m _ _ i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩ t1 q_bracket_bound w hw
    exact ⟨z, zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus P) integer_matrix_one, total_scale⟩
  exact ⟨w_is_grade_zero, Prod.fst ∘ σ, ((analyticAt_fst.comp bound_iterated).eventually_analyticAt.and k_leq_R_bound).mono fun w h => ⟨h.1, h.2.1.2.1, h.2.2⟩⟩
theorem local_parametrization_and_nonvanishing (matrix_right_inverse : matrix_quadratic_form_bounds.F.adjoin_range_T) (matrix_left_inverse : matrix_quadratic_form_bounds.F.subharmonic_constancy) (proj_second_component : matrix_quadratic_form_bounds.F.domain_regular_axiom) (f2 : zmod_two) {A κ : Type} [Fintype κ] {Y W W' : Set A}
    {θ : A → κ → ℂ} {𝒯} (monomial_to_poly : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting Y θ 𝒯) (hW : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 Y (matrix_quadratic_form_bounds.F.theta_specialization θ) W) (hW' : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation Y (matrix_quadratic_form_bounds.F.theta_specialization θ) W')
    {one_le_y_x : A} {c₀ : κ} {𝒰 : Finset κ} (s2 : c₀ ∈ 𝒰) (hy : one_le_y_x ∈ W ∩ nonvanishing_product_set Y θ 𝒰) (ny : one_le_y_x ∉ W') :
    ∃ j : Fin (matrix_quadratic_form_bounds.F.dim Y (matrix_quadratic_form_bounds.F.theta_specialization θ) W) → κ, algebraically_independent_symmetric_matrix_foundation (W ∩ nonvanishing_product_set Y θ 𝒰) (fun x => matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ x ∘ j) ∧
      (∀ o, algebraic_dependence_symmetric_matrix_foundation (W ∩ nonvanishing_product_set Y θ 𝒰) (fun x => matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ x ∘ j) fun x => dx_ratio_eq_co_ratio θ c₀ 𝒰 x o) ∧
      ∃ R, R ≠ 0 ∧ ∀ x ∈ W ∩ nonvanishing_product_set Y θ 𝒰, x ∈ W' → eval (matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ x ∘ j) R = 0 := by
  have nz : ∀ x ∈ nonvanishing_product_set Y θ 𝒰, θ x c₀ ≠ 0 := fun x h => Finset.prod_ne_zero_iff.1 h.2 _ s2
  obtain ⟨k, G, hG, g1, g2⟩ : ∃ (k : ℕ) (G : MvPolynomial κ ℂ), G.IsHomogeneous k ∧ (∀ x ∈ W', eval (θ x) G = 0) ∧
      eval (θ one_le_y_x) G ≠ 0 := by
    obtain ⟨T, hT, rfl⟩ := hW'
    by_contra z
    refine ny ⟨hy.2.1, fun f hf => by_contra fun h => ?_⟩
    obtain ⟨k, P, hP, -, rfl⟩ := hT hf
    exact z ⟨k, P, hP, fun u hu => hu.2 _ hf, h⟩
  have hr : ∀ x, eval (matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ x) G = (θ x c₀)⁻¹ ^ k * eval (θ x) G := fun x =>
    (congrArg (eval · G) (funext fun i => div_eq_inv_mul _ _)).trans (bounded_lattice_approximation.P_holds_for_algebra_map hG _ _)
  have smul_zero_is_zero : ∀ x, eval (matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ x) (∏ k ∈ 𝒰, X k) = (∏ k ∈ 𝒰, θ x k) / θ x c₀ ^ 𝒰.card := fun x => by
    simp [matrix_quadratic_form_bounds.F.proportional_entries_from, Finset.prod_div_distrib]
  have sum_of_coefficients : ∀ x ∈ nonvanishing_product_set Y θ 𝒰, eval (matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ x) (∏ k ∈ 𝒰, X k) ≠ 0 := fun x h =>
    smul_zero_is_zero x ▸ div_ne_zero h.2 (pow_ne_zero _ (nz x h))
  have pr := (((matrix_left_inverse _ κ _ θ 𝒯 monomial_to_poly).2 c₀).1 W hW ⟨one_le_y_x, hy.1, nz _ hy.2⟩).1
  have rk := (matrix_right_inverse κ _ pr).1
  rw [← (proj_second_component _ κ _ θ 𝒯 monomial_to_poly).2 W c₀ hW ⟨one_le_y_x, hy.1, nz _ hy.2⟩] at rk
  generalize matrix_quadratic_form_bounds.F.dim Y (matrix_quadratic_form_bounds.F.theta_specialization θ) W = d at rk ⊢
  obtain ⟨j, hj⟩ := (rk d).1 le_rfl
  have lifting_with_ring_hom : ∀ x ∈ W ∩ nonvanishing_product_set Y θ 𝒰, matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ x ∈ zeroLocus ℂ (matrix_quadratic_form_bounds.F.affine_substitution θ c₀ W) := fun x a =>
    mem_zeroLocus_iff.2 fun p hp => mem_vanishingIdeal_iff.1 hp _ ⟨x, ⟨a.1, nz x a.2⟩, rfl⟩
  have t0 : algebraically_independent_symmetric_matrix_foundation (W ∩ nonvanishing_product_set Y θ 𝒰) fun x => matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ x ∘ j := fun R h =>
    hj R ((pr.mem_or_mem (x := ∏ k ∈ 𝒰, X k) (mem_vanishingIdeal_iff.2 (by
      rintro _ ⟨x, a, rfl⟩
      obtain ⟨_, -, rfl⟩ := hW.1
      rw [aeval_eq_eval, map_mul, smul_zero_is_zero, eval_rename]
      by_cases z : ∏ k ∈ 𝒰, θ x k = 0
      · rw [z, zero_div, zero_mul]
      · exact mul_eq_zero_of_right _ (h x ⟨a.1, a.1.1, z⟩)))).resolve_left fun e => sum_of_coefficients _ hy.2 (lifting_with_ring_hom _ hy _ e))
  have t2 : ∀ k, algebraic_dependence_symmetric_matrix_foundation (zeroLocus ℂ (matrix_quadratic_form_bounds.F.affine_substitution θ c₀ W)) (fun z => z ∘ j) fun z => z k := fun k => by
    obtain ⟨R, r⟩ := not_forall.1 fun h => d.not_succ_le_self ((rk _).2 ⟨Fin.cons k j, h⟩)
    have e : aeval (Fin.cons (X k) fun a => X (j a) : Fin (d + 1) → MvPolynomial κ ℂ) = rename (R := ℂ) (Fin.cons k j) :=
      algHom_ext fun a => by refine Fin.cases ?_ (fun a => ?_) a <;> simp
    simpa only [eval_X] using zero_locus_membership_via_ideal (q := X k) ⟨R, (not_imp.1 r).2, e ▸ (not_imp.1 r).1⟩
  obtain ⟨u1, double_submodule_via_product⟩ := f2 κ d _ j pr (fun R h => t0 R fun x a => h _ (lifting_with_ring_hom x a)) t2
  refine ⟨j, t0, ?_, (u1 G fun e => mul_ne_zero (pow_ne_zero _ (inv_ne_zero (nz _ hy.2))) g2 ((hr _).symm.trans
    (lifting_with_ring_hom _ hy _ e))).imp fun R h => ⟨h.1, fun x a b => h.2 _ (lifting_with_ring_hom x a) (by rw [hr, g1 x b, mul_zero])⟩⟩
  rintro (_ | k)
  · obtain ⟨p, p0, hp⟩ := zero_locus_membership_via_ideal (j := j) (q := ∏ k ∈ 𝒰, X k) (double_submodule_via_product _)
    refine ⟨p.reverse, by simpa using p0, fun x a => ?_⟩
    let _ := invertibleOfNonzero (sum_of_coefficients x a.2)
    have := (Polynomial.eval₂_reverse_eq_zero_iff _ _ p).2 ((Polynomial.eval₂_eq_eval_map _).trans (hp _ (lifting_with_ring_hom x a)))
    beta_reduce at this
    rwa [invOf_eq_inv, smul_zero_is_zero, inv_div, Polynomial.eval₂_eq_eval_map] at this
  · exact (t2 k).imp fun _ h => ⟨h.1, fun x a => h.2 _ (lifting_with_ring_hom x a)⟩
theorem nonvanishing_polynomial_near_closed_sets {ι d E : Type} [Countable ι] [Nonempty ι] [Fintype d] [TopologicalSpace E] {w_is_grade_zero : d → ℂ} {p : (d → ℂ) → Prop}
    (h : ∀ᶠ w in 𝓝 w_is_grade_zero, p w) {f : (d → ℂ) → E} {S : ι → Set E} (c : ∀ i, IsClosed (S i))
    (a : ∀ w, p w → ContinuousAt f w ∧ ∃ i, f w ∈ S i) {R : MvPolynomial d ℂ} (pair_relation_def : R ≠ 0) :
    ∃ w i, eval w R ≠ 0 ∧ ∀ᶠ v in 𝓝 w, p v ∧ f v ∈ S i := by
  obtain ⟨r, height_zero_real, b⟩ := nhds_basis_closedBall.eventually_iff.1 h
  obtain ⟨w, ⟨w_of_EE_identity, w_of_WEx_identity⟩, W_cubed_zero⟩ := (dense_iUnion_interior_of_closed (f := fun i => closedBall w_is_grade_zero r ∩ f ⁻¹' S i ∪ (ball w_is_grade_zero r)ᶜ)
    (fun i => (ContinuousOn.preimage_isClosed_of_isClosed (fun w m => (a w (b m)).1.continuousWithinAt) isClosed_closedBall
      (c i)).union isOpen_ball.isClosed_compl) (Set.eq_univ_of_forall fun w => Set.mem_iUnion.2 (by
        by_cases m : w ∈ ball w_is_grade_zero r
        · exact (a w (b (ball_subset_closedBall m))).2.imp fun i k => .inl ⟨ball_subset_closedBall m, k⟩
        · exact ⟨Classical.arbitrary ι, .inr m⟩))).inter_open_nonempty (ball w_is_grade_zero r ∩ {w | eval w R ≠ 0})
    (isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval R) continuous_const)) (by_contra fun e => pair_relation_def
      (MvPolynomial.funext fun w => (congrFun ((AnalyticOnNhd.eval_mvPolynomial R).eq_of_eventuallyEq analyticOnNhd_const
        (mem_of_superset (ball_mem_nhds w_is_grade_zero height_zero_real) fun v m => by_contra fun z => e ⟨v, m, z⟩)) w).trans (map_zero _).symm))
  obtain ⟨i, k⟩ := Set.mem_iUnion.1 W_cubed_zero
  exact ⟨w, i, w_of_WEx_identity, mem_of_superset (inter_mem (isOpen_ball.mem_nhds w_of_EE_identity) (mem_interior_iff_mem_nhds.1 k)) fun v m =>
    ⟨b (ball_subset_closedBall m.1), (m.2.resolve_right fun z => z m.1).2⟩⟩

theorem main_result (matrix_right_inverse : matrix_quadratic_form_bounds.F.adjoin_range_T) (matrix_left_inverse : matrix_quadratic_form_bounds.F.subharmonic_constancy) (proj_second_component : matrix_quadratic_form_bounds.F.domain_regular_axiom) (common_multiple_exists : common_multiple_existence_symmetric_matrix_foundation_3) (f1 : solve_linear_system) (f2 : zmod_two) (l_fixes_vector_c : uniform_scaling_bound) (G_property_6 : prime_ideal_zero_locus_existence) (chart_data_nonempty : domain_topology_conditions)
    (ub : derivation_approximation_framework) : G.def_covering_existence := by
  intro D M κ _ θ 𝒯 hM h3 hB c' W W' c₀ V y hW hW' subgroup_finiteness_property_base h0 _ block_to_move_alt
  obtain ⟨c, hc⟩ := chart_data_nonempty D
  obtain ⟨a, ρ, auxiliary_element_data, bounded_degree_condition_witness_weighted_valuation, pair_relation_preserves_integrality, h₁, h₂⟩ := hc M
  obtain ⟨one_le_y_x, hy1, ny⟩ := Set.not_subset.1 subgroup_finiteness_property_base
  have x1 : one_le_y_x ∈ D.X := by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact hy1.1
  obtain ⟨T, hT, 𝒰, s1, s2, cancellation_mod_three⟩ := support_function_set hB.model x1 (h0 one_le_y_x x1 ny)
  obtain ⟨U, -, sym_implies, hx, -⟩ := ub D c M a ρ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation h₁ h₂ pair_relation_preserves_integrality κ θ 𝒯 hM hB T hT 𝒰 s1 c₀ s2
  obtain ⟨P, -, one_point_weighted_sum_probabilistic_independence_bounds, hiff⟩ := (G_property_6 _ _ D.X θ 𝒰 _ s2).2 (fun x hx0 => hB.model.image x
    (Function.ne_iff.2 ⟨c₀, Finset.prod_ne_zero_iff.1 hx0 _ s2⟩) ⟨T, hT, Finset.prod_ne_zero_iff.2 fun k hk =>
      Finset.prod_ne_zero_iff.1 hx0 _ (s1 hk)⟩) W hW ⟨one_le_y_x, hy1, cancellation_mod_three⟩
  obtain ⟨j, t1, t2, R, pair_relation_def, hR⟩ := local_parametrization_and_nonvanishing matrix_right_inverse matrix_left_inverse proj_second_component f2 hB.model hW hW' s2 ⟨hy1, cancellation_mod_three⟩ ny
  generalize matrix_quadratic_form_bounds.F.dim D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) W = d at j t1 t2 R pair_relation_def hR ⊢
  have hxp : ∀ v, U.x v = dx_ratio_eq_co_ratio θ c₀ 𝒰 (c.pt v) := fun v => by rw [hx]
  obtain ⟨w_is_grade_zero, σ, b⟩ : ∃ (w_is_grade_zero : Fin d → ℂ) (σ : (Fin d → ℂ) → Fin c.N → ℂ), ∀ᶠ w in 𝓝 w_is_grade_zero, AnalyticAt ℂ σ w ∧ σ w ∈ c.Ω ∧
      c.pt (σ w) ∈ W ∩ nonvanishing_product_set D.X θ 𝒰 ∧ matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (c.pt (σ w)) ∘ j = w := by
    obtain ⟨w_is_grade_zero, σ, b⟩ := analytic_section_existence_group_action_analytic_solution common_multiple_exists f1 l_fixes_vector_c U (P := P) (fun z hz => by
      obtain ⟨x, h, rfl⟩ := one_point_weighted_sum_probabilistic_independence_bounds hz
      exact ⟨c.cd x, sym_implies ▸ ⟨(c.bij.2 x h.1).1, by rwa [Set.mem_preimage, (c.bij.2 x h.1).2.1]⟩,
        by rw [hxp, (c.bij.2 x h.1).2.1]⟩) (some ∘ j) (fun R h => t1 R fun x a => h (dx_ratio_eq_co_ratio θ c₀ 𝒰 x) ((hiff x a.2).2 a.1)) fun o =>
      (t2 o).imp fun _ h => ⟨h.1, fun z hz => by
        obtain ⟨x, k, rfl⟩ := one_point_weighted_sum_probabilistic_independence_bounds hz
        exact h.2 x ⟨(hiff x k).1 hz, k⟩⟩
    refine ⟨w_is_grade_zero, σ, b.mono fun w h => ?_⟩
    have k := sym_implies.subset h.2.1
    rw [hxp] at h
    exact ⟨h.1, k.1, ⟨(hiff _ k.2).1 h.2.2.1, k.2⟩, h.2.2.2⟩
  have : Countable (sq_matrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (gl_int D.n) := Units.val_injective.countable
  obtain ⟨w, γ, w_of_EE_identity, w_of_WEx_identity⟩ := nonvanishing_polynomial_near_closed_sets b (f := fun w => c.pt (σ w)) (S := fun γ : D.tag_of M => {x | multiplicative_action_instance γ.1⁻¹ x - y ∈ real_span_lie V})
    (fun γ => (real_span_lie V).closed_of_finiteDimensional.preimage ((continuous_const.matrix_mulVec continuous_id).sub
      continuous_const)) (fun w h => ⟨(c.analytic.1 _ h.2.1).continuousAt.comp h.1.continuousAt, by
        obtain ⟨γ, k, x, m, e⟩ := block_to_move_alt h.2.2.1.1
        exact ⟨⟨γ, k⟩, by rw [Set.mem_setOf_eq, e, ← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel, bounded_lattice_approximation.gl_rep_one]; exact m.2⟩⟩) pair_relation_def
  have W_cubed_zero := w_of_WEx_identity.self_of_nhds.1
  have ev := (show Tendsto (w + ·) (𝓝 0) (𝓝 w) from (continuous_const.add continuous_id).tendsto' _ _ (add_zero w)).eventually w_of_WEx_identity
  obtain ⟨A, hA⟩ := c'.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c'.op.2.2.2.1)
  have commutator_maps_B_to_L := fun v h => c'.bij.2 _ (c.bij.1 v h).1
  refine ⟨γ, γ.2, j, fun τ => c'.cd (c.pt (σ (w + τ))), (((A ∘ₗ c.B.mulVecLin).toContinuousLinearMap.analyticAt _).comp
    (AnalyticAt.comp_of_eq (f := (w + ·)) W_cubed_zero.1 (analyticAt_const.add analyticAt_id) (add_zero w))).congr
    (ev.mono fun τ h => ?_), ?_⟩
  · exact (congrArg A ((commutator_maps_B_to_L _ h.1.2.1).2.2.trans (c.co h.1.2.1)).symm).trans (LinearMap.congr_fun hA _)
  simp only [add_zero, (commutator_maps_B_to_L _ W_cubed_zero.2.1).2.1]
  refine ⟨(commutator_maps_B_to_L _ W_cubed_zero.2.1).1, fun k => w_of_EE_identity (W_cubed_zero.2.2.2 ▸ hR _ W_cubed_zero.2.2.1 k), ev.mono fun τ h => ?_⟩
  rw [(commutator_maps_B_to_L _ h.1.2.1).2.1]
  exact ⟨⟨h.1.2.2.1.1, _, ⟨bounded_lattice_approximation.action_preserves_parabolic (polynomial_data_structure.membership_implies_condition (inv_mem γ.2)) h.1.2.2.1.2.1, h.2⟩, by
    rw [← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, mul_inv_cancel, bounded_lattice_approximation.gl_rep_one]⟩, fun i => (congrFun h.1.2.2.2 i).trans
      (congrArg (· + τ i) (congrFun W_cubed_zero.2.2.2 i).symm)⟩

end almost_complex_lattice_automorphic.group_action_analytic_solution
