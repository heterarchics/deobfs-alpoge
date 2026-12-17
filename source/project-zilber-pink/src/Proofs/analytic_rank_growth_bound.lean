import Proofs.matrix_commutator_weight_ideals
import Proofs.reindex_finset_card_bound

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.A
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Filter Topology Metric augmented_filter_structure Module
open matrix_quadratic_form_bounds (fin_g_coproduct triplet_structure)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (finset_inr_univ sym restrict_upper matrix_analytic_on matrix_fderiv alternating_bilinear_form_siegel_parabolic_covering good_analytic_map_structure eval_mod_p generic_point_condition_symmetric_matrix_foundation submodule_is_closed_under_commutator matrix_chain_rule fderiv_congr_eventuallyEq fderiv_const_x finset_card_bound_by_rank)
open theta_series_lie_algebra.good_uniformization_hypotheses (good_subalgebra_structure)

theorem matrix_eval_at_one {d n : Type} [Fintype d] [DecidableEq n] {c : (d → ℂ) → Matrix n n ℂ} {a Δ D} (perturbed_matrix : good_analytic_map_structure a Δ D) (analytic : matrix_analytic_on ℂ c D)
    (one : ∀ u ∈ Δ, c (a u) = 1) {sum_problem_instance_parameters} (hu₂ : sum_problem_instance_parameters ∈ Δ) : good_subalgebra_structure c (a sum_problem_instance_parameters) := by
  rintro ψ hψ ⟨D', hD', P, hP0, hP1⟩ existence_of_differentiable_determinant_function
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hψ.eventually_analyticAt.and hD')
  have hypotheses_imply_all_satisfying := (perturbed_matrix.analytic sum_problem_instance_parameters hu₂).continuousAt.tendsto
  have h1 : ∀ᶠ u in 𝓝 sum_problem_instance_parameters, DifferentiableAt ℂ (fun u => ψ (a u)) u ∧ fderiv ℂ (fun u => ψ (a u)) u = 0 := by
    filter_upwards [perturbed_matrix.isOpen.mem_nhds hu₂, hypotheses_imply_all_satisfying.eventually existence_of_differentiable_determinant_function, hypotheses_imply_all_satisfying.eventually hψ.eventually_analyticAt] with u hu hk h_period_pair_eq_2
    have hau := (perturbed_matrix.analytic u hu).differentiableAt
    refine ⟨h_period_pair_eq_2.differentiableAt.comp u hau, ?_⟩
    rw [fderiv_fun_comp u h_period_pair_eq_2.differentiableAt hau]
    ext1
    refine hk (fderiv ℂ a u 1) ?_
    rw [← matrix_chain_rule (fun i j => (analytic i j _ (perturbed_matrix.maps hu)).differentiableAt) hau,
      fderiv_congr_eventuallyEq (Filter.mem_of_superset (perturbed_matrix.isOpen.mem_nhds hu) one), fderiv_const_x]
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h3 : ∀ᶠ u in 𝓝 sum_problem_instance_parameters, ψ (a u) - ψ (a sum_problem_instance_parameters) = 0 := Filter.mem_of_superset (ball_mem_nhds _ hη) fun u hu =>
    sub_eq_zero.2 (isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (convex_ball _ _).isPreconnected
      (fun y hy => (h2 y hy).1.differentiableWithinAt) (fun y hy => (h2 y hy).2) hu (mem_ball_self hη))
  have h4 := (group_action_analytic_solution.height_submodule_existence_proof _).1 (ball (a sum_problem_instance_parameters) ε) (fun w => ψ w - ψ (a sum_problem_instance_parameters)) a sum_problem_instance_parameters isOpen_ball (convex_ball _ _).isPreconnected
    (fun w hw => (hb w hw).1.sub analyticAt_const)
    ⟨P.comp (Polynomial.X + Polynomial.C (MvPolynomial.C (ψ (a sum_problem_instance_parameters)))), Polynomial.comp_X_add_C_ne_zero_iff.2 hP0, fun w hw => by
      simpa [eval_mod_p, Polynomial.map_comp, Polynomial.eval_comp] using hP1 w (hb w hw).2⟩
    (perturbed_matrix.ind sum_problem_instance_parameters hu₂) ((hypotheses_imply_all_satisfying.eventually (ball_mem_nhds _ hε)).and h3)
  exact Filter.mem_of_superset (ball_mem_nhds _ hε) fun w hw => sub_eq_zero.1 (h4 w hw)

theorem apply_group_element_at_index {V V₁ V₂ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂]
    [Module ℂ V₂] (p : V →ₗ[ℂ] V₁) (i : V₂ →ₗ[ℂ] V) (h : Function.Injective i) (z : ∀ x, p (i x) = 0) (E : Submodule ℂ V) :
    finrank ℂ (E.map p) + finrank ℂ (E.comap i) ≤ finrank ℂ E := by
  rw [← (p.domRestrict E).finrank_range_add_finrank_ker, LinearMap.range_domRestrict]
  exact Nat.add_le_add_left (LinearMap.finrank_le_finrank_of_injective (f := (i.submoduleComap E).codRestrict _ fun x => z x)
    fun x y e => Subtype.ext (h (congrArg (·.1.1) e))) _
section
variable {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
def double_copy_subalgebra : (Matrix p p ℂ × Matrix q q ℂ) →ₗ[ℂ] Matrix (p ⊕ q) (p ⊕ q) ℂ := ⟨⟨fun b => fromBlocks b.1 0 0 b.2,
  fun _ _ => by simp [fromBlocks_add]⟩, fun _ _ => by simp [fromBlocks_smul]⟩
end

variable {g r L M : ℕ} {B : augmented_filter_structure g} {G : automorphic_data_structure_automorphic_transfer_framework B r L M}
theorem eval_block_diagonal_decomposition (v : group_action_analytic_solution.upper_triangle_function G.to_transfer_data) (b₁ b₂) : group_action_analytic_solution.ev v (fromBlocks b₁ 0 0 b₂) = fromBlocks (fromBlocks 0 (matrix_quadratic_form_bounds.good_uniformization_hypotheses.ev (sym (v ∘ .inl)) b₁) 0 0) 0 0
    ((1 - B.D.filter_add_step B.D.y₀) * B.D.e2 (-(G.c.B *ᵥ v ∘ .inr)) * b₂ * (B.D.e2 (G.c.B *ᵥ v ∘ .inr) * B.D.filter_add_step B.D.y₀)) := by
  change (1 - fromBlocks _ 0 0 _) * G.bounded_degree_condition_witness_weighted_valuation.map _ * _ * G.auxiliary_element_data.map _ * fromBlocks _ 0 0 _ = _
  rw [(G.hT v).1, (G.hT v).2, one_sub_fromBlocks, one_sub_fromBlocks, fromBlocks_mul, fromBlocks_mul, fromBlocks_mul, fromBlocks_mul, mul_assoc _ (B.D.e2 _) (B.D.filter_add_step _), matrix_quadratic_form_bounds.good_uniformization_hypotheses.ev,
    ← fromBlocks_toBlocks b₁]
  simp [fromBlocks_multiply, fromCols_mul_fromBlocks, fromCols_mul_fromRows]

theorem top (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (j : six_condition_conjunction_structure) (en : theta_series_lie_algebra.good_uniformization_hypotheses.uniqueness_claim) (choice_cp_log_q_bound : sublattice_dimension_bound) {M' c₀} (Y : theta_series_lie_algebra.good_uniformization_hypotheses.chart_data_structure g r M' L c₀) {m d1 d2 : Type} [Fintype m]
    [Fintype d1] [Fintype d2] {U : group_action_analytic_solution.proper_analytic_action_data G.to_transfer_data (Fin Y.n ⊕ m)} {v₁} {C : group_action_analytic_solution.analytic_connection_data U v₁} {α ρ} {β : ℂ → d1 ⊕ d2 → ℂ} (hP : group_action_analytic_solution.main_hypothesis_bundle_derivation_property_equivalence C α ρ β)
    (hU : ∀ v ∈ U.Ω, v ∘ .inl ∈ Y.U.Ω ∧ U.x v ∘ .inl = Y.U.x (v ∘ .inl))
    (hG : ∀ v ∈ C.W, ∃ Z, C.G v = fromBlocks (Y.C.tower_fixed_subgroup (v ∘ .inl)) 0 0 Z) : ∃ u ∈ ball 0 ρ, ∃ l, compatible_tau_lie l (G.scaled_y0 (α u)) ∧
      (∀ᶠ t in 𝓝 u, G.scaled_y0 (α t) ∈ shifted_set l (G.scaled_y0 (α u))) ∧ product_height l (G.scaled_y0 (α u)) + 1 ≤ Fintype.card d1 := by
  classical
  obtain ⟨R⟩ := group_action_analytic_solution.blowup_data_implies_nonempty_theorem _ _ _ _ U _ C _ _ β hP
  obtain ⟨X⟩ := group_action_analytic_solution.blowup_refinement_nonempty_theorem _ _ _ _ U _ C _ _ β hP R
  obtain ⟨u, hu, S, Γ, 𝔥, E, -, block_to_move_alt, cn, -, sec, conditional_index_2, lie, co_exp_ad_eq_xi, hE, homogeneous_form_eval_diophantine_approximation_main_2⟩ := group_action_analytic_solution.existence_of_invariant_structure_theorem _ _ _ _ U _ C _ _ β hP X
  obtain ⟨can, det, one, -⟩ := group_action_analytic_solution.jacobian_nondegeneracy_proof _ _ _ _ U _ C _ _ β X
  have w_is_grade_zero := X.perturbed_matrix.maps hu
  choose! Z one_point_weighted_sum_probabilistic_independence_bounds using hG
  have off : ∀ i k, (∀ A A', fromBlocks A 0 0 A' i k = (0 : ℂ)) → ∀ w ∈ X.D, X.gl_int_to_matrix_R w i k = 0 := fun i k e =>
    (group_action_analytic_solution.height_submodule_existence_proof _).1 _ _ β u X.perturbed_matrix.h_domain_open X.perturbed_matrix.conv.isPreconnected (X.triple_near_orthogonality_bound i k) ⟨X.Q.P (.inr (i, k)), fun z => X.Q.ne
      (zero_dvd_iff.1 (by simpa [z] using X.Q.lc (.inr (i, k)))), fun w hw => (X.lt_def_2 w hw).2 (.inr (i, k))⟩ (X.perturbed_matrix.ind u hu)
      (mem_of_superset (X.perturbed_matrix.isOpen.mem_nhds hu) fun t ht => ⟨X.perturbed_matrix.maps ht, by
        rw [(X.val t ht).2.2, one_point_weighted_sum_probabilistic_independence_bounds _ (hP.mem (X.sub ht)), e]⟩)
  have gb : ∀ w ∈ X.D, X.gl_int_to_matrix_R w = fromBlocks (X.gl_int_to_matrix_R w).toBlocks₁₁ 0 0 (X.gl_int_to_matrix_R w).toBlocks₂₂ := fun w hw => by
    ext (i | i) (k | k)
    exacts [rfl, off _ _ (fun _ _ => rfl) w hw, off _ _ (fun _ _ => rfl) w hw, rfl]
  set c₁ := fun w => 1 * (X.gl_int_to_matrix_R w).toBlocks₁₁ * (Y.C.tower_fixed_subgroup (X.s w ∘ .inl))⁻¹
  set c₂ := fun w => (X.gl_int_to_matrix_R w).toBlocks₂₂ * (Z (X.s w))⁻¹
  have tuple_x : ∀ w ∈ X.D, X.c w = fromBlocks (c₁ w) 0 0 (c₂ w) := fun w hw => by
    have m := (X.eventually_finite_set_in_reduction w hw).1
    rw [group_action_analytic_solution.refined_local_solution_data.c, one_point_weighted_sum_probabilistic_independence_bounds _ m, fromBlocks_inv (one_point_weighted_sum_probabilistic_independence_bounds _ m ▸ (det_smul _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (C.ne _ m).1))
      (C.ne _ m).2)), gb w hw, fromBlocks_mul, ← one_mul (toBlocks₁₁ _)]
  have galois_span : ∀ w ∈ X.D, ∀ i, alternating_bilinear_form_siegel_parabolic_covering X.c i w = double_copy_subalgebra (alternating_bilinear_form_siegel_parabolic_covering c₁ i w, alternating_bilinear_form_siegel_parabolic_covering c₂ i w) := fun w hw i => by
    rw [alternating_bilinear_form_siegel_parabolic_covering, fderiv_congr_eventuallyEq (mem_of_superset (X.perturbed_matrix.h_domain_open.mem_nhds hw) tuple_x), fderiv_fromBlocks, tuple_x w hw, fromBlocks_inv (tuple_x w hw ▸ det w hw), fromBlocks_mul]
    rfl
  obtain ⟨𝔨, rfl, matrix_left_inverse⟩ : ∃ 𝔨, 𝔥 = Submodule.map double_copy_subalgebra 𝔨 ∧ Submodule.span ℂ (Set.range fun i => alternating_bilinear_form_siegel_parabolic_covering c₁ i (β u)) = 𝔨.map (.fst ℂ _ _) :=
    ⟨Submodule.span ℂ (Set.range fun i => (alternating_bilinear_form_siegel_parabolic_covering c₁ i (β u), alternating_bilinear_form_siegel_parabolic_covering c₂ i (β u))), by
      simp only [conditional_index_2, galois_span _ w_is_grade_zero, Submodule.map_span, ← Set.range_comp]; exact ⟨rfl, rfl⟩⟩
  have unit_shift_lemma : ∀ b, double_copy_subalgebra b ∈ 𝔨.map double_copy_subalgebra → b.1 ∈ 𝔨.map (.fst ℂ _ _) := fun b ⟨b', h1, h2⟩ => ⟨b', h1, (fromBlocks_inj.1 h2).1⟩
  obtain ⟨S₁, Γ₁, 𝔩, 𝔫, -, mon, h_monotone_property, md₁⟩ := en g r _ _ Y.U _ Y.C ⟨fun i => X.Q.P (Sum.map .inl (Prod.map .inl .inl) i), X.Q.h, X.Q.ne,
    fun _ => X.Q.lc _, fun _ => X.Q.sep _⟩ X.D (β u) (fun w => X.s w ∘ .inl) (fun w => (X.gl_int_to_matrix_R w).toBlocks₁₁) 1 Y.mu Y.full
    ⟨⟨X.perturbed_matrix.h_domain_open, X.perturbed_matrix.conv, w_is_grade_zero⟩, ⟨fun w hw => (analyticAt_precomp _ _).comp (X.integer_nullstellensatz_bound w hw), fun i k => X.triple_near_orthogonality_bound _ _⟩, fun w hw =>
      ⟨⟨(X.lt_def_2 w hw).1, (hU _ (C.sub (X.eventually_finite_set_in_reduction w hw).1)).1, fun i => by
        have := (X.lt_def_2 w hw).2 (Sum.map .inl (Prod.map .inl .inl) i)
        rw [← (group_action_analytic_solution.solution_properties_proof _ _ _ _ U _ C _ _ β hP X w hw).1] at this
        rw [← (hU _ (C.sub (X.eventually_finite_set_in_reduction w hw).1)).2]
        cases i <;> exact this⟩, left_ne_zero_of_mul ((det_fromBlocks_zero₂₁ _ _ _).symm.trans_ne (gb w hw ▸ (X.eventually_finite_set_in_reduction w hw).2.1))⟩, by
      rw [one_mul, (X.val u hu).2.2, one_point_weighted_sum_probabilistic_independence_bounds _ (hP.mem (X.sub hu)), X.fiber_image_set_finite_branch_covering u hu]; rfl⟩
    (matrix_eval_at_one X.perturbed_matrix (fun i k => (can (.inl i) (.inl k)).congr X.perturbed_matrix.h_domain_open fun w hw => congrFun (congrFun (tuple_x w hw) (.inl i)) (.inl k))
      (fun t ht => (fromBlocks_inj.1 ((tuple_x _ (X.perturbed_matrix.maps ht)).symm.trans ((one t ht).trans fromBlocks_one.symm))).1) hu)
    (matrix_left_inverse ▸ by
      rintro _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩
      refine unit_shift_lemma (b * b' - b' * b) ?_
      rw [map_sub, show double_copy_subalgebra (b * b') = double_copy_subalgebra b * double_copy_subalgebra b' from (fromBlocks_mul _ _ _ _).symm,
        show double_copy_subalgebra (b' * b) = double_copy_subalgebra b' * double_copy_subalgebra b from (fromBlocks_mul _ _ _ _).symm]
      exact lie _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩) fun w hw i => matrix_left_inverse.ge (unit_shift_lemma _ (galois_span w hw i ▸ (sec w hw).2 i))
  obtain ⟨V, v1, v2⟩ := connected_set_existence a x j G block_to_move_alt cn lie co_exp_ad_eq_xi fun _ ⟨b, _, e⟩ => ⟨_, _, e.symm⟩
  have s1 : ∀ t ∈ X.Δ, (G.scaled_y0 (α t)).1 ∈ (fun p => sym p.2.1) '' S₁ := fun t ht =>
    ⟨_, h_monotone_property _ (X.perturbed_matrix.maps ht), congrArg (fun v => sym (v ∘ Sum.inl)) (X.fiber_image_set_finite_branch_covering t ht)⟩
  obtain ⟨n1, shift_two, -⟩ := mon.top_divides_y0 _ (s1 u hu)
  obtain ⟨degree_triple, square_cubic_bound⟩ := v1 _ (sec _ w_is_grade_zero).1
  simp only [X.fiber_image_set_finite_branch_covering u hu] at degree_triple square_cubic_bound md₁
  let ι : vec_2 B.D.n ℚ →ₗ[ℚ] vec_2 B.E.n ℚ := LinearMap.funLeft ℚ ℚ B.e.symm ∘ₗ (LinearEquiv.sumArrowLequivProdArrow _ _ ℚ ℚ).symm.toLinearMap ∘ₗ .inr _ _ _
  obtain ⟨p1, p2⟩ := choice_cp_log_q_bound g r B (𝔩, V) _ (V.comap ι) ⟨n1, degree_triple⟩ fun _ => Iff.rfl
  obtain ⟨k, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable⟩ := (x.field_descent_valuation_3 _ _ _).1 p1
  have hecke_Hv_satisfies_condition := ((x.galois_gl_finite_fiber_3 _ _ _ p1).2.1 k pow_four_le_two_pow.1 ad_H_is_diagonalizable.ge).1
  refine ⟨u, X.sub hu, (𝔩, V), ⟨n1, degree_triple⟩, mem_of_superset (X.perturbed_matrix.isOpen.mem_nhds hu) fun t ht =>
    ⟨shift_two (s1 t ht), X.fiber_image_set_finite_branch_covering t ht ▸ square_cubic_bound _ (sec _ (X.perturbed_matrix.maps ht)).1⟩, ?_⟩
  let π : group_action_analytic_solution.matrix_over G.to_transfer_data ℂ →ₗ[ℂ] triplet_structure (g + r) := ⟨⟨fun b => b.toBlocks₁₁.toBlocks₁₂, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have q0 := apply_group_element_at_index π (double_copy_subalgebra ∘ₗ .inr ℂ _ _) (fun _ _ e => (fromBlocks_inj.1 e).2.2.2) (fun _ => rfl) E
  have q_bracket_bound := md₁ (E.map π) fun _ h => (matrix_left_inverse.le h).elim fun b hb => ⟨_, homogeneous_form_eval_diophantine_approximation_main_2 _ ⟨b, hb.1, rfl⟩, hb.2 ▸ congrArg π (eval_block_diagonal_decomposition _ b.1 b.2)⟩
  obtain ⟨one_le_y_x, y2⟩ := G.c.bij.1 _ (U.unit_sum_preservation_hypothesis_r3 1 (one_mem _) _ (C.sub (hP.mem (X.sub hu)))).2
  obtain ⟨a1, -, -, -, -, -, a2⟩ := x.hc _ B.D.L _ B.D.mem
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := a1.surjOn one_le_y_x
  obtain ⟨card_le_two_pow_T, block_matrix_assembly⟩ := (x.coe B.D _ (mem_connectedComponentIn B.D.mem)).2.2 b bound_iterated
  have le_two_pow_T := (G.c.bij.2 _ one_le_y_x).2.2
  rw [k_leq_R_bound] at card_le_two_pow_T block_matrix_assembly
  rw [y2, card_le_two_pow_T] at le_two_pow_T
  have pm_identity := group_action_analytic_solution.rational_cast_linear_maps.dimension_monotone_in_submodule B.D k (G.scaled_y0 (α u)).2 _ _ (E.comap (double_copy_subalgebra ∘ₗ .inr ℂ _ _)) (fun z hz => by
    have := homogeneous_form_eval_diophantine_approximation_main_2 _ (v2 k ((x.field_descent_valuation_3 _ _ _).2 pow_four_le_two_pow).2.1 two_pow_le_ack_three z hz)
    rwa [eval_block_diagonal_decomposition, matrix_quadratic_form_bounds.good_uniformization_hypotheses.ev, Matrix.mul_zero, Matrix.zero_mul, fromBlocks_zero] at this) fun z hz h0 =>
      group_action_analytic_solution.rational_cast_linear_maps.injective_eventually B.D (le_two_pow_T ▸ (a2 b bound_iterated).1.2) (le_two_pow_T ▸ block_matrix_assembly) (group_action_analytic_solution.polynomial_data_structure.e2_product_one B.D.mem (by
        rw [← G.c.op.2.2.2.2, ← mulVec_mulVec]; exact group_action_analytic_solution.polynomial_data_structure.J_pm_eigenvalue B.D.mem _)) hz ((mul_assoc _ _ _).trans h0)
  exact (Nat.succ_le_succ (p2.trans ((add_le_add q_bracket_bound (hecke_Hv_satisfies_condition.trans pm_identity)).trans q0))).trans hE

theorem lie_theoretic_nonvanishing_growth_bound (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (j : six_condition_conjunction_structure) (atlas : theta_series_lie_algebra.good_uniformization_hypotheses.finite_cover_existence_good_uniformization_hypotheses) (en : theta_series_lie_algebra.good_uniformization_hypotheses.uniqueness_claim) (l1 : dimension_and_lattice_properties) (m_divisible_by_three : analytic_continuation_property_automorphic_transfer_framework_2) (choice_cp_log_q_bound : sublattice_dimension_bound) (opaque_theorem_analytic_functions_and_invariant_measures : analytic_continuation_property_automorphic_transfer_framework_3) : property_growth_bound := by
  classical
  intro g
  obtain ⟨M₀, omega1_relation, tag_of⟩ := atlas g
  refine ⟨M₀, omega1_relation, fun M hM hd h3 r B κ _ θ 𝒯 hB z c₀ ⟨⟨h_phi_lower, m₁⟩, witness_component, m₂, t₁, ht₁, ne⟩ h0 => ?_⟩
  obtain ⟨L, -, -, 𝒞, -, block_to_move_alt⟩ := tag_of M hM hd r c₀.1
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have witt_trunc_lift : ∀ t ∈ ball (0 : ℂ) 1, sym (restrict_upper (z t).1) = (z t).1 := fun t ht => matrix_quadratic_form_bounds.good_uniformization_hypotheses.sym_is_symm_inv (m₁ t ht).1
  obtain ⟨Y, -, hY⟩ := block_to_move_alt (restrict_upper (z 0).1) ((congrArg (· ∈ theta_series_lie_algebra.extended_siegel_domain g r) (witt_trunc_lift 0 hz)).mpr (m₁ 0 hz))
    ((witt_trunc_lift 0 hz).symm ▸ left_ne_zero_of_mul (h0 0 hz))
  obtain ⟨G, U, v₁, C, e₁, -, -, -, hU, f₂, f₁, hG⟩ := opaque_theorem_analytic_functions_and_invariant_measures g r L M M B _ Y κ θ 𝒯 c₀.2 hM h3 hB _ ⟨m₁ 0 hz, m₂ 0 hz⟩ hY
    (right_ne_zero_of_mul (h0 0 hz))
  have commutator_maps_B_to_L := fun t ht => G.c.bij.2 _ (m₂ t ht)
  let α : ℂ → group_action_analytic_solution.upper_triangle_function G.to_transfer_data := fun t => Sum.elim (restrict_upper (z t).1) (G.c.cd (z t).2)
  have pa : ∀ t ∈ ball (0 : ℂ) 1, G.scaled_y0 (α t) = z t := fun t ht => Prod.ext (witt_trunc_lift t ht) (commutator_maps_B_to_L t ht).2.1
  obtain rfl : v₁ = α 0 := (Sum.elim_comp_inl_inr v₁).symm.trans (congrArg₂ Sum.elim
    ((matrix_quadratic_form_bounds.good_uniformization_hypotheses.sym_inv_x _).symm.trans (congrArg (restrict_upper ·.1) e₁))
    ((G.c.bij.1 _ (U.unit_sum_preservation_hypothesis_r3 1 (one_mem _) _ (C.sub C.mem)).2).2.symm.trans (congrArg (G.c.cd ·.2) e₁)))
  obtain ⟨A, hA⟩ := G.c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 G.c.op.2.2.2.1)
  have lin : ∀ p, ∃ P : MvPolynomial _ ℂ, ∀ t ∈ ball (0 : ℂ) 1, α t p = MvPolynomial.eval (to_lex_ordering (z t)) P := by
    rintro (p | p)
    · exact ⟨.X (.inl p.1), fun t _ => (MvPolynomial.eval_X (f := to_lex_ordering (z t)) (Sum.inl p.1)).symm⟩
    · refine ⟨∑ i, .C (LinearMap.toMatrix' A p i) * .X (.inr i), fun t ht => (congrFun (LinearMap.congr_fun hA _) p).symm.trans ?_⟩
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, to_lex_ordering, Sum.elim_inr, ← (commutator_maps_B_to_L t ht).2.2]
      exact congrFun (LinearMap.toMatrix'_mulVec A _).symm p
  have jet_implies : matrix_quadratic_form_bounds.smooth_decay_condition fun t => to_lex_ordering (z t) := fun p => p.rec h_phi_lower witness_component
  have analytic := fun p => (jet_implies p).analyticOnNhd isOpen_ball
  have han : AnalyticOnNhd ℂ α (ball 0 1) := fun t ht => analyticAt_pi_iff.2 fun p => (lin p).elim fun P e =>
    AnalyticOnNhd.congr isOpen_ball (fun t ht => AnalyticAt.aeval_mvPolynomial (analytic · t ht) P) (fun t ht => (e t ht).symm) t ht
  obtain ⟨s, t, ρ, β, hP, ind⟩ := group_action_analytic_solution.blowup_chart_existence_theorem _ _ U α C (han 0 hz) fun h => ne ((pa _ ht₁).symm.trans ((congrArg G.scaled_y0
    (han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h ht₁)).trans e₁))
  have block_extract_lower_right : ball (0 : ℂ) (min ρ 1) ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
  have p0 := lt_min hP.pos one_pos
  obtain ⟨u, hu, l, n1, shift_two, degree_triple⟩ := top a x j en choice_cp_log_q_bound Y (ρ := min ρ 1) ⟨p0, hP.analytic_on_ball.mono block_extract_lower_right, hP.mem.mono_left block_extract_lower_right, hP.analytic_at_coefficient.mono block_extract_lower_right, fun Q h =>
    (group_action_analytic_solution.height_submodule_existence_proof _).2 _ β (convex_ball _ _).isPreconnected hP.analytic_at_coefficient hP.ind 0 (mem_ball_self hP.pos) Q
      (mem_of_superset (ball_mem_nhds 0 p0) h), hP.ne, fun p => (hP.alg_dependence_2 p).imp fun _ x => ⟨x.1, fun w h => x.2 w (block_extract_lower_right h)⟩,
    fun p => (hP.etale_nonvanishing_coefficient p).imp fun _ x => ⟨x.1, fun w h => x.2 w (block_extract_lower_right h)⟩,
    fun i j => (hP.algebraic_dependence_g i j).imp fun _ x => ⟨x.1, fun w h => x.2 w (block_extract_lower_right h)⟩⟩ (fun v h => ⟨(hU v h).1, (hU v h).2.1⟩) hG
  replace hu := ball_subset_ball (min_le_right _ _) hu
  let ev : (Unit → ℂ) →L[ℂ] ℂ := .proj ()
  obtain ⟨_, rfl, square_cubic_bound⟩ := m_divisible_by_three g r B Unit (ev ⁻¹' ball 0 1) (fun w => z (ev w)) {shifted_set l (G.scaled_y0 (α u))} (isOpen_ball.preimage ev.continuous)
    (((convex_ball _ _).linear_preimage (ev.restrictScalars ℝ).toLinearMap).isConnected ⟨0, hz⟩)
    (fun w hw => (AnalyticAt.pi (analytic · _ hw)).comp (ev.analyticAt w)) (Set.image_subset_iff.2 fun w hw => ⟨m₁ _ hw, m₂ _ hw⟩)
    (Set.countable_singleton _) (fun _ e => ⟨l, _, n1, e⟩) ⟨fun _ => u, hu, ((ev.continuous.tendsto fun _ => u).eventually
      (shift_two.and (isOpen_ball.mem_nhds hu))).mono fun t ht => ⟨_, rfl, pa _ ht.2 ▸ ht.1⟩⟩
  obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, -⟩ := (((l1 g r B).2 l _).2 n1).2.2.1 (z 0) (square_cubic_bound ⟨0, hz, rfl⟩)
  refine ⟨l, matrix_right_inverse, fun t ht => matrix_left_inverse.ge (square_cubic_bound ⟨fun _ => t, ht, rfl⟩), fun a' b ha hb => ?_⟩
  have : ∀ p, ∃ k, ∀ v ∈ U.Ω, U.x v (C.f p) = matrix_quadratic_form_bounds.F.proportional_entries_from (slice_by_index (theta_series_lie_algebra.co M) θ) c₀ (G.scaled_y0 v) k := by
    rintro (p | p)
    · obtain ⟨k, e⟩ := Y.cf p
      refine ⟨(k, c₀.2), fun v h => ?_⟩
      rw [f₁, e]
      exact (congrFun (hU v h).2.1 _).trans (((Y.rat _ (hU v h).1).2 k).trans (mul_div_mul_right _ _ (hU v h).2.2.1).symm)
    · obtain ⟨k, e⟩ := f₂ p
      refine ⟨(c₀.1, k), fun v h => ?_⟩
      rw [e]
      exact ((hU v h).2.2.2 k).trans (mul_div_mul_left _ _ (Y.rat _ (hU v h).1).1).symm
  choose f hf using this
  have iterated_covering_nonvanishing : generic_point_condition_symmetric_matrix_foundation 0 fun u (i : s) => Sum.elim (α u) (fun p => matrix_quadratic_form_bounds.F.proportional_entries_from (slice_by_index (theta_series_lie_algebra.co M) θ) c₀ (z u) (f p)) i.1 := fun P hP' => by
    refine ind P ?_
    filter_upwards [hP', ball_mem_nhds _ hP.pos, ball_mem_nhds (0 : ℂ) one_pos] with u h1 h2 h3
    simpa only [hf _ _ (C.sub (hP.mem h2)), pa u h3] using h1
  have h1 := finset_card_bound_by_rank s _ iterated_covering_nonvanishing (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _
    ((a.G.f.trans_degree_bound _ _ a' _ α jet_implies (fun p t ht => (analyticAt_pi_iff.1 (han t ht) p).differentiableAt.differentiableWithinAt) ha).2
      fun p => (lin p).elim fun P e => ⟨Polynomial.X - Polynomial.C P, ⟨0, hz, ((Polynomial.monic_X_sub_C _).map _).ne_zero⟩,
        fun t ht => by simp [e t ht]⟩) (by
    rintro (p | p) hp
    · exact ⟨p, fun u _ => rfl⟩
    · simp at hp)
  have h2 := finset_card_bound_by_rank s _ iterated_covering_nonvanishing (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u _ => rfl⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  rw [Fintype.card_coe] at degree_triple
  omega

theorem extended_hypotheses_conjunction_holds (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (j : six_condition_conjunction_structure) : main_theorem_hypothesis_conjunction := fun atlas en _ _ _ _ l1 m_divisible_by_three choice_cp_log_q_bound opaque_theorem_analytic_functions_and_invariant_measures _ => lie_theoretic_nonvanishing_growth_bound a x j atlas en l1 m_divisible_by_three choice_cp_log_q_bound opaque_theorem_analytic_functions_and_invariant_measures
end automorphic_transfer_framework.A
