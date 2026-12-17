import Proofs.analytic_sum_elim_chart
import Proofs.group_action_composition
import Proofs.analytic_section_existence
import Proofs.constrained_zero_locus
import Proofs.poly_eval_dense_integrality
import Proofs.support_extraction_hypothesis
import Proofs.mixed_analysis_algebra_assertions
import Proofs.alg_indep_product_inv
import Proofs.exponential_growth_bounds

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.G
open Matrix MvPolynomial Filter Topology Metric almost_complex_lattice_automorphic automorphic_transfer_framework.A augmented_filter_structure
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (sym restrict_upper algebraic_dependence_symmetric_matrix_foundation)
open theta_series_lie_algebra.good_uniformization_hypotheses (nonvanishing_product_set dx_ratio_eq_co_ratio)
open matrix_quadratic_form_bounds.F (proportional_entries_from theta_specialization)

theorem analytic_product_nonvanishing_analytic_subalgebras_and_matrix_constructions {E d κ : Type} {D : Set E} {a : E → d → ℂ} {θ : E → κ → ℂ} {c : κ} {𝒰 : Finset κ} (m : c ∈ 𝒰)
    (h : ∀ k, algebraic_dependence_symmetric_matrix_foundation D a (proportional_entries_from θ c · k)) (n : ∀ v ∈ D, ∏ k ∈ 𝒰, θ v k ≠ 0) (o) : algebraic_dependence_symmetric_matrix_foundation D a (dx_ratio_eq_co_ratio θ c 𝒰 · o) := by
  have e : ∀ x, eval (proportional_entries_from θ c x) (∏ k ∈ 𝒰, .X k) = (∏ k ∈ 𝒰, θ x k) / θ x c ^ 𝒰.card := fun x => by simp [proportional_entries_from, Finset.prod_div_distrib]
  obtain ⟨r1, -, -, r2, -⟩ := group_action_analytic_solution.test_function_index_definition _ _ D a
  rcases o with _ | k
  exacts [by simpa only [e, inv_div, dx_ratio_eq_co_ratio, Option.elim] using r2 _ (r1 _ _ (∏ k ∈ 𝒰, .X k) h) fun v u => (e v).trans_ne (div_ne_zero (n v u)
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.1 (n v u) c m))), h k]
variable {g r L M : ℕ} {B : augmented_filter_structure g} (G : automorphic_data_structure_automorphic_transfer_framework B r L M)
theorem properties_conjunction {v} (h : v ∈ G.to_transfer_data.X) : G.scaled_y0 v ∈ B.X r := ⟨h.1, (G.c.bij.1 _ h.2).1⟩
theorem surjective_onto_ball {z} (h : z ∈ B.X r) : ∃ v ∈ G.to_transfer_data.X, G.scaled_y0 v = z :=
  have e := matrix_quadratic_form_bounds.good_uniformization_hypotheses.sym_is_symm_inv h.1.1
  ⟨Sum.elim (restrict_upper z.1) (G.c.cd z.2), ⟨(congrArg (· ∈ theta_series_lie_algebra.extended_siegel_domain g r) e).mpr h.1, (G.c.bij.2 _ h.2).1⟩, Prod.ext e (G.c.bij.2 _ h.2).2.1⟩
theorem analytic_at_composition_analytic_subalgebras_and_matrix_constructions {v} (h : v ∈ G.to_transfer_data.X) : AnalyticAt ℂ (fun v => to_lex_ordering (G.scaled_y0 v)) v :=
  analyticAt_sum_elim (.pi fun p => matrix_quadratic_form_bounds.good_uniformization_hypotheses.sym_entry_analytic (analyticAt_precomp _ v) p.1 p.2) (constant_matrix_analytic (f := fun v => B.D.co B.D.y₀ (G.c.pt v)) _
    (((LinearMap.toContinuousLinearMap G.c.B.mulVecLin).analyticAt _).congr
      (mem_of_superset (G.c.op.1.mem_nhds h.2) fun _ u => (G.c.co u).symm)))
instance {m : Type} [Finite m] : Countable (Matrix m m ℤ) := inferInstanceAs (Countable (m → m → ℤ))
instance {n : ℕ} : Countable (gl_int n) := Units.val_injective.countable

theorem fderiv_norm_bound (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (j : six_condition_conjunction_structure) (trace_nonneg_from_posdef : local_contractibility) (m_divisible_by_three : analytic_continuation_property_automorphic_transfer_framework_2) {c h_main_conditions} (h_mu_property : theta_series_lie_algebra.good_function_structure_probabilistic_independence_bounds g M c h_main_conditions) (G : automorphic_data_structure_automorphic_transfer_framework B r M M) {κ : Type} [Fintype κ]
    {θ : vec_2 B.D.n ℝ → κ → ℂ} {𝒯 hl_bound} (hM : 0 < M) (h3 : 3 ∣ M) (hB : B.D.Base M θ 𝒯) {Θ} (h_grid_option : Θ = slice_by_index (theta_series_lie_algebra.co M) θ) (monomial_to_poly : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting (B.X r) Θ hl_bound)
    {W W' c₀ l y} (hW : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization Θ) W) (hW' : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (B.X r) (theta_specialization Θ) W') (subgroup_finiteness_property_base : ¬ W ⊆ W')
    (h0 : ∀ x ∈ B.X r, x ∉ W' → Θ x c₀ ≠ 0) (top_divides_y0 : compatible_tau_lie l y) (block_to_move_alt : W ⊆ jet_universe_contains_special_set M (shifted_set l y)) : ∃ l' y', compatible_tau_lie l' y' ∧ product_height l' y' = product_height l y ∧
      shifted_set l' y' ⊆ jet_universe_contains_special_set M (shifted_set l y) ∧ ∃ (i : Fin (matrix_quadratic_form_bounds.F.dim (B.X r) (theta_specialization Θ) W) → _) (s : (Fin (matrix_quadratic_form_bounds.F.dim (B.X r) (theta_specialization Θ) W) → ℂ) → group_action_analytic_solution.upper_triangle_function G.to_transfer_data),
      AnalyticAt ℂ s 0 ∧ G.scaled_y0 (s 0) ∉ W' ∧ ∀ᶠ τ in 𝓝 0, (s τ ∈ G.to_transfer_data.X ∧ G.scaled_y0 (s τ) ∈ W ∩ shifted_set l' y') ∧
        ∀ k, proportional_entries_from Θ c₀ (G.scaled_y0 (s τ)) (i k) = proportional_entries_from Θ c₀ (G.scaled_y0 (s 0)) (i k) + τ k := by
  obtain ⟨one_le_y_x, hy1, ny⟩ := Set.not_subset.1 subgroup_finiteness_property_base
  obtain ⟨𝓕, f1, f2⟩ := hW.1
  have x1 := (f2.le hy1).1
  have n0 := mul_ne_zero_iff.1 (h_grid_option ▸ h0 one_le_y_x x1 ny :)
  obtain ⟨h_finset_bound, s0, s1⟩ := theta_series_lie_algebra.good_uniformization_hypotheses.support_extraction_from_finset ((a.b.ps_val_galois g r M c _ h_mu_property).off _ x1.1)
  obtain ⟨T, hT, set_2, s2, cancellation_mod_three, existence_bound_nat_param⟩ := group_action_analytic_solution.support_function_set hB.model x1.2 n0.2
  obtain ⟨U₁, ⟨h_equiv_3, h_open_preimage, hx₁⟩, mu, z₁⟩ := (theta_series_lie_algebra.good_uniformization_hypotheses.opaque_proposition_good_uniformization_hypotheses a.G.f.gram_det_bounds a.l.symplectic_embedding_axioms_2 a.l.orbit_decomposition_axioms_2 a.l.complex_conjugation_axioms_2 a.l.orbit_stabilizer_axioms_2 j.prove_group_action_analyticity a.b.ps_val_galois a.b.orbit_separation theta_series_lie_algebra.good_uniformization_hypotheses.P.analytic_composition_basic_property
    theta_series_lie_algebra.good_uniformization_hypotheses.prime_ideal_zero_locus_existence_assertion a.max_bound_bounded_arithmetic_instances_3_2 g r M c _ h_mu_property).2 _ s0 _ ((s1 _).2 n0.1)
  obtain ⟨a₂, ρ₂, auxiliary_element_data, bounded_degree_condition_witness_weighted_valuation, pair_relation_preserves_integrality, h₁, h₂⟩ := distance_on_geodesic_line G.c M
  obtain ⟨U₂, proof_x, h_ub_result, hx₂, -, cn, z₂, -⟩ := x.ub B.D G.c M a₂ ρ₂ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation h₁ h₂ pair_relation_preserves_integrality κ θ 𝒯 hM hB T hT set_2 s2 _ cancellation_mod_three
  have one_le_I_one : ∀ z, z ∈ nonvanishing_product_set (B.X r) Θ (h_finset_bound ×ˢ set_2) ↔ z.1 ∈ nonvanishing_product_set (theta_series_lie_algebra.extended_siegel_domain g r) (theta_series_lie_algebra.co M) h_finset_bound ∧ z.2 ∈ nonvanishing_product_set B.D.X θ set_2 := fun z => by
    simp only [nonvanishing_product_set, Set.mem_setOf_eq, Finset.prod_ne_zero_iff, h_grid_option, slice_by_index, Finset.mem_product, mul_ne_zero_iff]
    exact ⟨fun h => ⟨⟨h.1.1, fun k u => (h.2 (k, _) ⟨u, cancellation_mod_three⟩).1⟩, h.1.2, fun k u => (h.2 (_, k) ⟨(s1 _).2 n0.1, u⟩).2⟩,
      fun h => ⟨⟨h.1.1, h.2.1⟩, fun k u => ⟨h.1.2 _ u.1, h.2.2 _ u.2⟩⟩⟩
  obtain ⟨V, one_le_two_pow_nat, hx, P₀, -, hP⟩ : ∃ V : group_action_analytic_solution.proper_analytic_action_data G.to_transfer_data _, (∀ v, v ∈ V.Ω ↔ v ∈ G.to_transfer_data.X ∧ G.scaled_y0 v ∈ nonvanishing_product_set (B.X r) Θ (h_finset_bound ×ˢ set_2)) ∧
      (∀ v, V.x v = Sum.elim (dx_ratio_eq_co_ratio (theta_series_lie_algebra.co M) c₀.1 h_finset_bound (G.scaled_y0 v).1) (dx_ratio_eq_co_ratio θ c₀.2 set_2 (G.scaled_y0 v).2)) ∧ ∃ P, group_action_analytic_solution.ideal_is_prime_zero_locus V P := by
    obtain ⟨v, m, rfl⟩ := surjective_onto_ball G x1
    have m1 := h_open_preimage.ge (show v ∘ .inl ∈ _ from ⟨x1.1, Finset.prod_ne_zero_iff.2 fun k => (s1 k).1⟩)
    have double_poly_map := h_ub_result.ge (show v ∘ .inr ∈ _ from ⟨m.2, existence_bound_nat_param⟩)
    exact ⟨p_is_unit mu h_equiv_3 pair_relation_preserves_integrality proof_x, fun v => ⟨fun h => ⟨⟨mu.mem _ h.1, (h_ub_result.le h.2).1⟩, (one_le_I_one _).2 ⟨h_open_preimage.le h.1, (h_ub_result.le h.2).2⟩⟩,
      fun h => ⟨h_open_preimage.ge ((one_le_I_one _).1 h.2).1, h_ub_result.ge ⟨h.1.2, ((one_le_I_one _).1 h.2).2⟩⟩⟩, fun v => congrArg₂ Sum.elim (congrFun hx₁ _) (congrFun hx₂ _),
      (z₁ ⟨_, m1⟩).elim fun _ p => (z₂ ⟨_, double_poly_map⟩).elim fun _ q => sum_chart_preconnected_exists mu h_equiv_3 pair_relation_preserves_integrality proof_x p q cn ⟨v, m1, double_poly_map⟩⟩
  clear h_equiv_3 h_open_preimage hx₁ mu z₁ proof_x h_ub_result hx₂ cn z₂ U₁ U₂ pair_relation_preserves_integrality h₁ h₂
  have e1 : ∀ v, proportional_entries_from Θ c₀ (G.scaled_y0 v) = fun k => V.x v (.inl (some k.1)) * V.x v (.inr (some k.2)) := fun v => funext fun k => by
    rw [hx, h_grid_option]; exact (div_mul_div_comm _ _ _ _).symm
  let V' : group_action_analytic_solution.proper_analytic_action_data G.to_transfer_data (_ ⊕ _) := ⟨V.Γ, V.Ω, fun v => Sum.elim (V.x v) (proportional_entries_from Θ c₀ (G.scaled_y0 v)), V.isOpen, V.unit_sum_preservation_hypothesis_r3, fun γ c v m =>
    ⟨(V.u_range_countable γ c v m).1, by simp only [e1, (V.u_range_countable γ c v m).2]⟩, fun v m => analyticAt_sum_elim (V.analytic v m) (by
      simp only [e1]; exact AnalyticAt.pi fun k => (analyticAt_pi_iff.1 (V.analytic v m) _).mul (analyticAt_pi_iff.1 (V.analytic v m) _)),
    fun v m => (V.derivative_injectivity v m).elim fun f h => ⟨.inl ∘ f, h⟩, fun K c => (V.proper _ (c.image (continuous_linear_map_pi_proj .inl).continuous)).imp fun _ a =>
      ⟨a.1, a.2.1, fun v m k => a.2.2 v m ⟨_, k, rfl⟩⟩⟩
  have m0 : c₀ ∈ h_finset_bound ×ˢ set_2 := Finset.mem_product.2 ⟨(s1 _).2 n0.1, cancellation_mod_three⟩
  have nz : ∀ v ∈ V.Ω, Θ (G.scaled_y0 v) c₀ ≠ 0 := fun v m => Finset.prod_ne_zero_iff.1 ((one_le_two_pow_nat v).1 m).2.2 _ m0
  have inv_decomp_hypotheses : ∀ v ∈ V.Ω, V'.x v ∈ zeroLocus ℂ (vanishingIdeal ℂ (V'.x '' {v ∈ V.Ω | G.scaled_y0 v ∈ W})) → G.scaled_y0 v ∈ W := fun v m h =>
    f2.ge ⟨((one_le_two_pow_nat v).1 m).2.1, fun f u => by
      obtain ⟨k, F, b, -, rfl⟩ := f1 u
      have e : ∀ v, aeval (V'.x v) (rename .inr F) = (Θ (G.scaled_y0 v) c₀)⁻¹ ^ k * eval (Θ (G.scaled_y0 v)) F := fun v =>
        (almost_complex_lattice_automorphic.G.eval_rename_inr _ _ F).trans ((congrArg (eval · F) (almost_complex_lattice_automorphic.G.inverse_smul _ _ _)).trans (almost_complex_lattice_automorphic.G.hom b _ _))
      exact (mul_eq_zero.1 ((e v).symm.trans (h _ (Set.forall_mem_image.2 fun v' m' => (e v').trans
        (mul_eq_zero_of_right _ ((f2.le m'.2).2 _ u)))))).resolve_left (pow_ne_zero _ (inv_ne_zero (nz v m)))⟩
  have one_point_weighted_sum_probabilistic_independence_bounds : zeroLocus ℂ (vanishingIdeal ℂ (V'.x '' {v ∈ V.Ω | G.scaled_y0 v ∈ W})) ⊆ V'.x '' V.Ω := fun z h => by
    obtain ⟨v, m, e⟩ := hP.le (show z ∘ .inl ∈ _ from fun p u => (aeval_rename _ _ _).symm.trans (h _
      (Set.forall_mem_image.2 fun v' m' => (aeval_rename _ _ _).trans (hP.ge ⟨_, m'.1, rfl⟩ p u))))
    refine ⟨v, m, funext fun o => o.rec (congrFun e) fun k => ?_⟩
    simpa [V', e1, e, sub_eq_zero] using h (.X (.inl (.inl (some k.1))) * .X (.inl (.inr (some k.2))) - .X (.inr k))
      (Set.forall_mem_image.2 fun _ _ => by simp [V', e1])
  obtain ⟨i, t1, t2, R, pair_relation_def, hR⟩ := group_action_analytic_solution.local_parametrization_and_nonvanishing a.G.f.smoothness_lifted_2 a.G.f.clifford_identities a.G.f.dimension_equals_height group_action_analytic_solution.prime_ideal_projection_property_holds_group_action_analytic_solution monomial_to_poly hW hW' m0
    ⟨hy1, (one_le_I_one _).2 ⟨⟨x1.1, Finset.prod_ne_zero_iff.2 fun k => (s1 k).1⟩, existence_bound_nat_param⟩⟩ ny
  generalize matrix_quadratic_form_bounds.F.dim (B.X r) (theta_specialization Θ) W = d at i t1 t2 R pair_relation_def hR ⊢
  have sum_bounded_by_next_growth : ∀ o, algebraic_dependence_symmetric_matrix_foundation {v ∈ V.Ω | G.scaled_y0 v ∈ W} (fun v => proportional_entries_from Θ c₀ (G.scaled_y0 v) ∘ i) (V'.x · o) := by
    have t := fun k φ (e : ∀ v ∈ V.Ω, proportional_entries_from Θ c₀ (G.scaled_y0 v) k = φ v) => (show algebraic_dependence_symmetric_matrix_foundation {v ∈ V.Ω | G.scaled_y0 v ∈ W} (fun v => proportional_entries_from Θ c₀ (G.scaled_y0 v) ∘ i) φ from
      (t2 (some k)).imp fun _ h => ⟨h.1, fun v m => e v m.1 ▸ h.2 _ ⟨m.2, ((one_le_two_pow_nat v).1 m.1).2⟩⟩)
    simp only [V', hx]
    subst h_grid_option
    rintro ((o | o) | k)
    exacts [analytic_product_nonvanishing_analytic_subalgebras_and_matrix_constructions (θ := fun v => theta_series_lie_algebra.co M (G.scaled_y0 v).1) ((s1 _).2 n0.1) (fun k => t (k, c₀.2) _ fun v m =>
      mul_div_mul_right _ _ (right_ne_zero_of_mul (nz v m))) (fun v m => ((one_le_I_one _).1 ((one_le_two_pow_nat v).1 m.1).2).1.2) o,
      analytic_product_nonvanishing_analytic_subalgebras_and_matrix_constructions (θ := fun v => θ (G.scaled_y0 v).2) cancellation_mod_three (fun k => t (c₀.1, k) _ fun v m => mul_div_mul_left _ _ (left_ne_zero_of_mul (nz v m)))
        (fun v m => ((one_le_I_one _).1 ((one_le_two_pow_nat v).1 m.1).2).2.2) o, t k _ fun _ _ => rfl]
  obtain ⟨w_is_grade_zero, σ, b⟩ := group_action_analytic_solution.analytic_section_existence_group_action_analytic_solution group_action_analytic_solution.common_multiple_existence_proof group_action_analytic_solution.lifting_property_holds_group_action_analytic_solution group_action_analytic_solution.analytic_section_property_holds_group_action_analytic_solution V' one_point_weighted_sum_probabilistic_independence_bounds (.inr ∘ i) (fun R h => t1 R fun z u => by
    obtain ⟨v, m, rfl⟩ := surjective_onto_ball G u.2.1
    exact h (V'.x v) fun p q => q _ ⟨v, ⟨(one_le_two_pow_nat v).2 ⟨m, u.2⟩, u.1⟩, rfl⟩) fun o => (sum_bounded_by_next_growth o).imp fun _ h => ⟨h.1, fun z u => by
      obtain ⟨v, m, rfl⟩ := one_point_weighted_sum_probabilistic_independence_bounds u
      exact h.2 v ⟨m, inv_decomp_hypotheses v m u⟩⟩
  obtain ⟨ρ, product_triple_homomorphism, b⟩ := Metric.eventually_nhds_iff_ball.1 b
  have bound_iterated := fun w u => (one_le_two_pow_nat _).1 (b w u).2.1
  have k_leq_R_bound := fun w u => inv_decomp_hypotheses _ (b w u).2.1 (b w u).2.2.1
  have tr := fun p : theta_series_lie_algebra.star_preserves_lie_bracket g r M × B.D.tag_of M => ((trace_nonneg_from_posdef g r B).1 p.1 (theta_series_lie_algebra.bounded_element_satisfies_condition a.l p.1.2) p.2 (set_antitone_in_M x.lv _ h3 p.2.2)).elim
    fun _ h => (h.2.2.2 l).imp fun _ h => h.2.2.2 y top_divides_y0
  obtain ⟨_, ⟨p, rfl⟩, c⟩ := m_divisible_by_three g r B _ (ball w_is_grade_zero ρ) (fun w => G.scaled_y0 (σ w)) (Set.range fun p : theta_series_lie_algebra.star_preserves_lie_bracket g r M × B.D.tag_of M =>
    map_submodule_by_linear p.1.1 p.2.1 '' shifted_set l y) isOpen_ball ((convex_ball _ _).isConnected ⟨_, mem_ball_self product_triple_homomorphism⟩)
    (fun w u => (analytic_at_composition_analytic_subalgebras_and_matrix_constructions G (bound_iterated w u).1).comp (b w u).1) (Set.image_subset_iff.2 fun w u => (bound_iterated w u).2.1) (Set.countable_range _)
    (Set.forall_mem_range.2 fun p => (tr p).imp fun _ h => ⟨_, h.1, h.2.2.1⟩) ⟨w_is_grade_zero, mem_ball_self product_triple_homomorphism, mem_of_superset (ball_mem_nhds _ product_triple_homomorphism)
      fun w u => (block_to_move_alt (k_leq_R_bound w u)).elim fun γ ⟨c1, δ, c2, z, abs_le_one_cases, main_result_step_three⟩ => ⟨_, ⟨(⟨γ, c1⟩, ⟨δ, c2⟩), rfl⟩, z, abs_le_one_cases, main_result_step_three.symm⟩⟩
  obtain ⟨l', c1, -, c2, abs_le_one_cases, -⟩ := tr p
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := _root_.mem_closure_iff.1 (almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.nonzero_eval_dense pair_relation_def w_is_grade_zero) _ isOpen_ball (mem_ball_self product_triple_homomorphism)
  refine ⟨l', _, c1, abs_le_one_cases, c2.ge.trans (Set.image_subset_iff.2 fun z u => ⟨_, p.1.2, _, p.2.2, z, u, rfl⟩), i, fun τ => σ (w + τ),
    AnalyticAt.comp_of_eq (f := (w + ·)) (b w w_of_EE_identity).1 (analyticAt_const.add analyticAt_id) (add_zero w), ?_⟩
  simp only [add_zero]
  exact ⟨fun k => w_of_WEx_identity ((congrArg (eval · R) (b w w_of_EE_identity).2.2.2.symm).trans (hR _ ⟨k_leq_R_bound w w_of_EE_identity, (bound_iterated w w_of_EE_identity).2⟩ k)),
    (((continuous_const.add continuous_id).tendsto' _ _ (add_zero w)).eventually (isOpen_ball.mem_nhds w_of_EE_identity)).mono fun τ u =>
      ⟨⟨(bound_iterated _ u).1, k_leq_R_bound _ u, c2.le (c ⟨_, u, rfl⟩)⟩, fun k => (congrFun (b _ u).2.2.2 k).trans
        (congrArg (· + τ k) (congrFun (b w w_of_EE_identity).2.2.2 k).symm)⟩⟩
end automorphic_transfer_framework.G
